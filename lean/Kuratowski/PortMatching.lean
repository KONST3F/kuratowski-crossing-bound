import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The algebraic core of I1, with exact, independent rows retained before matching. -/
namespace Kuratowski.PortMatching
open scoped BigOperators
open Classical
noncomputable section
universe u v z
variable {Q : Type u} {R : Type v} {K : Type z}

/-- A nonzero minor has a permutation on entirely supported positions. -/
theorem supportedPerm [Fintype Q] [DecidableEq Q] [CommRing K]
    (M : Matrix Q Q K) (hdet : M.det ≠ 0) :
    ∃ σ : Equiv.Perm Q, ∀ q, M (σ q) q ≠ 0 := by
  by_contra! h
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨q,hq⟩ := h σ
  have hp : (∏ i, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ q) hq
  rw [hp, smul_zero]

/-- Any supported matching using a row with exactly one possible column must fix that pair. -/
theorem forced_of_mem_range [Zero K] (M : R → Q → K)
    (g : Q ↪ R) (hs : ∀ q, M (g q) q ≠ 0)
    (q : Q) (r : R) (hr : r ∈ Set.range g)
    (hoff : ∀ c ≠ q, M r c = 0) : g q = r := by
  obtain ⟨c,hc⟩ := hr
  have h : c = q := by
    by_contra hcq
    exact hs c (hc ▸ hoff c hcq)
  simpa [h] using hc

/-- If the (distinctly indexed) rows span all query coordinates, all predesignated exact
unit rows can be included in the minor. The resulting supported permutation then fixes
every prescribed request-to-row pair. No assumption here proves the geometric row span. -/
theorem matching_of_span [Fintype Q] [Finite R] [DecidableEq Q] [Field K]
    (M : R → Q → K) (S : Set Q) (fixed : S → R)
    (hfix : ∀ q : S, M (fixed q) = Pi.single q.val (1 : K))
    (hspan : Submodule.span K (Set.range M) = ⊤) :
    ∃ g : Q ↪ R, (∀ q, M (g q) q ≠ 0) ∧ (∀ q : S, g q.val = fixed q) := by
  have hfixinj : Function.Injective fixed := by
    intro q r h
    apply Subtype.ext
    by_contra hqr
    have hq : M (fixed q) q.val = 1 := by rw [hfix q, Pi.single_eq_same]
    have hr : M (fixed r) q.val = 0 := by rw [hfix r, Pi.single_eq_of_ne hqr]
    rw [h] at hq
    exact one_ne_zero (hq.symm.trans hr)
  have hl : LinearIndependent K (fun q : S => M (fixed q)) := by
    convert (Pi.basisFun K Q).linearIndependent.comp (Subtype.val : S → Q)
      Subtype.val_injective using 1
    ext q c
    rw [hfix q]
    simp [Pi.basisFun_apply]
  let P := Set.range fixed
  let ep : S ≃ P := Equiv.ofInjective fixed hfixinj
  have hp : LinearIndepOn K M P := by
    change LinearIndependent K (fun r : P => M r.val)
    have hfun : (fun r : P => M r.val) = (fun q : S => M (fixed q)) ∘ ep.symm := by
      funext r
      change M r.val = M (fixed (ep.symm r))
      have he := congrArg Subtype.val (ep.apply_symm_apply r)
      exact congrArg M he.symm
    rw [hfun]
    exact hl.comp _ ep.symm.injective
  let inc : P ⊆ (Set.univ : Set R) := Set.subset_univ _
  let T := hp.extend inc
  have hT : LinearIndependent K (fun r : T => M r.val) :=
    hp.linearIndepOn_extend inc
  have hTspan : Submodule.span K (Set.range (fun r : T => M r.val)) = ⊤ := by
    rw [← Set.image_eq_range]
    exact (hp.span_image_extend_eq_span_image inc).trans (by simpa using hspan)
  let _ : Fintype T := Fintype.ofFinite _
  let B : Module.Basis T K (Q → K) := Module.Basis.mk hT hTspan.ge
  let e : Q ≃ T := (Pi.basisFun K Q).indexEquiv B
  let f : Q ↪ R := ⟨fun q => (e q).val, Subtype.val_injective.comp e.injective⟩
  let N : Matrix Q Q K := Matrix.of (fun i j => M (f i) j)
  have hn : N.det ≠ 0 := by
    have hli : LinearIndependent K (fun q => M (f q)) := hT.comp e e.injective
    have hsp : Submodule.span K (Set.range (fun q => M (f q))) = ⊤ := by
      rw [← hTspan]
      congr 1
      ext r
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨e i,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := e.surjective i
        exact ⟨j,congrArg (fun t : T => M t.val) hj⟩
    have hu := ((Pi.basisFun K Q).is_basis_iff_det).mp ⟨hli,hsp⟩
    rw [Pi.basisFun_det_apply] at hu
    exact hu.ne_zero
  obtain ⟨σ,hσ⟩ := supportedPerm N hn
  let g : Q ↪ R := σ.toEmbedding.trans f
  have hs : ∀ q, M (g q) q ≠ 0 := hσ
  refine ⟨g,hs,?_⟩
  intro q
  apply forced_of_mem_range M g hs q.val (fixed q)
  · have hq : fixed q ∈ T := hp.subset_extend inc ⟨q,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨fixed q,hq⟩
    obtain ⟨j,hj⟩ := σ.surjective i
    refine ⟨j,?_⟩
    change (e (σ j)).val = fixed q
    rw [hj,hi]
  · intro j hj
    rw [hfix q, Pi.single_eq_of_ne hj]

variable {E : Type*}

def weight (w : E → ℝ) (P : Finset E) : ℝ := ∏ e ∈ P, w e

theorem weight_mono (w : E → ℝ) (hw : ∀ e, 1 ≤ w e)
    {A B : Finset E} (h : A ⊆ B) : weight w A ≤ weight w B :=
  Finset.prod_le_prod_of_subset_of_one_le₀ h (fun e _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hw e))
    (fun e _ _ => hw e)

theorem weight_nonneg (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) (A : Finset E) :
    0 ≤ weight w A :=
  Finset.prod_nonneg (fun e _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hw e))

theorem embedding_charge [Fintype Q] [Fintype R] (w : E → ℝ) (hw : ∀ e, 1 ≤ w e)
    (need : Q → Finset E) (path : R → Finset E) (g : Q ↪ R)
    (hsub : ∀ q, need q ⊆ path (g q)) :
    (∑ q, weight w (need q)) ≤ ∑ r, weight w (path r) := by
  calc
    _ ≤ ∑ q, weight w (path (g q)) := Finset.sum_le_sum (fun q _ => weight_mono w hw (hsub q))
    _ = ∑ r ∈ Finset.univ.map g, weight w (path r) := (Finset.sum_map (Finset.univ : Finset Q) g (fun r => weight w (path r))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => weight_nonneg w hw (path r))

/-- I1 and I2 jointly: the chosen embedding fixes all protected pairs and pays every
single- or multi-edge request (exactly its product), using each assigned path only once. -/
theorem matching_and_charge [Fintype Q] [Fintype R] [DecidableEq Q] [Field K]
    (M : R → Q → K) (S : Set Q) (fixed : S → R)
    (hfix : ∀ q : S, M (fixed q) = Pi.single q.val (1 : K))
    (hspan : Submodule.span K (Set.range M) = ⊤)
    (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) (need : Q → Finset E) (path : R → Finset E)
    (support : ∀ r q, M r q ≠ 0 → need q ⊆ path r) :
    ∃ g : Q ↪ R, (∀ q, need q ⊆ path (g q)) ∧ (∀ q : S, g q.val = fixed q) ∧
      (∑ q, weight w (need q)) ≤ ∑ r, weight w (path r) := by
  obtain ⟨g,hg,hfix'⟩ := matching_of_span M S fixed hfix hspan
  have hsub : ∀ q, need q ⊆ path (g q) := fun q => support (g q) q (hg q)
  exact ⟨g,hsub,hfix',embedding_charge w hw need path g hsub⟩

/-- I3, for an already charged path P and an additional crossed edge f not on P. -/
theorem surplus [DecidableEq E] (w : E → ℝ) (hw : ∀ e, 1 ≤ w e)
    {P H : Finset E} {e f : E} (he : e ∈ P) (hf : f ∉ P)
    (h : insert f P ⊆ H) :
    (w f - 1) * w e ≤ (w f - 1) * weight w P ∧
    (w f - 1) * weight w P ≤ weight w H - weight w P := by
  have he' : w e ≤ weight w P := by
    simpa [weight] using weight_mono w hw (Finset.singleton_subset_iff.mpr he)
  have hP : w f * weight w P ≤ weight w H := by
    simpa [weight, Finset.prod_insert, hf] using weight_mono w hw h
  refine ⟨mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr (hw f)), ?_⟩
  rw [sub_mul, one_mul]
  exact sub_le_sub_right hP _

theorem surplus_pays [DecidableEq E] (w : E → ℝ) (hw : ∀ e, 1 ≤ w e)
    {P H : Finset E} {e f : E} (he : e ∈ P) (hf : f ∉ P)
    (h : insert f P ⊆ H) :
    w e * w f ≤ w e + (weight w H - weight w P) := by
  obtain ⟨h₁,h₂⟩ := surplus w hw he hf h
  calc
    _ = w e + (w f - 1) * w e := by rw [sub_mul, one_mul, mul_comm (w e) (w f), add_sub_cancel]
    _ ≤ _ := add_le_add_right (h₁.trans h₂) _

end
end Kuratowski.PortMatching
