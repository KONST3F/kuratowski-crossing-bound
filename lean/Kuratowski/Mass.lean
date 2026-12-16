import Kuratowski.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact products and sums for edge-set witnesses and simple pole paths.
Weights are positive integers where lower bounds are used. -/
namespace Kuratowski
open scoped BigOperators
noncomputable section
open Classical
universe u v
variable {V : Type u} {E : Type v}

def edgeMass (w : E → ℕ) (F : Finset E) : ℕ := ∏ e ∈ F, w e

def weightedCount [Fintype E] (G : Graph V E) (w : E → ℕ) (F : Finset E) : ℕ :=
  ∑ S ∈ kuratowskiSets G F, edgeMass w S

theorem weightedCount_one [Fintype E] (G : Graph V E) (F : Finset E) :
    weightedCount G (fun _ => 1) F = (kuratowskiSets G F).card := by
  simp [weightedCount,edgeMass]

theorem edgeMass_ge_one (w : E → ℕ) (F : Finset E) (hw : ∀ e∈F, 1 ≤ w e) :
    1 ≤ edgeMass w F :=
  Finset.one_le_prod hw

theorem edgeMass_ge_edge (w : E → ℕ) (F : Finset E) {e : E}
    (he : e∈F) (hw : ∀ a∈F, 1 ≤ w a) : w e ≤ edgeMass w F := by
  classical
  simpa only [Finset.prod_singleton,edgeMass] using
    (Finset.prod_le_prod_of_subset_of_one_le (f:=w)
      (Finset.singleton_subset_iff.mpr he) (fun a ha _ => hw a ha))

noncomputable def pathSets (G : Graph V E) (F : Finset E) (s t : V) : Finset (Finset E) := by
  classical
  exact F.powerset.filter fun S => ∃ P : G.Path s t, P.edges = S

@[simp] theorem mem_pathSets (G : Graph V E) (F S : Finset E) (s t : V) :
    S∈pathSets G F s t ↔ S ⊆ F ∧ ∃ P : G.Path s t, P.edges=S := by
  classical
  simp [pathSets]

theorem pathSet_nonempty {G : Graph V E} {F S : Finset E} {s t : V}
    (h : S∈pathSets G F s t) : S.Nonempty := by
  obtain ⟨_,P,rfl⟩ := (mem_pathSets G F S s t).mp h
  obtain ⟨e,he,_⟩ := P.initial_incident
  exact ⟨e,he⟩

def pathMass (G : Graph V E) (F : Finset E) (w : E → ℕ) (s t : V) : ℕ :=
  ∑ S ∈ pathSets G F s t, edgeMass w S

theorem pathMass_ge_one (G : Graph V E) (F : Finset E) (w : E → ℕ) (s t : V)
    (hw : ∀ e∈F, 1 ≤ w e) (h : (pathSets G F s t).Nonempty) :
    1 ≤ pathMass G F w s t := by
  classical
  obtain ⟨S,hS⟩ := h
  have hf := (mem_pathSets G F S s t).mp hS
  have hm := edgeMass_ge_one w S (fun e he => hw e (hf.1 he))
  exact hm.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hS)

noncomputable def starWeight (G : Graph V E) (F : Finset E) (w : E → ℕ) (s : V) : ℕ := by
  classical
  exact ∑ e ∈ F.filter (fun e => G.Incident e s), w e

/-- Charging the incident star to paths with distinct first real edge identities.
The same proof at the other pole uses the unique last edge instead. -/
theorem starWeight_le_pathMass (G : Graph V E) (F : Finset E) (w : E → ℕ) (s t x : V)
    (hx : x=s ∨ x=t) (hw : ∀ e∈F, 1 ≤ w e)
    (hasPath : ∀ e∈F, G.Incident e x → ∃ S∈pathSets G F s t, e∈S) :
    starWeight G F w x ≤ pathMass G F w s t := by
  classical
  let I := F.filter fun e => G.Incident e x
  have hc (e : I) : ∃ S∈pathSets G F s t, e.val∈S := by
    have he := Finset.mem_filter.mp e.property
    exact hasPath e.val he.1 he.2
  let f (e : I) : Finset E := (hc e).choose
  have htarget (e : I) : f e ∈ pathSets G F s t := (hc e).choose_spec.1
  have hinter (e : I) : e.val ∈ f e := (hc e).choose_spec.2
  have hi (e : I) : G.Incident e.val x := (Finset.mem_filter.mp e.property).2
  have hf : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    obtain ⟨_,P,hP⟩ := (mem_pathSets _ _ _ _ _).mp (htarget e)
    have he : e.val∈P.edges := hP.symm ▸ hinter e
    have hg : g.val∈P.edges := (hP.trans h).symm ▸ hinter g
    rcases hx with rfl|rfl
    · exact P.initial_incident_unique he hg (hi e) (hi g)
    · exact P.terminal_incident_unique he hg (hi e) (hi g)
  change (∑ e ∈ I, w e) ≤ ∑ S ∈ pathSets G F s t, edgeMass w S
  rw [← Finset.sum_attach I w]
  calc
    (∑ e ∈ I.attach, w e.val) ≤ ∑ e ∈ I.attach, edgeMass w (f e) := by
      apply Finset.sum_le_sum
      intro e _
      have hF := ((mem_pathSets _ _ _ _ _).mp (htarget e)).1
      exact edgeMass_ge_edge w _ (hinter e) (fun a ha => hw a (hF ha))
    _ = ∑ S ∈ I.attach.image f, edgeMass w S := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro S h
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
      exact htarget e)

def someEmbedding (E : Type v) : E ↪ Option E := ⟨some,Option.some_injective E⟩

noncomputable def realPart (S : Finset (Option E)) : Finset E :=
  S.filterMap id (by
    intro a b e ha hb
    cases a <;> cases b <;> simp_all)

@[simp] theorem mem_realPart (S : Finset (Option E)) (e : E) :
    e∈realPart S ↔ some e∈S := by
  simp [realPart]

noncomputable def augmented (F : Finset E) : Finset (Option E) := by
  classical
  exact insert none (F.map (someEmbedding E))

theorem realPart_subset {S : Finset (Option E)} {F : Finset E} (h : S⊆augmented F) :
    realPart S ⊆ F := by
  intro e he
  have h' := h ((mem_realPart S e).mp he)
  simpa [augmented,someEmbedding] using h'

theorem option_ext {S T : Finset (Option E)} (h : realPart S=realPart T)
    (hv : (none∈S ↔ none∈T)) : S=T := by
  ext e
  cases e with
  | none => exact hv
  | some e => rw [← mem_realPart,← mem_realPart,h]

def augmentedWeight (w : E→ℕ) (p : ℕ) : Option E → ℕ :=
  fun e => e.elim p w

theorem augmentedWeight_positive (w : E→ℕ) (p : ℕ) (hw : ∀ e, 1 ≤ w e) (hp : 1 ≤ p) :
    ∀ e, 1 ≤ augmentedWeight w p e := by
  intro e
  cases e with
  | none => exact hp
  | some e => exact hw e

theorem edgeMass_augmented (w : E→ℕ) (p : ℕ) (S : Finset (Option E)) :
    edgeMass (augmentedWeight w p) S =
      edgeMass w (realPart S) * (if none∈S then p else 1) := by
  classical
  let T := (realPart S).map (someEmbedding E)
  have ht : none ∉ T := by simp [T,someEmbedding]
  have hS : realPart T=realPart S := by
    ext e
    simp [T,someEmbedding]
  have hprod : edgeMass (augmentedWeight w p) T = edgeMass w (realPart S) := by
    simp [edgeMass,T,someEmbedding,augmentedWeight]
  by_cases hh : none∈S
  · have H : S=insert none T := option_ext (by
      ext e
      simp only [mem_realPart]
      have h := Finset.ext_iff.mp hS e
      simpa using h.symm) (by simp [hh])
    calc
      edgeMass (augmentedWeight w p) S =
          edgeMass (augmentedWeight w p) (insert none T) := congrArg _ H
      _ = p * edgeMass w (realPart S) := by
        change ∏ e ∈ insert none T, augmentedWeight w p e = _
        rw [Finset.prod_insert ht]
        exact congrArg (p * ·) hprod
      _ = _ := by simp [hh,Nat.mul_comm]
  · have H : S=T := option_ext hS.symm (by simp [hh,ht])
    calc
      edgeMass (augmentedWeight w p) S = edgeMass (augmentedWeight w p) T := congrArg _ H
      _ = _ := by simp [hh,hprod]

end
end Kuratowski

