import Kuratowski.RealPrices

/-! The transfer identities for real prices on edge names, and passage
from a fixed integral decorated ledger to the same ledger over ℝ. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL CoreBridges
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

/-- Only disjointness and inclusion are needed for the zero/one join;
a spanning subdivision, if any, can simply remain unused. -/
theorem disjoint_real [Fintype E] (G : Graph V E) (hd : Disjoint A B) (w : E→ℝ) (hw : ∀ e, 1 ≤ w e) :
    realWeightedCount G w A + realWeightedCount G w B ≤ realWeightedCount G w (A ∪ B) := by
  have d : Disjoint (kuratowskiSets G A) (kuratowskiSets G B) := by
    refine Finset.disjoint_left.mpr ?_
    intro S hA hB
    obtain ⟨ha,hS⟩ := (mem_kuratowskiSets _ _ _).mp hA
    obtain ⟨hb,_⟩ := (mem_kuratowskiSets _ _ _).mp hB
    obtain ⟨e,he⟩ := support_nonempty hS
    exact Finset.disjoint_left.mp hd (ha he) (hb he)
  unfold realWeightedCount
  rw [← Finset.sum_union d]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    Finset.prod_nonneg (fun e _ => zero_le_one.trans (hw e)))
  intro S hs
  rw [mem_kuratowskiSets]
  rcases Finset.mem_union.mp hs with h|h
  · obtain ⟨hA,hS⟩ := (mem_kuratowskiSets _ _ _).mp h
    exact ⟨hA.trans Finset.subset_union_left,hS⟩
  · obtain ⟨hB,hS⟩ := (mem_kuratowskiSets _ _ _).mp h
    exact ⟨hB.trans Finset.subset_union_right,hS⟩

theorem native_real [Fintype E] (G : Graph V E) (F : Finset E) (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) :
    realWeightedCount (native G F) (fun e => w e.val) Finset.univ ≤ realWeightedCount G w F := by
  let S := kuratowskiSets (native G F) Finset.univ
  let emb : Finset F ↪ Finset E := ⟨Finset.map (edgeInc F),Finset.map_injective _⟩
  have hm : S.map emb ⊆ kuratowskiSets G F := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨_,k,X,rfl⟩ := (mem_kuratowskiSets _ _ _).mp hU
    refine (mem_kuratowskiSets _ _ _).mpr ⟨?_,k,ambientSubdivision X,ambientSubdivision_edges X⟩
    intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp he
    exact f.property
  have hs : (∑ T ∈ S.map emb, ∏ e ∈ T, w e) ≤ realWeightedCount G w F :=
    Finset.sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ =>
      Finset.prod_nonneg (fun e _ => zero_le_one.trans (hw e)))
  rw [Finset.sum_map] at hs
  refine Eq.trans_le ?_ hs
  apply Finset.sum_congr rfl
  intro T _
  change (∏ e ∈ T, w e.val) = ∏ e ∈ T.map (edgeInc F), w e
  rw [Finset.prod_map]
  rfl

private theorem bundle_expand_real (π : E→E) (A S : Finset E) (w : E→ℝ) :
    ∑ T ∈ Bundles.expand π A S, ∏ t ∈ T, w t = ∏ x ∈ S, ∑ e ∈ Bundles.fiber π A x, w e := by
  rw [Bundles.expand,Finset.sum_image (Bundles.chooseSupport_inj π A S), Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Bundles.chooseSupport,Finset.prod_image (Bundles.choose_inj π hp).injOn]

private theorem bundle_merge_real {a b e : E} (ha : a∈F) (hb : b∈F) (hne : a≠b)
    (he : e∈F.erase b) (w : E→ℝ) :
    (∑ x ∈ Bundles.fiber (redirect a b) F e, w x) = merge a b w e := by
  unfold merge
  obtain ⟨heb,he⟩ := Finset.mem_erase.mp he
  by_cases hea : e=a
  · subst e
    have hf : Bundles.fiber (redirect a b) F a = {a,b} := by
      ext x
      by_cases hx : x=b
      · simp [Bundles.fiber,redirect,hx,hb]
      · by_cases he : x=a
        · simp [Bundles.fiber,redirect,he,ha,hne]
        · simp [Bundles.fiber,redirect,he,hx]
    rw [hf,Finset.sum_insert (by simpa),Finset.sum_singleton,ite_eq_left rfl]
  · have hf : Bundles.fiber (redirect a b) F e = {e} := by
      ext x
      by_cases hx : x=b
      · simp [Bundles.fiber,redirect,hx,Ne.symm hea,heb.symm]
      · by_cases hm : x=e
        · simp [Bundles.fiber,redirect,hm,he,heb]
        · simp [Bundles.fiber,redirect,hx,hm]
    rw [hf,Finset.sum_singleton,ite_eq_right hea]

theorem redirect_real [Fintype E] {a b : E} (ha : a∈F) (hb : b∈F) (hne : a ≠ b)
    (hp : G.Parallel a b) (w : E→ℝ) (_hw : ∀ e, 1 ≤ w e) :
    realWeightedCount G w F = realWeightedCount G (merge a b w) (F.erase b) := by
  have joins (e) : G.Joins (redirect a b e) (G.ends e).1 (G.ends e).2 := by
    by_cases h : e=b
    · subst e
      rw [redirect,ite_eq_left rfl]
      exact hp
    · rw [redirect,ite_eq_right h]
      exact Or.inl (Prod.eta _).symm
  have hd : (kuratowskiSets G (F.erase b) : Set (Finset E)).PairwiseDisjoint
      (Bundles.expand (redirect a b) F) := by
    intro S _ T _ hn
    apply Finset.disjoint_left.mpr
    intro U hU hU'
    exact hn ((Bundles.expand_image hU).symm.trans (Bundles.expand_image hU'))
  rw [realWeightedCount,realWeightedCount,
    ParallelCollapse.occurrence_fibers (G:=G) (H:=G) (redirect a b) joins F,
    redirect_image ha hne,Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro S hs
  rw [bundle_expand_real]
  exact Finset.prod_congr rfl (fun e he =>
    bundle_merge_real ha hb hne (((mem_kuratowskiSets _ _ _).mp hs).1 he) w)

def active (D : Decorated G F) : Finset (Fin D.m) :=
  Finset.univ.filter (fun i => (D.read.a i).isSome ∧ (D.read.b i).isSome)

def cardSet (D : Decorated G F) (i : Fin D.m) : Finset E :=
  ((D.read.a i).map Subtype.val).toFinset ∪ ((D.read.b i).map Subtype.val).toFinset

theorem bill_score {R : Type} [CommSemiring R] (D : Decorated G F) (w : E→R) :
    Coefficient.score (active D) (cardSet D) w =
    ∑ i, (D.read.a i).elim 0 (fun e => w e.val) * (D.read.b i).elim 0 (fun e => w e.val) := by
  rw [Coefficient.score,active,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold Coefficient.monomial cardSet
  cases h : D.read.a i with
  | none => simp
  | some a =>
    cases h' : D.read.b i with
    | none => simp
    | some b =>
      have hn : a.val ≠ b.val := fun he => D.read.distinct i a h (h'.trans
        (congrArg some (Subtype.ext he.symm)))
      simp [hn]

theorem natural_bill (D : Decorated G F) (w : E→ℕ) :
    Coefficient.score (active D) (cardSet D) w = D.bill w := bill_score D w

theorem real_bill (D : Decorated G F) (w : E→ℝ) :
    Coefficient.score (active D) (cardSet D) w = D.realBill w := bill_score D w

theorem marked_real [Fintype E] (D : Decorated G Finset.univ)
    (h : ∀ w : E→ℕ, (∀ e, 1 ≤ w e) → D.bill w ≤ weightedCount G w Finset.univ)
    (w : E→ℝ) (hw : ∀ e, 1 ≤ w e) :
    D.realBill w ≤ realWeightedCount G w Finset.univ := by
  let J := kuratowskiSets G Finset.univ
  have hx : ∀ i ∈ active D, cardSet D i ⊆ Finset.univ := fun i _ => Finset.subset_univ _
  have hy : ∀ S ∈ J, id S ⊆ Finset.univ := fun S _ => Finset.subset_univ _
  rw [← real_bill]
  apply (Coefficient.score_real_iff Finset.univ (active D) (cardSet D) J id hx hy).mpr _ w hw
  apply (Coefficient.score_nat_shift_iff Finset.univ (active D) (cardSet D) J id hx hy).mp
  intro x
  rw [natural_bill]
  exact h _ (fun e => Nat.succ_pos (x e))

#print axioms disjoint_real
#print axioms native_real
#print axioms redirect_real
#print axioms marked_real
end
end Kuratowski.SupportCuts.Prices
