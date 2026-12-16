import Kuratowski.RealPrices
import Kuratowski.LiftSubdivision

/-! Exact two-pole lifting budget for real edge prices. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL TwoPole
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E}

private def product (w : E → ℝ) (F : Finset E) : ℝ := ∏ e ∈ F, w e

private theorem union_trace_left {A B L R : Finset E} (hab : Disjoint A B)
    (hl : L⊆A) (hr : R⊆B) : (L ∪ R) ∩ A = L := by
  ext e
  constructor
  · intro h
    rcases (Finset.mem_union.mp (Finset.mem_inter.mp h).1) with he|he
    · exact he
    · exact (Finset.disjoint_left.mp hab (Finset.mem_inter.mp h).2 (hr he)).elim
  · intro he
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left R he,hl he⟩

private theorem union_trace_right {A B L R : Finset E} (hab : Disjoint A B)
    (hl : L⊆A) (hr : R⊆B) : (L ∪ R) ∩ B = R := by
  rw [Finset.union_comm]
  exact union_trace_left hab.symm hr hl

private theorem fiber_inj {A B : Finset E} (hab : Disjoint A B)
    {K : Finset (Option E)} (hK : realPart K ⊆ A) (s t : V) :
    Set.InjOn (fun T => realPart K ∪ T) (choices K (pathSets G B s t)) := by
  intro T hT T' hT' hh
  have he := congrArg (fun U : Finset E => U ∩ B) hh
  rw [union_trace_right hab hK (choices_subset hT),
      union_trace_right hab hK (choices_subset hT')] at he
  exact he

private theorem product_virtual (w : E→ℝ) (p : ℝ) (S : Finset (Option E)) :
    product (virtual w p) S =
      product w (realPart S) * (if none∈S then p else 1) := by
  classical
  let T := (realPart S).map (someEmbedding E)
  have ht : none ∉ T := by simp [T,someEmbedding]
  have hS : realPart T=realPart S := by
    ext e
    simp [T,someEmbedding]
  have hprod : product (virtual w p) T = product w (realPart S) := by
    simp [product,T,someEmbedding,virtual]
  by_cases hh : none∈S
  · have H : S=insert none T := option_ext (by
      ext e
      simp only [mem_realPart]
      have h := Finset.ext_iff.mp hS e
      simpa using h.symm) (by simp [hh])
    calc
      product (virtual w p) S =
          product (virtual w p) (insert none T) := congrArg _ H
      _ = p * product w (realPart S) := by
        change ∏ e ∈ insert none T, virtual w p e = _
        rw [Finset.prod_insert ht]
        exact congrArg (p * ·) hprod
      _ = _ := by simp [hh,mul_comm]
  · have H : S=T := option_ext hS.symm (by simp [hh,ht])
    calc
      product (virtual w p) S = product (virtual w p) T := congrArg _ H
      _ = _ := by simp [hh,hprod]


private theorem fiber_sum {A B : Finset E} (hab : Disjoint A B) (w : E→ℝ)
    (s t : V) {K : Finset (Option E)} (hK : realPart K ⊆ A) :
    ∑ S ∈ fiber K (pathSets G B s t), product w S =
    product (virtual w (path G B w s t)) K := by
  unfold fiber
  rw [Finset.sum_image (fiber_inj (G:=G) hab hK s t),product_virtual]
  have hm (S : Finset E) (hS : S ∈ choices K (pathSets G B s t)) :
      product w (realPart K ∪ S) = product w (realPart K) * product w S := by
    exact Finset.prod_union (hab.mono hK (choices_subset hS))
  have hs : ∑ S ∈ choices K (pathSets G B s t), product w S =
      if none∈K then path G B w s t else 1 := by
    by_cases h : none∈K <;> simp [choices,h,product,path]
  rw [← hs,Finset.mul_sum]
  exact Finset.sum_congr rfl hm

private theorem fibers_pairwise {A B : Finset E} (hab : Disjoint A B)
    (s t : V) {K L : Finset (Option E)} (hK : realPart K⊆A) (hL : realPart L⊆A)
    (hne : K≠L) :
    Disjoint (fiber K (pathSets G B s t)) (fiber L (pathSets G B s t)) := by
  apply Finset.disjoint_left.mpr
  intro U hu hv
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨Q,hQ,hPQ⟩ := Finset.mem_image.mp hv
  apply hne
  have hr := congrArg (fun F : Finset E => F∩A) hPQ
  have hp := congrArg (fun F : Finset E => F∩B) hPQ
  rw [union_trace_left hab hL (choices_subset hQ),
      union_trace_left hab hK (choices_subset hP)] at hr
  rw [union_trace_right hab hL (choices_subset hQ),
      union_trace_right hab hK (choices_subset hP)] at hp
  apply option_ext hr.symm
  have hs := (choices_empty_iff hP).symm.trans ((by rw [hp]) : P=∅ ↔ Q=∅)
  simpa only [not_not] using not_congr (hs.trans (choices_empty_iff hQ))

theorem lifted_sum [Fintype E] {A B : Finset E} (hab : Disjoint A B)
    (w : E→ℝ) (s t : V) :
    (∑ S ∈ lifts G A B s t, product w S) =
      realWeightedCount (G.addVirtual s t) (virtual w (path G B w s t)) (augmented A) := by
  have pairs : (kuratowskiSets (G.addVirtual s t) (augmented A) : Set (Finset (Option E))).PairwiseDisjoint
      (fun K => fiber K (pathSets G B s t)) := by
    intro K hK L hL hne
    exact fibers_pairwise hab s t
      (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1)
      (realPart_subset ((mem_kuratowskiSets _ _ _).mp hL).1) hne
  rw [lifts,Finset.sum_biUnion pairs,realWeightedCount]
  exact Finset.sum_congr rfl (fun K hK => fiber_sum hab w s t
    (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1))

private theorem lifted_subset [Fintype E] {A B : Finset E} {s t : V} {U : Finset E}
    (h : U∈lifts G A B s t) : U ⊆ A∪B := by
  obtain ⟨K,hK,hu⟩ := Finset.mem_biUnion.mp h
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.union_subset_union
    (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1) (choices_subset hP)

theorem split_real [Fintype E] (Z : TwoPole G) (w : E→ℝ)
    (hw : ∀ e, 1 ≤ w e) :
    realWeightedCount (G.addVirtual Z.s Z.t)
        (virtual w (path G Z.right w Z.s Z.t)) (augmented Z.left) +
      realWeightedCount (G.addVirtual Z.s Z.t)
        (virtual w (path G Z.left w Z.s Z.t)) (augmented Z.right) ≤
      realWeightedCount G w (Z.left∪Z.right) := by
  have hleft := Z.validLifts
  have hright := Z.reverseSides.validLifts
  rw [← lifted_sum Z.apart,← lifted_sum Z.apart.symm,← Finset.sum_union (Z.lifts_disjoint hleft)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => ?_)
  · intro U hU
    apply (mem_kuratowskiSets _ _ _).mpr
    rcases Finset.mem_union.mp hU with h|h
    · exact ⟨lifted_subset h,hleft U h⟩
    · exact ⟨Finset.union_comm Z.right Z.left ▸ lifted_subset h,hright U h⟩

  · exact Finset.prod_nonneg (fun e _ => (zero_le_one : (0 : ℝ) ≤ 1) |>.trans (hw e))

#print axioms split_real
end
end Kuratowski.SupportCuts.Prices
