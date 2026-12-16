import Kuratowski.Mass
import Mathlib.Data.Fintype.Option

/-! The exact two-pole lifting budget. The lift validity premise is stated
separately so this file does not infer a subdivision merely from a paid trace. -/
namespace Kuratowski
open scoped BigOperators
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v}

structure TwoPole (G : Graph V E) where
  left : Finset E
  right : Finset E
  apart : Disjoint left right
  s : V
  t : V
  distinct : s≠t
  common : ∀ x : V, (∃ e∈left, G.Incident e x) → (∃ e∈right, G.Incident e x) → x=s ∨ x=t

namespace TwoPole
variable {G : Graph V E}

/-- Replace a virtual edge with one opposite path, or replace nothing. -/
def choices (S : Finset (Option E)) (P : Finset (Finset E)) : Finset (Finset E) :=
  if none∈S then P else {∅}

def fiber (S : Finset (Option E)) (P : Finset (Finset E)) : Finset (Finset E) :=
  (choices S P).image (fun T => realPart S ∪ T)

theorem choices_subset {F S : Finset E} {K : Finset (Option E)} {s t : V}
    (h : S∈choices K (pathSets G F s t)) : S⊆F := by
  by_cases hv : none∈K
  · exact ((mem_pathSets _ _ _ _ _).mp (by simpa [choices,hv] using h)).1
  · have hs : S=∅ := by simpa [choices,hv] using h
    simp [hs]

theorem choices_empty_iff {F S : Finset E} {K : Finset (Option E)} {s t : V}
    (h : S∈choices K (pathSets G F s t)) : S=∅ ↔ none∉K := by
  by_cases hv : none∈K
  · have hp : S∈pathSets G F s t := by simpa [choices,hv] using h
    have hh := Finset.nonempty_iff_ne_empty.mp (pathSet_nonempty hp)
    simp [hv,hh]
  · have hs : S=∅ := by simpa [choices,hv] using h
    simp [hv,hs]

theorem choices_degree {F S : Finset E} {K : Finset (Option E)} {s t : V}
    (h : S∈choices K (pathSets G F s t)) (x : V) : G.degreeOn S x ≤ 2 := by
  by_cases hv : none∈K
  · have hp : S∈pathSets G F s t := by simpa [choices,hv] using h
    obtain ⟨_,P,rfl⟩ := (mem_pathSets _ _ _ _ _).mp hp
    exact P.degree_le_two x
  · have hs : S=∅ := by simpa [choices,hv] using h
    simp [hs,Graph.degreeOn_eq]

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

private theorem fiber_sum {A B : Finset E} (hab : Disjoint A B) (w : E→ℕ)
    (s t : V) {K : Finset (Option E)} (hK : realPart K ⊆ A) :
    ∑ S ∈ fiber K (pathSets G B s t), edgeMass w S =
    edgeMass (augmentedWeight w (pathMass G B w s t)) K := by
  unfold fiber
  rw [Finset.sum_image (fiber_inj (G:=G) hab hK s t),edgeMass_augmented]
  have hm (S : Finset E) (hS : S ∈ choices K (pathSets G B s t)) :
      edgeMass w (realPart K ∪ S) = edgeMass w (realPart K) * edgeMass w S := by
    exact Finset.prod_union (hab.mono hK (choices_subset hS))
  have hs : ∑ S ∈ choices K (pathSets G B s t), edgeMass w S =
      if none∈K then pathMass G B w s t else 1 := by
    by_cases h : none∈K <;> simp [choices,h,edgeMass,pathMass]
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

def lifts [Fintype E] (G : Graph V E) (A B : Finset E) (s t : V) :
    Finset (Finset E) :=
  (kuratowskiSets (G.addVirtual s t) (augmented A)).biUnion
    (fun K => fiber K (pathSets G B s t))

theorem lifted_sum [Fintype E] {A B : Finset E} (hab : Disjoint A B)
    (w : E→ℕ) (s t : V) :
    (∑ S ∈ lifts G A B s t, edgeMass w S) =
      weightedCount (G.addVirtual s t) (augmentedWeight w (pathMass G B w s t)) (augmented A) := by
  have pairs : (kuratowskiSets (G.addVirtual s t) (augmented A) : Set (Finset (Option E))).PairwiseDisjoint
      (fun K => fiber K (pathSets G B s t)) := by
    intro K hK L hL hne
    exact fibers_pairwise hab s t
      (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1)
      (realPart_subset ((mem_kuratowskiSets _ _ _).mp hL).1) hne
  rw [lifts,Finset.sum_biUnion pairs,weightedCount]
  exact Finset.sum_congr rfl (fun K hK => fiber_sum hab w s t
    (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1))

private theorem degree_without_left {P Q : Finset E} {x : V}
    (hx : ¬∃ e∈P, G.Incident e x) :
    G.degreeOn (P∪Q) x = G.degreeOn Q x := by
  rw [Graph.degreeOn_eq,Graph.degreeOn_eq]
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨he,hx'⟩
    exact ⟨he.resolve_left (fun hp => hx ⟨e,hp,hx'⟩),hx'⟩
  · intro h
    exact ⟨Or.inr h.1,h.2⟩

theorem no_double_trace (Z : TwoPole G) {P Q : Finset E}
    (hP : P⊆Z.left) (hQ : Q⊆Z.right)
    (dP : ∀ x, G.degreeOn P x≤2) (dQ : ∀ x, G.degreeOn Q x≤2) :
    ¬ IsKuratowski G (P∪Q) := by
  rintro ⟨k,D,hD⟩
  have hbranch (b : k.Vertex) : D.branch b ∈ ({Z.s,Z.t} : Finset V) := by
    have hd := D.kuratowski_branch_degree b
    rw [hD] at hd
    have hp : ∃ e∈Z.left, G.Incident e (D.branch b) := by
      by_contra hn
      have hh := degree_without_left (Q:=Q) (fun ⟨e,he,h⟩ => hn ⟨e,hP he,h⟩)
      rw [hh] at hd
      exact (by have hu := dQ (D.branch b); omega)
    have hq : ∃ e∈Z.right, G.Incident e (D.branch b) := by
      by_contra hn
      have hh := degree_without_left (Q:=P) (fun ⟨e,he,h⟩ => hn ⟨e,hQ he,h⟩)
      rw [Finset.union_comm,hh] at hd
      exact (by have hu := dP (D.branch b); omega)
    simpa using Z.common (D.branch b) hp hq
  have hs : Finset.univ.map D.branch ⊆ ({Z.s,Z.t} : Finset V) := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hx
    exact hbranch b
  have hc := (Finset.card_le_card hs).trans Finset.card_le_two
  rw [Finset.card_map, Finset.card_univ] at hc
  have hn := k.vertex_card
  omega

/-- This asks for actual finite-graph subdivision witnesses after a path
replacement, not merely that the same edge products can be charged. -/
def ValidLifts [Fintype E] (G : Graph V E) (A B : Finset E) (s t : V) : Prop :=
  ∀ S∈lifts G A B s t, IsKuratowski G S

private theorem lifted_subset [Fintype E] {A B : Finset E} {s t : V} {U : Finset E}
    (h : U∈lifts G A B s t) : U ⊆ A∪B := by
  obtain ⟨K,hK,hu⟩ := Finset.mem_biUnion.mp h
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.union_subset_union
    (realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1) (choices_subset hP)

theorem lifts_disjoint [Fintype E] (Z : TwoPole G)
    (hleft : ValidLifts G Z.left Z.right Z.s Z.t) :
    Disjoint (lifts G Z.left Z.right Z.s Z.t) (lifts G Z.right Z.left Z.s Z.t) := by
  apply Finset.disjoint_left.mpr
  intro U hU hU'
  obtain ⟨K,hK,hKu⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨L,hL,hLu⟩ := Finset.mem_biUnion.mp hU'
  obtain ⟨Q,hQ,hQU⟩ := Finset.mem_image.mp hKu
  obtain ⟨P,hP,hPU⟩ := Finset.mem_image.mp hLu
  have hdK := realPart_subset ((mem_kuratowskiSets _ _ _).mp hK).1
  have hdL := realPart_subset ((mem_kuratowskiSets _ _ _).mp hL).1
  have hPL := choices_subset hP
  have hQR := choices_subset hQ
  have heq : realPart K ∪ Q = P ∪ realPart L := hQU.trans (hPU.symm.trans (Finset.union_comm _ _))
  have he := congrArg (fun F : Finset E => F ∩ Z.left) heq
  rw [union_trace_left Z.apart hdK hQR,union_trace_left Z.apart hPL hdL] at he
  have hu : U=P∪Q := hQU.symm.trans (congrArg (fun F : Finset E => F∪Q) he)
  exact (Z.no_double_trace hPL hQR (choices_degree hP) (choices_degree hQ))
    (hu ▸ hleft U hU)

/-- This combines the exact equalities, with no numerical losses for
parallel real edges or for a subdivision using the virtual edge. -/
theorem weighted_split_le [Fintype E] (Z : TwoPole G) (w : E→ℕ)
    (hleft : ValidLifts G Z.left Z.right Z.s Z.t)
    (hright : ValidLifts G Z.right Z.left Z.s Z.t) :
    weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.right w Z.s Z.t)) (augmented Z.left) +
      weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.left w Z.s Z.t)) (augmented Z.right) ≤
      weightedCount G w (Z.left∪Z.right) := by
  rw [← lifted_sum Z.apart,← lifted_sum Z.apart.symm,← Finset.sum_union (Z.lifts_disjoint hleft)]
  apply Finset.sum_le_sum_of_subset
  intro U hU
  apply (mem_kuratowskiSets _ _ _).mpr
  rcases Finset.mem_union.mp hU with h|h
  · exact ⟨lifted_subset h,hleft U h⟩
  · exact ⟨Finset.union_comm Z.right Z.left ▸ lifted_subset h,hright U h⟩

end TwoPole
end
end Kuratowski

