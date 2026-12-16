import Kuratowski.QuadraticTrace
import Mathlib.Tactic.FinCases

/-! Exact quadratic-span base for a one-interior-vertex, three-foot Frame. -/
namespace Kuratowski.C3Seed
open scoped BigOperators
open Kuratowski.LabelContraction
open scoped Classical

universe u
noncomputable section

abbrev F₂ := Kuratowski.BinaryCycles.F₂
abbrev Foot := Empty ⊕ Fin 3
abbrev Mat := Foot → Foot → F₂

def threeFootFrame {C : Type u} (labels : Fin 3 ↪ C) : Frame Unit C Empty (Fin 3) where
  inside := ⟨Empty.elim⟩
  foot i := ((), labels i)

abbrev code (i : Fin 3) : Foot := .inr i

def sumFeet : (Foot → F₂) →ₗ[F₂] F₂ where
  toFun x := ∑ i, x (code i)
  map_add' x y := by simp [Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c x := by simp [Finset.mul_sum, smul_eq_mul, Pi.smul_apply]

@[simp] theorem sumFeet_apply (x : Foot → F₂) :
    sumFeet x = ∑ i, x (code i) := rfl

theorem boundary_three_feet {C : Type u} (labels : Fin 3 ↪ C) (x : Foot → F₂) :
    BinaryCycles.boundary (merged (threeFootFrame labels)) x =
      (sumFeet x) • (BinaryCycles.atom (some ()) + BinaryCycles.atom (none : Option Unit)) := by
  change (∑ e : Foot, x e • BinaryCycles.edgeDir (merged (threeFootFrame labels)) e) = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty,zero_add]
  rw [sumFeet_apply,Finset.sum_smul]
  rfl

theorem cycle_iff_even {C : Type u} (labels : Fin 3 ↪ C) (x : Foot → F₂) :
    x ∈ BinaryCycles.cycle (merged (threeFootFrame labels)) ↔ sumFeet x=0 := by
  change BinaryCycles.boundary (merged (threeFootFrame labels)) x = 0 ↔ _
  rw [boundary_three_feet]
  constructor
  · intro h
    have hh := congrArg (fun z : Option Unit → F₂ => z none) h
    simpa [BinaryCycles.atom, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh
  · intro h
    simp [h]

theorem cycle_rank_two {C : Type u} (labels : Fin 3 ↪ C) :
    Module.finrank F₂ (BinaryCycles.cycle (merged (threeFootFrame labels))) = 2 := by
  have he : BinaryCycles.cycle (merged (threeFootFrame labels)) = LinearMap.ker sumFeet := by
    ext x
    exact cycle_iff_even labels x
  have hsurj : Function.Surjective sumFeet := by
    intro a
    refine ⟨fun f => if f=code 0 then a else 0,?_⟩
    rw [sumFeet_apply,Fin.sum_univ_three]
    simp
  have hRange := LinearMap.range_eq_top.mpr hsurj
  have hh := LinearMap.finrank_range_add_finrank_ker sumFeet
  have htop : Module.finrank F₂ (⊤ : Submodule F₂ F₂) = 1 :=
    (Submodule.topEquiv : (⊤ : Submodule F₂ F₂) ≃ₗ[F₂] F₂).finrank_eq.trans (Module.finrank_self _)
  rw [hRange,htop,Module.finrank_pi] at hh
  have hcard : Fintype.card Foot = 3 := by simp [Foot]
  rw [hcard] at hh
  rw [he]
  exact Nat.add_left_cancel (n:=1) hh

def pairVec (i j : Fin 3) : Foot → F₂ :=
  fun e => if e=code i ∨ e=code j then 1 else 0

def square (x : Foot → F₂) : Mat := fun i j => x i*x j

def threeSquares : Set Mat := {M | ∃ i j : Fin 3, i≠j ∧ M=square (pairVec i j)}

def seedMatrices {C : Type u} (labels : Fin 3 ↪ C) : Submodule F₂ Mat where
  carrier := {M | (∀ i j, M i j = M j i) ∧
                   ∀ j, (fun i => M i j)∈BinaryCycles.cycle (merged (threeFootFrame labels))}
  zero_mem' := ⟨by simp,fun _ => (BinaryCycles.cycle (merged (threeFootFrame labels))).zero_mem⟩
  add_mem' := by
    intro A B hA hB
    refine ⟨fun i j => ?_,fun j => ?_⟩
    · change A i j + B i j = A j i + B j i
      rw [hA.1,hB.1]
    · exact (BinaryCycles.cycle (merged (threeFootFrame labels))).add_mem (hA.2 j) (hB.2 j)
  smul_mem' := by
    intro a M hM
    refine ⟨fun i j => ?_,fun j => ?_⟩
    · change a • M i j = a • M j i
      rw [hM.1]
    · exact (BinaryCycles.cycle (merged (threeFootFrame labels))).smul_mem a (hM.2 j)

private theorem pairVec_even (i j : Fin 3) (hne : i≠j) : sumFeet (pairVec i j)=0 := by
  rw [sumFeet_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hne rfl) | decide

private theorem eq_add_of_add_three_zero {a b c : F₂} (h : a+b+c=0) : a=b+c := by
  rw [add_assoc] at h
  have hz : -(b+c)=b+c := (eq_neg_of_add_eq_zero_left
    (TripodRank.add_self_char_two (b+c))).symm
  exact (eq_neg_of_add_eq_zero_left h).trans hz

private theorem square_in_seed {C : Type u} (labels : Fin 3 ↪ C) (i j : Fin 3)
    (hne : i≠j) : square (pairVec i j) ∈ seedMatrices labels := by
  constructor
  · intro a b
    exact mul_comm _ _
  · intro k
    rw [cycle_iff_even,sumFeet_apply]
    change (∑ t, pairVec i j (code t) * pairVec i j k)=0
    rw [←Finset.sum_mul,←sumFeet_apply,pairVec_even i j hne,zero_mul]

private theorem matrix_from_offdiag {C : Type u} {labels : Fin 3 ↪ C}
    {M : Mat} (h : M∈seedMatrices labels) :
    M = (M (code 0) (code 1)) • square (pairVec 0 1) +
        (M (code 0) (code 2)) • square (pairVec 0 2) +
        (M (code 1) (code 2)) • square (pairVec 1 2) := by
  have sy := h.1
  have hc (i : Fin 3) : M (code 0) (code i) + M (code 1) (code i) + M (code 2) (code i)=0 := by
    have hh := (cycle_iff_even labels _).mp (h.2 (code i))
    rwa [sumFeet_apply,Fin.sum_univ_three] at hh
  have h₀ : M (code 0) (code 0)=M (code 0) (code 1)+M (code 0) (code 2) := by
    apply eq_add_of_add_three_zero
    rw [← sy (code 1) (code 0),← sy (code 2) (code 0)]
    exact hc 0
  have h₁ : M (code 1) (code 1)=M (code 0) (code 1)+M (code 1) (code 2) := by
    apply eq_add_of_add_three_zero
    rw [← sy (code 2) (code 1),add_comm (M (code 1) (code 1)) (M (code 0) (code 1))]
    exact hc 1
  have h₂ : M (code 2) (code 2)=M (code 0) (code 2)+M (code 1) (code 2) := by
    have h' := hc 2
    rw [add_comm] at h'
    exact (eq_neg_of_add_eq_zero_left h').trans
      (eq_neg_of_add_eq_zero_left (TripodRank.add_self_char_two _)).symm
  funext a b
  rcases a with a | i <;> rcases b with b | j
  · exact a.elim
  · exact a.elim
  · exact b.elim
  · fin_cases i <;> fin_cases j <;>
      simp [square,pairVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₀,h₁,h₂,
        sy (code 1) (code 0),sy (code 2) (code 0),sy (code 2) (code 1)]

theorem three_squares_span {C : Type u} (labels : Fin 3 ↪ C) :
    Submodule.span F₂ threeSquares = seedMatrices labels := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,j,h,rfl⟩; exact square_in_seed labels i j h)
  · intro M hM
    have contains (i j : Fin 3) (h : i≠j) : square (pairVec i j) ∈ Submodule.span F₂ threeSquares :=
      Submodule.subset_span ⟨i,j,h,rfl⟩
    rw [matrix_from_offdiag hM]
    apply Submodule.add_mem _ (Submodule.add_mem _ _ _) _
    · exact Submodule.smul_mem _ _ (contains 0 1 (by decide))
    · exact Submodule.smul_mem _ _ (contains 0 2 (by decide))
    · exact Submodule.smul_mem _ _ (contains 1 2 (by decide))

#print axioms cycle_rank_two
#print axioms three_squares_span

theorem three_squares_independent_coefficients (a b c : F₂)
    (h : a • square (pairVec 0 1) + b • square (pairVec 0 2) + c • square (pairVec 1 2) = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  refine ⟨?_,?_,?_⟩
  · have hh := congrArg (fun M : Mat => M (code 0) (code 1)) h
    simpa [square,pairVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh
  · have hh := congrArg (fun M : Mat => M (code 0) (code 2)) h
    simpa [square,pairVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh
  · have hh := congrArg (fun M : Mat => M (code 1) (code 2)) h
    simpa [square,pairVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh

section
variable {C : Type u} [LinearOrder C] (labels : Fin 3 ↪ C)

abbrev ThreeFootFullEdge := FullEdge (C:=C) (E:=Empty) (F:=Fin 3)

def footEdge (i : Fin 3) : ThreeFootFullEdge (C:=C) :=
  expandMerged (C:=C) (code i)

def pairRank (i : Fin 3) : Unit ⊕ C → ℕ
  | .inl _ => 1
  | .inr c => if c=labels i then 0 else 2

def pairRamp {i j : Fin 3} (hne : i≠j) :
    Graph.Ramp (full (threeFootFrame labels)) (pairRank labels i) (.inr (labels i))
      (.inr (labels j)) :=
  .cons (footEdge i) (Or.inr rfl) (by simp [pairRank])
    (.cons (footEdge j) (Or.inl rfl) (by
      have hh : labels j ≠ labels i := fun h => hne (labels.injective h.symm)
      change 1 < (if labels j=labels i then 0 else 2)
      simp [hh]) (.nil _))

def cleanPairPath {i j : Fin 3} (hne : i≠j) :
    (full (threeFootFrame labels)).Path (.inr (labels i)) (.inr (labels j)) :=
  (pairRamp labels hne).toPath (fun h => hne (labels.injective (Sum.inr.inj h)))

theorem cleanPairPath_support {i j : Fin 3} (hne : i≠j) :
    (cleanPairPath labels hne).edges = ({code i,code j} : Finset Foot).map
      (expandMerged (C:=C)) := by
  rw [cleanPairPath,Graph.Ramp.path_edges,Finset.map_insert,Finset.map_singleton]
  simp [pairRamp, Graph.Ramp.support, Graph.Ramp.edgesList, footEdge]

theorem cleanPairPath_interior {i j : Fin 3} (hne : i≠j)
    {v : Unit ⊕ C} (h : (cleanPairPath labels hne).Interior v) : v=.inl () := by
  obtain ⟨k,hk₀,hk₁,hv⟩ := h
  have hk : k.val=1 := by
    have hh := k.isLt
    have h₀ : k.val≠0 := fun h => hk₀ (Fin.ext h)
    have h₁ : k.val≠2 := fun h => hk₁ (Fin.ext h)
    change k.val<3 at hh
    omega
  have he : k=⟨1,by change 1<3; decide⟩ := Fin.ext hk
  subst k
  exact hv.symm

def CleanTrace (x : Foot → F₂) : Prop :=
  ∃ (c d : C) (P : (full (threeFootFrame labels)).Path (.inr c) (.inr d))
    (S : Finset Foot), c≠d ∧ (∀ v, P.Interior v → ∃ u : Unit, v=.inl u) ∧
      P.edges=S.map (expandMerged (C:=C)) ∧ x=BinaryCycles.indicator S

private theorem pair_indicator {i j : Fin 3} :
    BinaryCycles.indicator ({code i,code j} : Finset Foot) = pairVec i j := by
  funext e
  simp [BinaryCycles.indicator,pairVec]

theorem clean_pair_trace {i j : Fin 3} (hne : i≠j) :
    CleanTrace labels (pairVec i j) :=
  ⟨labels i,labels j,cleanPairPath labels hne,{code i,code j},
    fun h => hne (labels.injective h),fun _ h => ⟨(),cleanPairPath_interior labels hne h⟩,
    cleanPairPath_support labels hne,pair_indicator.symm⟩

theorem clean_trace_is_pair {x : Foot → F₂} (h : CleanTrace labels x) :
    ∃ i j : Fin 3, i≠j ∧ x=pairVec i j := by
  obtain ⟨c,d,P,S,hcd,hinside,hS,hx⟩ := h
  have hlen_le : P.length≤2 := by
    by_contra ht
    let i : Fin (P.length+1) := ⟨1,by omega⟩
    let j : Fin (P.length+1) := ⟨2,by omega⟩
    have hi₀ : i ≠ 0 := by
      intro h; have h' := congrArg (fun a : Fin (P.length+1) => a.val) h
      change 1=0 at h'; omega
    have hj₀ : j ≠ 0 := by
      intro h; have h' := congrArg (fun a : Fin (P.length+1) => a.val) h
      change 2=0 at h'; omega
    have hi₁ : i ≠ Fin.last P.length := by
      intro h; have h' := congrArg (fun a : Fin (P.length+1) => a.val) h
      change 1=P.length at h'; omega
    have hj₁ : j ≠ Fin.last P.length := by
      intro h; have h' := congrArg (fun a : Fin (P.length+1) => a.val) h
      change 2=P.length at h'; omega
    obtain ⟨a,ha⟩ := hinside _ ⟨i,hi₀,hi₁,rfl⟩
    obtain ⟨b,hb⟩ := hinside _ ⟨j,hj₀,hj₁,rfl⟩
    cases a
    cases b
    have h := P.vertex.injective (ha.trans hb.symm)
    have h' := congrArg (fun a : Fin (P.length+1) => a.val) h
    change 1=2 at h'
    omega
  have hlen_ne : P.length≠1 := by
    intro h
    let i : Fin P.length := ⟨0,P.positive⟩
    have hi₀ : i.castSucc=0 := Fin.ext rfl
    have hi₁ : i.succ=Fin.last P.length := Fin.ext h.symm
    have hp : P.edge i∈P.edges := (P.mem_edges _).mpr ⟨i,rfl⟩
    rw [hS] at hp
    obtain ⟨a,ha,hmap⟩ := Finset.mem_map.mp hp
    have hadj := P.adjacent i
    rw [hi₀,hi₁,P.first,P.last,←hmap] at hadj
    rcases a with a | k
    · exact a.elim
    · change ((Sum.inl () : Unit ⊕ C), Sum.inr (labels k)) = (.inr c,.inr d) ∨
        ((Sum.inl () : Unit ⊕ C), Sum.inr (labels k)) = (.inr d,.inr c) at hadj
      rcases hadj with h | h <;> cases h
  have hlen : P.length=2 := by have hp := P.positive; omega
  have hCard : S.card=2 := by
    have hn : P.edges.card=P.length := by simp [Graph.Path.edges]
    rw [hS,Finset.card_map,hlen] at hn
    exact hn
  obtain ⟨e,f,hef,hS⟩ := Finset.card_eq_two.mp hCard
  subst S
  rcases e with e | i
  · exact e.elim
  rcases f with f | j
  · exact f.elim
  exact ⟨i,j,fun hh => hef (congrArg Sum.inr hh),hx.trans pair_indicator⟩

theorem clean_trace_squares_span :
    Submodule.span F₂ {M : Mat | ∃ x, CleanTrace labels x ∧ M=square x} =
      seedMatrices labels := by
  rw [← three_squares_span labels]
  congr 1
  ext M
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,j,hne,rfl⟩ := clean_trace_is_pair labels hx
    exact ⟨i,j,hne,rfl⟩
  · rintro ⟨i,j,hne,rfl⟩
    exact ⟨pairVec i j,clean_pair_trace labels hne,rfl⟩

theorem generic_clean_trace_iff (z : Foot → F₂) :
    z ∈ LabelContraction.CleanTrace (threeFootFrame labels) ↔ CleanTrace labels z := by
  constructor
  · rintro ⟨c,d,Q,S,hQ,hS,hz⟩
    exact ⟨c,d,Q,S,fun hh => Q.endpoints_ne (congrArg Sum.inr hh),hQ,hS,
      hz.trans (congrArg (fun de => @BinaryCycles.indicator Foot de S) (Subsingleton.elim _ _))⟩
  · rintro ⟨c,d,Q,S,_,hQ,hS,hz⟩
    exact ⟨c,d,Q,S,hQ,hS,
      hz.trans (congrArg (fun de => @BinaryCycles.indicator Foot de S) (Subsingleton.elim _ _))⟩

omit [LinearOrder C] in
theorem generic_target_eq :
    C3Target (threeFootFrame labels) = seedMatrices labels := by
  ext M
  constructor
  · intro hm
    exact ⟨hm.1,hm.2.1⟩
  · intro hm
    exact ⟨hm.1,hm.2,by
      rintro _ _ ⟨i,j,rfl,rfl,hij,hlabel⟩
      exact False.elim (hij (labels.injective hlabel))⟩

theorem generic_gram_eq :
    C3Gram (threeFootFrame labels) = C3Target (threeFootFrame labels) := by
  rw [C3Gram,generic_target_eq,←clean_trace_squares_span]
  congr 1
  ext M
  change (∃ z, z∈LabelContraction.CleanTrace (threeFootFrame labels) ∧
    PortCoordinates.square z=M) ↔ (∃ z, CleanTrace labels z ∧ M=square z)
  simp only [generic_clean_trace_iff,eq_comm (a:=M)]
  rfl

#print axioms generic_gram_eq

#print axioms cleanPairPath_support
#print axioms clean_trace_is_pair
#print axioms clean_trace_squares_span
#print axioms three_squares_independent_coefficients

end

end
end Kuratowski.C3Seed
