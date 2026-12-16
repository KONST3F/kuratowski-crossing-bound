import Kuratowski.BGStageGlue
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
variable {G : Graph V E} {H : Graph U L}

theorem old_is_branch_of_unit [Fintype V] (D : Subdivision H G)
    (hUnit : ∀ j, (D.wire j).length=1) {v : V} (hv : v∈oldVertices D) :
    ∃ a : U, D.branch a=v := by
  rcases (mem_oldVertices D v).mp hv with h | ⟨j,i,h₀,h₁,_⟩
  · exact h
  · have hh := i.isLt
    have hu := hUnit j
    exfalso
    by_cases h : i.val=0
    · exact h₀ (Fin.ext h)
    · apply h₁
      apply Fin.ext
      change i.val=(D.wire j).length
      omega

def tripodAttachOfArms [Fintype L] (D : Subdivision H G) (nb : Fin 3 ↪ U)
    (center : V) (hcenter : ¬subdividedUses D center)
    (arm : ∀ i, G.Path center (D.branch (nb i)))
    (hscene : ∀ i v, Use G (arm i) v → ¬subdividedUses D v ∨ v=D.branch (nb i))
    (hmeet : ∀ i j, i≠j → ∀ v, Use G (arm i) v → Use G (arm j) v → v=center) :
    TripodAttach D nb where
  center := center
  center_fresh := hcenter
  arm := arm
  interiors_fresh := by
    intro i v hv
    obtain ⟨j,_,hj,hv⟩ := hv
    rcases hscene i v ⟨j,hv⟩ with hn | he
    · exact hn
    · exact False.elim (hj ((arm i).vertex.injective (hv.trans (he.trans (arm i).last.symm))))
  interiors_disjoint := by
    intro i j hij v hi hj
    obtain ⟨a,ha,_,he⟩ := hi
    obtain ⟨b,_,_,hf⟩ := hj
    have h := hmeet i j hij v ⟨a,he⟩ ⟨b,hf⟩
    exact ha ((arm i).vertex.injective (he.trans (h.trans (arm i).first.symm)))
  edges_disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a,ha⟩ := ((arm i).mem_edges e).mp he
    have hadj := (arm i).adjacent a
    rw [ha] at hadj
    obtain ⟨x,hx⟩ := (arm j).incident_vertex hf hadj.incident_left
    obtain ⟨y,hy⟩ := (arm j).incident_vertex hf hadj.incident_right
    have hleft := hmeet i j hij _ ⟨a.castSucc,rfl⟩ ⟨x,hx⟩
    have hright := hmeet i j hij _ ⟨a.succ,rfl⟩ ⟨y,hy⟩
    have hh := (arm i).vertex.injective (hleft.trans hright.symm)
    have hh' := congrArg (fun z : Fin ((arm i).length+1) => z.val) hh
    change a.val=a.val+1 at hh'
    omega
  outside_edges := by
    intro i j
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨k,hk⟩ := ((arm i).mem_edges e).mp he
    have hadj := (arm i).adjacent k
    rw [hk] at hadj
    have hOld := incident_to_support_is_used D ((Subdivision.mem_edges D e).mpr ⟨j,hf⟩)
      hadj.incident_left
    rcases hscene i _ ⟨k.castSucc,rfl⟩ with hn | he
    · exact hn hOld
    · have h := (arm i).vertex.injective (he.trans (arm i).last.symm)
      have hh := congrArg (fun z : Fin ((arm i).length+1) => z.val) h
      have hk' := k.isLt
      change k.val=(arm i).length at hh
      omega

def reverseNative {a b : V} (P : G.Path a b) : G.Path b a where
  length := P.length
  positive := P.positive
  vertex := (Fin.revPerm (n:=P.length+1)).toEmbedding.trans P.vertex
  edge := (Fin.revPerm (n:=P.length)).toEmbedding.trans P.edge
  first := by
    change P.vertex (Fin.rev 0) = b
    simpa using P.last
  last := by
    change P.vertex (Fin.last P.length).rev = a
    simpa using P.first
  adjacent := fun i => by
    change G.Joins (P.edge i.rev) (P.vertex i.castSucc.rev) (P.vertex i.succ.rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (P.adjacent i.rev).symm

theorem use_reverse_iff {a b : V} (p : G.Path a b) (v : V) :
    Use G (reverseNative p) v ↔ Use G p v := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i.rev,?_⟩
    change p.vertex i.rev.rev=v
    simpa using hi

def threeNodes (a b c : U) (hab : a≠b) (hac : a≠c) (hbc : b≠c) : Fin 3 ↪ U where
  toFun := Fin.cases a (Fin.cases b (fun _ => c))
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | exact (hab h).elim
      | exact (hac h).elim
      | exact (hbc h).elim
      | exact (hab h.symm).elim
      | exact (hac h.symm).elim
      | exact (hbc h.symm).elim

def actualTripodArms (D : Subdivision H G) (nb : Fin 3 ↪ U) {K : Finset V}
    (T : AttachedTripod G K (D.branch (nb 0)) (D.branch (nb 1)) (D.branch (nb 2))) :
    ∀ i, G.Path T.center (D.branch (nb i)) :=
  Fin.cases (reverseNative T.left) (Fin.cases T.right (Fin.cases (reverseNative T.third) (fun i => i.elim0)))

theorem actualTripodArms_scene (D : Subdivision H G) (nb : Fin 3 ↪ U) {K : Finset V}
    (T : AttachedTripod G K (D.branch (nb 0)) (D.branch (nb 1)) (D.branch (nb 2))) :
    ∀ i v, Use G (actualTripodArms D nb T i) v → v∈K ∨ v=D.branch (nb i) := by
  intro i v hv
  fin_cases i
  · exact T.left_inside v ((use_reverse_iff _ _).mp hv)
  · exact T.right_inside v hv
  · exact T.third_inside v ((use_reverse_iff _ _).mp hv)

theorem actualTripodArms_meet (D : Subdivision H G) (nb : Fin 3 ↪ U) {K : Finset V}
    (T : AttachedTripod G K (D.branch (nb 0)) (D.branch (nb 1)) (D.branch (nb 2))) :
    ∀ i j, i≠j → ∀ v, Use G (actualTripodArms D nb T i) v →
      Use G (actualTripodArms D nb T j) v → v=T.center := by
  intro i j hn v hi hj
  fin_cases i <;> fin_cases j
  · exact False.elim (hn rfl)
  · exact T.left_right v ((use_reverse_iff _ _).mp hi) hj
  · exact T.left_third v ((use_reverse_iff _ _).mp hi) ((use_reverse_iff _ _).mp hj)
  · exact T.left_right v ((use_reverse_iff _ _).mp hj) hi
  · exact False.elim (hn rfl)
  · exact T.right_third v hi ((use_reverse_iff _ _).mp hj)
  · exact T.left_third v ((use_reverse_iff _ _).mp hj) ((use_reverse_iff _ _).mp hi)
  · exact T.right_third v hj ((use_reverse_iff _ _).mp hi)
  · exact False.elim (hn rfl)

noncomputable def attach_actual_tripod [Fintype L] (D : Subdivision H G) (nb : Fin 3 ↪ U)
    {K : Finset V} (T : AttachedTripod G K (D.branch (nb 0)) (D.branch (nb 1)) (D.branch (nb 2)))
    (hK : ∀ v∈K, ¬subdividedUses D v) : TripodAttach D nb :=
  tripodAttachOfArms D nb T.center (hK _ T.center_mem) (actualTripodArms D nb T)
    (fun i v hv => (actualTripodArms_scene D nb T i v hv).imp_left (hK v))
    (actualTripodArms_meet D nb T)

section
variable [Fintype V] [Fintype L] [DecidableEq V]

omit [DecidableEq V] in
theorem actual_tripod_extension (D : Subdivision H G) (hUnit : ∀ j, (D.wire j).length=1)
    {x a b c : V} (ha : a∈oldVertices D) (hb : b∈oldVertices D) (hc : c∈oldVertices D)
    (T : AttachedTripod G (Component G (oldVertices D) x) a b c) :
    ∃ (nb : Fin 3 ↪ U) (A : TripodAttach D nb), D.edges ⊂ (tripodSubdivision D nb A).edges ∧
      D.branch (nb 0)=a ∧ D.branch (nb 1)=b ∧ D.branch (nb 2)=c := by
  obtain ⟨aa,rfl⟩ := old_is_branch_of_unit D hUnit ha
  obtain ⟨bb,rfl⟩ := old_is_branch_of_unit D hUnit hb
  obtain ⟨cc,rfl⟩ := old_is_branch_of_unit D hUnit hc
  have hK (v) (hv : v∈Component G (oldVertices D) x) : ¬subdividedUses D v :=
    fun hu => component_outside G hv ((mem_oldVertices _ _).mpr hu)
  have hab : aa≠bb := by
    intro h
    subst bb
    have he := T.left_right _ ⟨0,T.left.first⟩ ⟨Fin.last _,T.right.last⟩
    exact hK _ T.center_mem (Or.inl ⟨aa,he⟩)
  have hac : aa≠cc := by
    intro h
    subst cc
    have he := T.left_third _ ⟨0,T.left.first⟩ ⟨0,T.third.first⟩
    exact hK _ T.center_mem (Or.inl ⟨aa,he⟩)
  have hbc : bb≠cc := by
    intro h
    subst cc
    have he := T.right_third _ ⟨Fin.last _,T.right.last⟩ ⟨0,T.third.first⟩
    exact hK _ T.center_mem (Or.inl ⟨bb,he⟩)
  let nb := threeNodes aa bb cc hab hac hbc
  let A := attach_actual_tripod D nb T hK
  exact ⟨nb,A,tripod_strict D nb A,rfl,rfl,rfl⟩

#print axioms tripodAttachOfArms
#print axioms attach_actual_tripod
#print axioms actual_tripod_extension

end
end Kuratowski.UnitRouting.Stage
