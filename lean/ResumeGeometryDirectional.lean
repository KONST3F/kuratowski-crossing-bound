import ResumeGeometryBoundary

/-! Address order for equal-carrier marks.  The marked orientation of
the hexagon reverses precisely one physical wire. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

theorem addr_of_pair {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hn : l.Nodup) (h : [x,y].Sublist l) : l.idxOf x < l.idxOf y := by
  have H : l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj h
    simpa only [hn.idxOf_getElem] using h
  exact List.pairwise_iff_forall_sublist.mp H h

theorem pair_of_addr {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hy : y ∈ l) (h : l.idxOf x < l.idxOf y) : [x,y].Sublist l := by
  have H : l.Pairwise (fun a b => [a,b].Sublist l) :=
    List.pairwise_iff_forall_sublist.mpr (fun he => he)
  have hj := List.idxOf_lt_length_iff.mpr hy
  have K := List.pairwise_iff_getElem.mp H _ _ (h.trans hj) hj h
  rwa [List.getElem_idxOf,List.getElem_idxOf] at K

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem wire_lt (i : k.Edge) {a b : Fin ((P.D.wire i).length+1)}
    (ha : a ≠ 0) (hb : b ≠ Fin.last (P.D.wire i).length) (h : a < b) :
    (P.D.wire i).vertex a < (P.D.wire i).vertex b := by
  have ha' : a ≠ Fin.last (P.D.wire i).length := fun he =>
    (not_lt_of_ge (Fin.le_last b)) (he ▸ h)
  have hb' : b ≠ 0 := fun he => (not_lt_of_ge (Fin.zero_le a)) (he ▸ h)
  exact (P.ord.comparable a b ha ha' hb' hb rfl rfl).mpr (.inr ⟨rfl,h⟩)

theorem rail_lt (i : k.Edge) (a b : Fin ((P.rail i).length+1))
    (ha : a ≠ 0) (hb : b ≠ Fin.last (P.rail i).length) (h : a < b) :
    if P.M.reversed i then (P.rail i).vertex b < (P.rail i).vertex a
    else (P.rail i).vertex a < (P.rail i).vertex b := by
  revert a b
  by_cases hr : P.M.reversed i
  · have hp : P.rail i = (P.D.wire i).reverse.relabelEnds
        (by simp [Mode.startNode,hr]) (by simp [Mode.endNode,hr]) := by
      unfold rail Mode.strand
      rw [dite_eq_left hr]
    rw [hp]
    simp only [ite_eq_left hr]
    intro a b ha hb h
    exact P.wire_lt i (a:=b.rev) (b:=a.rev)
      (fun he => hb (Fin.rev_involutive.injective (he.trans (Fin.rev_last _).symm)))
      (fun he => ha (Fin.rev_involutive.injective (he.trans (Fin.rev_zero _).symm)))
      (Fin.rev_lt_rev.mpr h)
  · have hp : P.rail i = (P.D.wire i).relabelEnds
        (by simp [Mode.startNode,hr]) (by simp [Mode.endNode,hr]) := by
      unfold rail Mode.strand
      rw [dite_eq_right hr]
    rw [hp]
    simp only [ite_eq_right hr]
    intro a b ha hb h
    exact P.wire_lt i ha hb h

theorem marks_lt (i : k.Edge) (a b : Fin (P.M.count P.D i)) (h : a < b) :
    if P.M.reversed i then P.M.mark P.D i b < P.M.mark P.D i a
    else P.M.mark P.D i a < P.M.mark P.D i b := by
  refine P.rail_lt i _ _ (Fin.succ_ne_zero _) ?_ ?_
  · intro he
    have H := congrArg Fin.val he
    rw [Fin.val_succ,Fin.val_last,P.M.index_in P.D i b.isLt.le] at H
    have hh : P.M.count P.D i < (P.rail i).length := P.M.count_lt P.D i
    omega
  · rw [Fin.lt_def,Fin.val_succ,Fin.val_succ,P.M.index_in P.D i a.isLt.le,
      P.M.index_in P.D i b.isLt.le]
    exact Nat.succ_lt_succ h

theorem directed_marks (i : k.Edge) (a b : Fin (P.M.count P.D i))
    (h : if P.M.markSide i = P.M.reversed i then P.M.mark P.D i a < P.M.mark P.D i b
        else P.M.mark P.D i b < P.M.mark P.D i a) :
    if P.M.markSide i then b < a else a < b := by
  rcases lt_trichotomy a b with hab|rfl|hab
  · have H := P.marks_lt i _ _ hab
    cases ea : P.M.markSide i <;> cases eb : P.M.reversed i <;>
      simp only [ea,eb,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at H h ⊢
    all_goals first | exact hab | exact (lt_asymm H h).elim
  · split at h <;> exact (lt_irrefl _ h).elim
  · have H := P.marks_lt i _ _ hab
    cases ea : P.M.markSide i <;> cases eb : P.M.reversed i <;>
      simp only [ea,eb,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at H h ⊢
    all_goals first | exact hab | exact (lt_asymm H h).elim

end Plan
end
end Kuratowski.OnePart
#print axioms Kuratowski.OnePart.Plan.directed_marks
