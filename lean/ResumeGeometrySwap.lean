import ResumeGeometryRewrite

namespace Kuratowski.Rotation.Sweep.Board
open RouteCatalogue Classical
noncomputable section

variable {α I : Type} [DecidableEq α] {T : Board α I} {P : T.Pivot}

structure Turn (A : Frame P) where
  j : I
  next : P.next = (j,false)
  a : α
  u : α
  v : α
  d : α
  clean : (A.C.word ++ [a,u,v,d]).Nodup

namespace Turn
variable {A : Frame P} (t : Turn A)

abbrev update : Rewrite P := A.swap t.j t.next t.a t.u t.v t.d t.clean
abbrev board : Board α I := t.update.board

theorem member : t.j ∈ T.active := by
  have H := P.next_mem
  rw [t.next] at H
  exact H

theorem inequalities :
    T.lo P.lead < T.lo t.j ∧ T.lo t.j < T.hi P.lead ∧ T.hi P.lead < T.hi t.j := by
  rcases P.options with h|⟨j,hj,h⟩
  · rw [t.next] at h
    exact False.elim (Bool.false_ne_true (Prod.mk.inj h).2)
  · rw [t.next] at hj
    exact (Prod.mk.inj hj).1.symm ▸ h

theorem clash : T.clashes P.lead t.j := by
  obtain ⟨a,b,c⟩ := t.inequalities
  refine ⟨P.member,t.member,?_⟩
  unfold alternate inside
  omega

theorem different : P.lead ≠ t.j := T.clashes_distinct t.clash

theorem fresh_lead : t.board.spot (P.lead,false) = t.v := by
  change Frame.freshSpot P t.u t.v _ = _
  rw [Frame.freshSpot,ite_eq_left rfl]

theorem fresh_next : t.board.spot P.next = t.u := by
  change Frame.freshSpot P t.u t.v _ = _
  have hn : P.next ≠ (P.lead,false) := fun h =>
    t.different (congrArg Prod.fst (h.symm.trans t.next))
  rw [Frame.freshSpot,ite_eq_right hn,ite_eq_left rfl]

theorem untouched (p : I × Bool) (hx : p ≠ (P.lead,false)) (hy : p ≠ P.next) :
    t.board.spot p = T.spot p := by
  change Frame.freshSpot P t.u t.v _ = _
  rw [Frame.freshSpot,ite_eq_right hx,ite_eq_right hy]

theorem uncrossed : ¬ t.board.clashes P.lead t.j := by
  have H : t.board.lo t.j < t.board.lo P.lead := by
    unfold lo rank
    rw [← t.next,t.fresh_next,t.fresh_lead]
    have hn : (A.C.step [t.u,t.v,t.d]).Nodup := t.board.clean
    have hh := A.C.swap_positions hn
    change (A.C.step [t.u,t.v,t.d]).idxOf t.u < (A.C.step [t.u,t.v,t.d]).idxOf t.v
    rw [hh.1,hh.2]
    omega
  have H1 : t.board.lo P.lead < t.board.hi P.lead := t.board.forward _ P.member
  have H2 : t.board.hi P.lead < t.board.hi t.j :=
    (t.update.order (P.lead,true) (t.j,true) P.member t.member (by simp) (by simp)).mpr
      t.inequalities.2.2
  intro h
  have h := h.2.2
  unfold alternate inside at h
  omega

theorem inherited (i j : I) (h : t.board.clashes i j) :
    T.clashes i j := by
  apply t.update.clashes_old i j _ _ h
  · intro hi hj
    have he := (Prod.mk.inj (hj.trans t.next)).1
    exact t.uncrossed (hi ▸ he ▸ h)
  · intro hj hi
    have he := (Prod.mk.inj (hi.trans t.next)).1
    exact t.uncrossed (t.board.clashes_symm (hj ▸ he ▸ h))

theorem smaller : t.board.fuel < T.fuel := by
  have h : t.board.pairs ⊂ T.pairs :=
    ⟨t.update.pairs_subset t.inherited,fun back =>
      t.uncrossed ((t.board.pair_mem _ _).mp (back ((T.pair_mem _ _).mpr t.clash)))⟩
  exact Nat.add_lt_add_right (Finset.card_lt_card h) _

end Turn
end
end Kuratowski.Rotation.Sweep.Board
#print axioms Kuratowski.Rotation.Sweep.Board.Turn.smaller
