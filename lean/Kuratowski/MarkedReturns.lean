import Kuratowski.MarkedSeats
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)

omit [Fintype E] in
theorem legIndex_inj (C : P.Com) : Function.Injective (P.legIndex C) := by
  intro l m h
  have hm : (l.val.edge.val,footSide P.D F C l.val) ∈ P.ports C :=
    (physicalPorts_exact P.D F C (P.tree C) (P.a C) P.simple.1 _ _).mpr
      (.inr ⟨l.val,rfl,l.property,rfl⟩)
  have he := (List.idxOf_inj (y:=(m.val.edge.val,footSide P.D F C m.val)) hm).mp h
  have H := half_injective P.D F C (P.tree C) (P.a C)
    (a₁:=.inr l) (a₂:=.inr m) he
  exact Sum.inr.inj H

omit [Fintype E] in
theorem return_lt {C : P.Com} {l t : P.Return C} (h : P.returnRank C t ≤ P.returnRank C l)
    (hne : t ≠ l) : P.legIndex C l.val < P.legIndex C t.val := by
  apply lt_of_le_of_ne
  · have hh := Nat.le_of_succ_le_succ h
    exact not_lt.mp (fun h' => not_lt_of_ge hh
      (run_lt (f:=fun a : P.Return C => P.legIndex C a.val) (up:=false) (x:=l) (y:=t) h'))
  · exact fun h' => hne (Subtype.ext (P.legIndex_inj C h'.symm))

theorem returns : P.sorted.Returns := by
  intro C l
  let i := P.groupRank (.inl C)
  let a := (Sum.inl C : P.MouthSlot)
  let z := (Sum.inr (.inr (.inr ⟨C,l⟩)) : P.MouthSlot)
  constructor
  · apply lined_pair (f:=P.badge)
    exact before.mpr (.inr ⟨rfl,Nat.succ_pos _⟩)
  intro s h
  have ha : [a,s].Sublist P.sorted.order :=
    (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (.head _))).trans h
  have hz : [s,z].Sublist P.sorted.order := (List.Sublist.refl _ |>.cons a).trans h
  have nda : a ≠ s := by simpa using P.sorted.clean.sublist ha
  have ndz : s ≠ z := by simpa using P.sorted.clean.sublist hz
  have e : (ofLex (P.badge s)).1 = i := by
    have H := Prod.Lex.le_iff.mp (P.badge_le hz)
    have J := Prod.Lex.le_iff.mp (P.badge_le ha)
    exact le_antisymm (H.elim le_of_lt (fun d => le_of_eq d.1))
      (J.elim le_of_lt (fun d => le_of_eq d.1))
  rcases s with D|b|r|⟨D,t⟩
  · exact (nda (congrArg Sum.inl (Sum.inl.inj (P.groupRank_inj (a₁:=.inl D) (a₂:=.inl C) e).symm))).elim
  · have eq := P.groupRank_inj (a₁:=.inr b) (a₂:=.inl C) e
    contradiction
  · have eq : P.approach r = P.groupRank (.inl C) := e
    have he : (1:ℕ)=0 := (Seats.eq.mp (Seats.eq.mp eq).2).1
    contradiction
  · have eq : D=C := Sum.inl.inj (P.groupRank_inj (a₁:=.inl D) (a₂:=.inl C) e)
    subst D
    refine ⟨t,rfl,P.return_lt ?_ (fun he => ndz (by rw [he]))⟩
    exact ((noLater.mp (P.badge_le hz)).resolve_left (lt_irrefl _)).2

#print axioms returns
end
end Kuratowski.OnePart.Plan
