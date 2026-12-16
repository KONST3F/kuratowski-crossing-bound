import GraftJobValues

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {α : Type} [DecidableEq α]

def terminalVertex (t : P.Thread) (b : Bool) : V :=
  if b then (P.target t).val else
    match t with
    | .inl ⟨_,l⟩ => l.val.val.inner.val
    | .inr e => (P.lo e).val

theorem terminalVertex_ne (t : P.Thread) : P.terminalVertex t false ≠ P.terminalVertex t true := by
  rcases t with ⟨C,l⟩|e
  · intro h
    change l.val.val.inner.val = l.val.val.label.val at h
    exact l.val.val.inner.property (h.symm ▸ l.val.val.label.property)
  · exact fun h => P.extra_ne e (Subtype.ext h)

def threadSeat (st : P.Lanes) (r : ℕ) (t : P.Thread) (b : Bool) : V ⊕ P.Joint P.Widths :=
  match neighbour (P.route t) r b with
  | none => .inl (P.terminalVertex t b)
  | some s => .inr (.inr ⟨(P.M.gate r s).1,P.line st (P.M.gate r s).1 t⟩)

theorem threadSeat_ne (st : P.Lanes) (r : ℕ) (t : P.Thread) (hr : r∈P.route t) :
    P.threadSeat st r t false ≠ P.threadSeat st r t true := by
  unfold threadSeat
  cases h₀ : neighbour (P.route t) r false <;>
    cases h₁ : neighbour (P.route t) r true
  · exact fun h => P.terminalVertex_ne t (Sum.inl.inj h)
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · rename_i s u
    intro e
    have H := congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj e))
    change (P.M.gate r s).1 = (P.M.gate r u).1 at H
    have ht := P.itinerary t hr h₀
    have hu := P.itinerary t hr h₁
    obtain ⟨ha,hb⟩ := P.M.gate_ok ht.1
    obtain ⟨hc,hd⟩ := P.M.gate_ok hu.1
    rw [← H] at hc hd
    by_cases hside : (P.M.gate r s).2 = (P.M.gate r u).2
    · rw [← hside] at hd
      have hn : neighbour (P.route t) r true ≠ some s := ht.2
      exact hn (h₁.trans (congrArg some (hd.symm.trans hb)))
    · have hnot : (!(P.M.gate r s).2) = (P.M.gate r u).2 := by grind
      rw [← hnot] at hc
      exact P.M.side_separate _ _ (ha.trans hc.symm)

theorem Ground.owner_thread (Q : Ground P (P.Joint P.Widths) α (P.Sockets P.Widths))
    (seat : ∀ s, Q.owner (Q.slot s) = P.socketSeat s)
    (st : P.Lanes) (r : ℕ) (t : {t : P.Thread // r∈P.route t}) (b : Bool) :
    Q.allOwner P (Q.roomEnd P st r (.inl t,b)) = P.threadSeat st r t.val b := by
  change Q.allOwner P (Q.allSlots P (P.tipSocket (.inl (P.key st r t.val b)))) = _
  unfold threadSeat key
  cases h : neighbour (P.route t.val) r b with
  | none =>
    rcases t with ⟨⟨C,l⟩|e,ht⟩ <;> cases b
    · change Sum.inl (P.tokenVertex C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inr l.val))))) = _
      rw [slotStub_physicalSlot]
      rfl
    · exact seat _
    · exact seat _
    · exact seat _
  | some z => exact seat _

theorem Ground.owner_private_ne (Q : Ground P (P.Joint P.Widths) α (P.Sockets P.Widths))
    (seat : ∀ s, Q.owner (Q.slot s) = P.socketSeat s)
    (st : P.Lanes) (r : ℕ) (z : {j : P.PrivateJob // r=P.privateRoom j}) :
    Q.allOwner P (Q.roomEnd P st r (.inr z,false)) ≠
      Q.allOwner P (Q.roomEnd P st r (.inr z,true)) := by
  rcases z with ⟨⟨C,e⟩|⟨C,l⟩,h⟩
  · intro hn
    change Sum.inl (P.tokenVertex C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inl (e,false)))))) =
      Sum.inl (P.tokenVertex C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inl (e,true)))))) at hn
    rw [slotStub_physicalSlot,slotStub_physicalSlot] at hn
    exact P.simple.1 e.val.val.val (Sum.inl.inj hn)
  · intro hn
    change Sum.inl (P.tokenVertex C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inr l.val))))) =
      Q.owner (Q.slot (.inl (.inr (.inr ⟨C,l⟩)))) at hn
    rw [slotStub_physicalSlot,seat] at hn
    have h' : l.val.val.inner.val = (P.a C).label.val := Sum.inl.inj hn
    exact l.val.val.inner.property (h'.symm ▸ (P.a C).label.property)

theorem Ground.job_apart (Q : Ground P (P.Joint P.Widths) α (P.Sockets P.Widths))
    (seat : ∀ s, Q.owner (Q.slot s) = P.socketSeat s)
    (st : P.Lanes) (r : ℕ) (j : P.RoomJob r) :
    Q.allOwner P (Q.roomEnd P st r (j,false)) ≠ Q.allOwner P (Q.roomEnd P st r (j,true)) := by
  rcases j with t|x
  · rw [Q.owner_thread P seat,Q.owner_thread P seat]
    exact P.threadSeat_ne st r t.val t.property
  · exact Q.owner_private_ne P seat st r x

end
end Kuratowski.OnePart.Plan
