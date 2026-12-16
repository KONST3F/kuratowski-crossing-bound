import GraftRoomInputs
import Kuratowski.MarkedWindows

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α : Type} [DecidableEq α]

def privateEdge : P.PrivateJob → F
  | .inl ⟨_,e⟩ => e.val.val
  | .inr ⟨_,l⟩ => l.val.val.edge

def jobEdge (r : ℕ) : P.RoomJob r → F
  | .inl t => ⟨P.edge t.val,P.edge_active _⟩
  | .inr p => P.privateEdge p.val

def rimSlot : P.Rim → P.MouthSlot := Sum.inr

def socketIdeals (st : P.Lanes) : P.Sockets P.Widths → Option F
  | .inl s => some (P.slotEdge (P.rimSlot s))
  | .inr (z,_) => P.windowPaint st z

def socketSeat : P.Sockets P.Widths → V ⊕ P.Joint P.Widths
  | .inl s => .inl (P.atSite (P.rimSlot s)).val
  | .inr (z,_) => .inr (.inr z)

theorem slotStub_physicalSlot (C : P.Com) (x : P.Stubs C) :
    P.slotStub C (P.physicalSlot C x) = x :=
  half_injective _ _ _ _ _ (P.slotStub_spec C (P.physicalSlot C x))

theorem tagEdge_key (st : P.Lanes) (r : ℕ) (u : P.RoomJob r) (b : Bool)
    (Q : Ground P J α (P.Sockets P.Widths))
    (ink : ∀ s, Q.colour (Q.slot s) = P.socketIdeals st s) :
    Q.allColour P (Q.roomEnd P st r (u,b)) = some (P.jobEdge r u) := by
  rcases u with ⟨t,ht⟩|⟨p,hp⟩
  · unfold Ground.roomEnd
    change Q.allColour P (Q.allSlots P (P.tipSocket (.inl (P.key st r t b)))) = _
    unfold key
    cases h : neighbour (P.route t) r b with
    | none =>
      rcases t with ⟨C,l⟩|e <;> cases b
      · change P.tokenColour C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inr l.val)))) = _
        rw [slotStub_physicalSlot]
        rfl
      · exact ink _
      · exact ink _
      · exact ink _
    | some s =>
      change Q.colour (Q.slot (.inr (⟨(P.M.gate r s).1,P.line st (P.M.gate r s).1 t⟩,(P.M.gate r s).2))) = _
      rw [ink]
      exact P.window_key st t ht h
  · rcases p with ⟨C,e⟩|⟨C,l⟩ <;> cases b
    · change P.tokenColour C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inl (e,false))))) = _
      rw [slotStub_physicalSlot]
      rfl
    · change P.tokenColour C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inl (e,true))))) = _
      rw [slotStub_physicalSlot]
      rfl
    · change P.tokenColour C (stub (P.tree C) (P.slotStub C (P.physicalSlot C (.inr l.val)))) = _
      rw [slotStub_physicalSlot]
      rfl
    · exact ink _

variable [Fintype E]

theorem Ground.job_by_index (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (u : List (P.GraftDart α)) (hn : u.Nodup) (hl : u≠[])
    (hp : ∀ x : P.RoomJob r, ∀ b, Q.roomEnd P st r (x,b) ∈ u)
    (i : (Q.roomInput P st r u hn hl hp).Key) :
    let j := Q.roomIndex P st r u hn hl hp i
    (Q.roomInput P st r u hn hl hp).job i =
      (Q.roomEnd P st r (j,false), Q.roomEnd P st r (j,true)) := by
  simp [Input.job,Ground.roomInput,Ground.jobs,Ground.roomIndex]

def nativeRank (u : List (P.GraftDart α)) (a : P.GraftDart α) : ℕ :=
  @List.idxOf _ instBEqOfDecidableEq a u

theorem Ground.alt_by_index (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (u : List (P.GraftDart α)) (hn : u.Nodup) (hl : u≠[])
    (hp : ∀ x : P.RoomJob r, ∀ b, Q.roomEnd P st r (x,b) ∈ u)
    (i j : (Q.roomInput P st r u hn hl hp).Key) :
    let a := Q.roomIndex P st r u hn hl hp i
    let b := Q.roomIndex P st r u hn hl hp j
    (Q.roomInput P st r u hn hl hp).alternates i j ↔
      alternate (P.nativeRank u (Q.roomEnd P st r (a,false))) (P.nativeRank u (Q.roomEnd P st r (a,true)))
        (P.nativeRank u (Q.roomEnd P st r (b,false))) (P.nativeRank u (Q.roomEnd P st r (b,true))) := by
  dsimp only
  unfold Input.alternates
  rw [Q.job_by_index P st r u hn hl hp i,Q.job_by_index P st r u hn hl hp j]
  rfl

end
end Kuratowski.OnePart.Plan
