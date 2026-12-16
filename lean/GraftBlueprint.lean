import GraftSlotOrder

namespace Kuratowski.Rotation.Graft
open Classical
noncomputable section
variable {α : Type} [DecidableEq α]

theorem Surface.nonempty (B : Surface α) : B.vs ≠ [] := by
  intro hv
  have hf : B.fs = [] := by
    cases h : B.fs with
    | nil => rfl
    | cons w ws =>
      have hw : w ∈ B.fs := h.symm ▸ List.mem_cons_self
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil w (B.faces _ hw)
      have hh := B.faceInventory.mem_iff.mpr (List.mem_flatten.mpr ⟨_,hw,hx⟩)
      simp [hv] at hh
  have he := B.euler
  rw [hv,hf] at he
  simp at he
end
end Kuratowski.Rotation.Graft

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S R : Type} [DecidableEq α]

def Ground.blueprint (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList))
    (W : Rooms (P.GraftDart α) R (V⊕J) (Option F)) (rows : List R)
    (owner : W.vertex = Q.allOwner P) (ink : W.colour = Q.allColour P)
    (hf : W.boundaries rows = B.fs)
    (fresh : ∀ r ∈ rows, ∀ x ∈ pairedDarts (W.room r).pairs, ∃ s, Q.allSlots P s = x) :
    Blueprint W where
  rows := rows
  vertices := B.vs
  base := B.ps
  nontrivial := B.nonempty
  clean := B.clean
  live := B.live
  connected := B.connected
  distinct := B.distinct
  present := fun _ h => active_mem B.ends h
  attached := by rw [owner,ink]; exact Q.paired_all P cs B he
  seated := by rw [owner]; exact Q.seated_all P cs hc B hv
  fresh r hr x hx := by
    obtain ⟨s,rfl⟩ := fresh r hr x hx
    exact Q.allSlots_free P cs B he s
  trace := by rw [hf]; exact B.trace
  euler := by rw [hf]; exact B.euler

theorem Ground.built_blueprint (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList))
    (W : Rooms (P.GraftDart α) R (V⊕J) (Option F)) (rows : List R)
    (owner : W.vertex = Q.allOwner P) (ink : W.colour = Q.allColour P)
    (hf : W.boundaries rows = B.fs)
    (fresh : ∀ r ∈ rows, ∀ x ∈ pairedDarts (W.room r).pairs, ∃ s, Q.allSlots P s = x)
    (filled : ∀ s, W.colour (Q.allSlots P s) ≠ none →
      ∃ r ∈ rows, Q.allSlots P s ∈ pairedDarts (W.room r).pairs) :
    let A := Q.roster P cs hc B hv
    let P' := Q.blueprint P cs hc B hv he W rows owner ink hf fresh
    Inscription G F W.colour A ∧ P'.Occupied := by
  dsimp only
  constructor
  · rw [ink]
    exact Q.inscription P cs hc B hv
  · intro d hd hD
    have H := Q.unpaired_all P cs hc B hv he hd (ink ▸ hD)
    rcases H with h|⟨s,rfl⟩
    · exact .inl h
    · exact .inr (filled s hD)

end
end Kuratowski.OnePart.Plan
