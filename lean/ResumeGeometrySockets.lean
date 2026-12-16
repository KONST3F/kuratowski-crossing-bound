import ResumeGeometryLevels

/-! Native terminal sockets, including the crossed wires which terminate
on the opposite half-segment. -/

namespace Kuratowski.OnePart.Mode
open Classical CoreBridges Rotation NativeLanes LaneSubdivision
noncomputable section
set_option synthInstance.maxSize 512
attribute [local instance] eqEdge
variable {k : Kind} (M : Mode k)

abbrev Pin := (k.Edge × Bool) ⊕ (M.Rib × Bool)
def pinAt : M.Pin → k.Vertex
  | .inl (i,b) => if b then M.endNode i else M.startNode i
  | .inr (j,b) => if b then (M.ribEnds j).2 else (M.ribEnds j).1

def tailArm (i : k.Edge) : M.Segment :=
  if i = diagonals k false then .inr (.inl false) else
  if i = diagonals k true then .inr (.inl true) else .inl i

def port : M.Pin → M.Half
  | .inl (i,b) => (⟨if b then M.tailArm i else .inl i, Finset.mem_univ _⟩,b)
  | .inr (j,b) => (⟨.inr (.inr j),Finset.mem_univ _⟩,b)

def peakPort (b a : Bool) : M.Half :=
  if a then (⟨.inr (.inl b),Finset.mem_univ _⟩,false)
  else (⟨.inl (diagonals k b),Finset.mem_univ _⟩,true)

theorem port_location : ∀ i : M.Pin, dartVertex M.skeleton (M.port i) = .inl (M.pinAt i) := by
  cases M <;> decide +kernel

theorem on_ring (v : k.Vertex) (i : M.Pin) (h : M.pinAt i = v) :
    M.port i ∈ M.ring (.inl v) :=
  (M.ring_contents _ _).mpr ((M.port_location i).trans (congrArg Sum.inl h))

set_option maxHeartbeats 6000000 in
theorem ring_exhaustive : ∀ v : k.Vertex, ∀ h ∈ M.ring (.inl v),
    ∃ i : M.Pin, M.pinAt i = v ∧ M.port i = h := by
  cases M <;> decide +kernel

def turn : {k : Kind} → Mode k → Bool
  | _, .hex => false
  | _, _ => true

theorem centre_shape :
    M.ring (.inr ()) = [M.peakPort false false,M.peakPort true M.turn,M.peakPort false true,
      M.peakPort true (!M.turn)] := by
  cases M <;> decide +kernel

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.ring_exhaustive
#print axioms Kuratowski.OnePart.Mode.centre_shape
