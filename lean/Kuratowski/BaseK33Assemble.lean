import Kuratowski.BaseK33Connected
import Kuratowski.NativeChamberConnected

namespace Kuratowski.PL.BaseK33
open Kuratowski.Rotation NativeLanes NativeChambers SpanningExtraction RoomSeams
noncomputable section

variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
variable (mode : Mode) (lanes : Fin (pk mode)→ℕ)

abbrev LaneVertex := NativeLanes.Vertices (V:=Fin (pn mode)) lanes
abbrev LaneEdge := LaneSubdivision.Piece lanes

def laneGraph := NativeLanes.graph lanes (physical mode)
def laneRotation := NativeLanes.DartRotation.subdivide lanes (rotation mode)
def laneFaces := refinedFaces lanes (faceWords mode)
def laneEdges := newEdgeList lanes (baseNativeEdges mode)

variable (C : Graph (LaneVertex mode lanes ⊕ B) J)
variable (S : NativeChambers.Sections (laneRotation mode lanes) C)
variable (hs : List (FullEdges J))

/-- Once a room at each actual base face has produced its owned cut
certificate, this forms one native connected EulerBook. No base rotation,
global cyclic incidence, or choice of spanning tree is an input. -/
theorem lanes_and_chambers_euler
    (hHN : hs.Nodup) (hH : ∀ h : FullEdges J,h∈hs)
    (hAnchors : ∀ b : B,∃ v : LaneVertex mode lanes,VertexReach C hs (Sum.inl v) (Sum.inr b))
    (rooms : List (Chamber (α:=FullDart (LaneEdge mode lanes ⊕ J))))
    (hBound : rooms.map Chamber.boundary =
      RoomSplice.expandBook S.add (NativeChambers.Sections.oldLift (laneFaces mode lanes)))
    (hInside : (allInterior rooms).Perm S.innerBook)
    (hEdges : (allEdges rooms).Perm (NativeChambers.Sections.roomRibbons hs))
    (hRealFaces : ∀ f∈allFaces rooms, f≠[]) :
    ∃ ts cs,(ts++cs).Perm (combined (laneEdges mode lanes) hs) ∧
      (∀ e : FullEdges (LaneEdge mode lanes ⊕ J),e∈ts++cs) ∧
      ∃ Q : EulerBook S.rotation.initial (ribbons ts) (ribbons cs),Q.faces=allFaces rooms := by
  let : Nonempty (LaneVertex mode lanes) := ⟨Sum.inl (index 0 (pn_pos mode))⟩
  have H := arbitrary_lane_book mode lanes
  exact native_assembled_euler (laneGraph mode lanes) C (laneEdges mode lanes) hs (laneRotation mode lanes) S
    (newEdge_nodup lanes _ (baseNativeEdges_nodup mode)) hHN
    (newEdge_complete lanes _ (baseNativeEdges_complete mode)) hH
    (arbitrary_lane_connectivity mode lanes) hAnchors (laneFaces mode lanes) H.1 H.2.1
    rooms hBound hInside hEdges hRealFaces

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.lanes_and_chambers_euler
