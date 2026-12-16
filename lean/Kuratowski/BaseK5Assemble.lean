import Kuratowski.BaseK5Ports
import Kuratowski.NativeChamberConnected
import Kuratowski.LaneConnected

namespace Kuratowski.PL.BaseK5
open Kuratowski.Rotation NativeLanes NativeChambers SpanningExtraction RoomSeams Relation
noncomputable section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem downward_neighbor :
    ∀ v : Fin 10,0<v.val → ∃ w : Fin 10,w.val<v.val ∧ ∃ e∈es,physical.Joins e.val w v := by
  unfold Graph.Joins
  decide +kernel

theorem reach_zero (v : Fin 10) : VertexReach physical es 0 v := by
  have H (n : ℕ) : ∀ v : Fin 10,v.val=n → VertexReach physical es 0 v := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases h : 0 < v.val
      · obtain ⟨b,hb,e,he,hJ⟩ := downward_neighbor v h
        exact .trans _ _ _ (ih b.val (hv ▸ hb) b rfl) (.rel _ _ ⟨e,he,hJ⟩)
      · have he : v=0 := Fin.ext (by omega)
        rw [he]
        exact .refl _
  exact H v.val v rfl

theorem physical_reach (u v : Fin 10) : VertexReach physical es u v :=
  .trans _ _ _ (.symm _ _ (reach_zero u)) (reach_zero v)

variable (lanes : Fin 16→ℕ)
abbrev LaneVertex := NativeLanes.Vertices (V:=Fin 10) lanes
abbrev LaneEdge := LaneSubdivision.Piece lanes

def laneGraph := NativeLanes.graph lanes physical
def laneRotation := NativeLanes.DartRotation.subdivide lanes rotation
def laneFaces := refinedFaces lanes faceWords
def laneEdges := newEdgeList lanes esNative

theorem arbitrary_lane_book :
    let D' := laneRotation lanes
    let F' := laneFaces lanes
    let E' := ribbons (laneEdges lanes)
    (weave E' (faceArcs D'.initial)).Perm (faceArcs F') ∧
      F'.length + D'.initial.length=E'.length+2 ∧ F'.length=faceWords.length :=
  native_splice_certificate lanes rotation esNative faceWords esNative_nodup esNative_complete face_eq euler

theorem arbitrary_lane_connectivity (u v : LaneVertex lanes) :
    VertexReach (laneGraph lanes) (laneEdges lanes) u v :=
  connected_subdivision physical lanes esNative esNative_complete physical_reach u v

/-- A real crossing-free drawing of the split-at-origin base graph
after arbitrary native lane insertion. It is not a drawing of
the original K5 without a crossing. -/
theorem arbitrary_lane_PL : ∃ W : Drawing (laneGraph lanes) Finset.univ, W.crossings=0 := by
  let : Nonempty (LaneVertex lanes) := ⟨Sum.inl 0⟩
  have H := arbitrary_lane_book lanes
  exact Native.native_drawing_of_euler₂ (laneRotation lanes) (laneEdges lanes)
    (newEdge_nodup lanes _ esNative_nodup) (newEdge_complete lanes _ esNative_complete)
    (arbitrary_lane_connectivity lanes) (graph_loopless physical lanes physical_loopless)
    (laneFaces lanes) (refinedFaces_nonempty lanes _ faceWords_nonempty) H.1 H.2.1

variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
variable (C : Graph (LaneVertex lanes ⊕ B) J)
variable (S : NativeChambers.Sections (laneRotation lanes) C)
variable (hs : List (FullEdges J))

/-- The actual cube base, with arbitrary lane subdivisions and certified
room-local edits, produces the full native EulerBook and its spanning
ribbon partition. The supplies are local room shapes/labels only. -/
theorem lanes_and_chambers_euler
    (hHN : hs.Nodup) (hH : ∀ h : FullEdges J,h∈hs)
    (hAnchors : ∀ b : B,∃ v : LaneVertex lanes,VertexReach C hs (Sum.inl v) (Sum.inr b))
    (rooms : List (Chamber (α:=FullDart (LaneEdge lanes ⊕ J))))
    (hBound : rooms.map Chamber.boundary =
      RoomSplice.expandBook S.add (NativeChambers.Sections.oldLift (laneFaces lanes)))
    (hInside : (allInterior rooms).Perm S.innerBook)
    (hEdges : (allEdges rooms).Perm (NativeChambers.Sections.roomRibbons hs))
    (hRealFaces : ∀ f∈allFaces rooms, f≠[]) :
    ∃ ts cs,(ts++cs).Perm (combined (laneEdges lanes) hs) ∧
      (∀ e : FullEdges (LaneEdge lanes ⊕ J),e∈ts++cs) ∧
      ∃ Q : EulerBook S.rotation.initial (ribbons ts) (ribbons cs),Q.faces=allFaces rooms := by
  let : Nonempty (LaneVertex lanes) := ⟨Sum.inl 0⟩
  have H := arbitrary_lane_book lanes
  exact native_assembled_euler (laneGraph lanes) C (laneEdges lanes) hs (laneRotation lanes) S
    (newEdge_nodup lanes _ esNative_nodup) hHN
    (newEdge_complete lanes _ esNative_complete) hH
    (arbitrary_lane_connectivity lanes) hAnchors (laneFaces lanes) H.1 H.2.1
    rooms hBound hInside hEdges hRealFaces

end
end Kuratowski.PL.BaseK5

#print axioms Kuratowski.PL.BaseK5.arbitrary_lane_book
#print axioms Kuratowski.PL.BaseK5.arbitrary_lane_PL
#print axioms Kuratowski.PL.BaseK5.lanes_and_chambers_euler
