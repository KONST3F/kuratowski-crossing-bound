import Kuratowski.BaseK33Lanes
import Kuratowski.LaneConnected

namespace Kuratowski.PL.BaseK33
open Kuratowski.Rotation NativeLanes SpanningExtraction
open Relation
noncomputable section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem downward_neighbor (mode : Mode) :
    ∀ v : Fin (pn mode), 0<v.val → ∃ w : Fin (pn mode),w.val<v.val ∧
      ∃ e∈oldEdgeList (baseNativeEdges mode),(physical mode).Joins e.val w v := by
  unfold Graph.Joins
  cases mode <;> decide +kernel

theorem physical_reach_from_zero (mode : Mode) (v : Fin (pn mode)) :
    VertexReach (physical mode) (oldEdgeList (baseNativeEdges mode)) (index 0 (pn_pos mode)) v := by
  have H (n : ℕ) : ∀ v : Fin (pn mode),v.val=n →
      VertexReach (physical mode) (oldEdgeList (baseNativeEdges mode)) (index 0 (pn_pos mode)) v := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases h : 0 < v.val
      · obtain ⟨b,hb,e,he,hJ⟩ := downward_neighbor mode v h
        exact .trans _ _ _ (ih b.val (hv ▸ hb) b rfl) (.rel _ _ ⟨e,he,hJ⟩)
      · have he : v=index 0 (pn_pos mode) := Fin.ext (by simp [index]; omega)
        rw [he]
        exact .refl _
  exact H v.val v rfl

theorem physical_reach (mode : Mode) (u v : Fin (pn mode)) :
    VertexReach (physical mode) (oldEdgeList (baseNativeEdges mode)) u v :=
  .trans _ _ _ (.symm _ _ (physical_reach_from_zero mode u)) (physical_reach_from_zero mode v)

theorem physical_loopless (mode : Mode) : (physical mode).Loopless := by
  intro e h
  exact (plane_checked mode).ends_ne e (congrArg (planeRaw mode).coord h)

/-- Every exact physical base layout remains connected under arbitrary
lane subdivision, including already present polyline bends and the
former crossing vertex of the planarization. -/
theorem arbitrary_lane_connectivity (mode : Mode) (lanes : Fin (pk mode)→ℕ)
    (u v : NativeLanes.Vertices (V:=Fin (pn mode)) lanes) :
    VertexReach (NativeLanes.graph lanes (physical mode)) (newEdgeList lanes (baseNativeEdges mode)) u v :=
  connected_subdivision (physical mode) lanes (baseNativeEdges mode)
    (baseNativeEdges_complete mode) (physical_reach mode) u v

/-- An actual crossing-free PL drawing of the lane-subdivided
*planarized* K3,3 base, not a drawing of K3,3 with its crossing removed.
The physical slot counts are arbitrary and have the native labels. -/
theorem arbitrary_lane_PL (mode : Mode) (lanes : Fin (pk mode)→ℕ) :
    ∃ Q : Drawing (NativeLanes.graph lanes (physical mode)) Finset.univ, Q.crossings=0 := by
  let : Nonempty (NativeLanes.Vertices (V:=Fin (pn mode)) lanes) := ⟨Sum.inl (index 0 (pn_pos mode))⟩
  let es := baseNativeEdges mode
  have H := arbitrary_lane_book mode lanes
  exact Native.native_drawing_of_euler₂ (NativeLanes.DartRotation.subdivide lanes (rotation mode))
    (newEdgeList lanes es) (newEdge_nodup lanes es (baseNativeEdges_nodup mode))
    (newEdge_complete lanes es (baseNativeEdges_complete mode)) (arbitrary_lane_connectivity mode lanes)
    (graph_loopless (physical mode) lanes (physical_loopless mode))
    (refinedFaces lanes (faceWords mode)) (refinedFaces_nonempty lanes _ (faceWords_nonempty mode)) H.1 H.2.1

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.downward_neighbor
#print axioms Kuratowski.PL.BaseK33.arbitrary_lane_connectivity
#print axioms Kuratowski.PL.BaseK33.arbitrary_lane_PL
