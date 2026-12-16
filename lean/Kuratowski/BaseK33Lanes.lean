import Kuratowski.BaseK33Ports
import Kuratowski.NativeLaneRotation

/-! Plug the three actual base diagrams into the arbitrary-lane rotation
certificate. Every base turn and count comes from the exact polar-data
certificate of the diagrams, not an asserted geometric axiom. -/
namespace Kuratowski.PL.BaseK33
open Kuratowski.Rotation
open NativeLanes
open Classical
noncomputable section

def baseNativeEdges (mode : Mode) : List (Fin (pk mode)) :=
  (tree mode++nonTree mode).map Subtype.val

theorem baseNativeEdges_nodup (mode : Mode) : (baseNativeEdges mode).Nodup :=
  (distinct_edges mode).map Subtype.val_injective

theorem baseNativeEdges_complete (mode : Mode) (e : Fin (pk mode)) : e∈baseNativeEdges mode :=
  List.mem_map.mpr ⟨⟨e,Finset.mem_univ _⟩,complete_edges mode _,rfl⟩

theorem native_old_ribbons (mode : Mode) :
    ribbons (oldEdgeList (baseNativeEdges mode))=ribbons (tree mode)++ribbons (nonTree mode) := by
  rw [← Rotation.DartRotation.ribbons_append]
  congr 1
  unfold baseNativeEdges oldEdgeList
  rw [List.map_map]
  exact List.map_id _

/-- After any number of lanes of each finite kind on every actual base
carrier segment, obtain a native rotation and its exact woven faces.
The two faces at a lane use its opposite order automatically.
This endpoint does not assert realization of room cuts or route strips. -/
theorem arbitrary_lane_book (mode : Mode) (lanes : Fin (pk mode)→ℕ) :
    let D' := NativeLanes.DartRotation.subdivide lanes (rotation mode)
    let F' := refinedFaces lanes (faceWords mode)
    let E' := ribbons (newEdgeList lanes (baseNativeEdges mode))
    (weave E' (faceArcs D'.initial)).Perm (faceArcs F') ∧
      F'.length + D'.initial.length=E'.length+2 ∧ F'.length=(faceWords mode).length := by
  open Classical in
  apply native_splice_certificate lanes (rotation mode) (baseNativeEdges mode) (faceWords mode)
    (baseNativeEdges_nodup mode) (baseNativeEdges_complete mode)
  · rw [native_old_ribbons]
    exact face_eq mode
  · rw [native_old_ribbons]
    exact euler mode

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.arbitrary_lane_book
