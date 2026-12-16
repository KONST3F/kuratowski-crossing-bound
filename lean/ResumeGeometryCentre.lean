import ResumeGeometryOrigin

/-! The three explicit rotations have the desired face cycles and
Euler value. They are connected, and these facts survive arbitrary
finite subdivisions of every segment. -/

namespace Kuratowski.OnePart.Mode
open Rotation NativeLanes SpanningExtraction LaneSubdivision
noncomputable section
variable {k : Kind} (M : Mode k)
attribute [local instance] eqEdge
set_option synthInstance.maxSize 512

def chambers : {k : Kind} → Mode k → List (List ℕ)
  | _, .hex => [[0,6,1],[1,6,3],[3,6,4],[4,6,0],[2,3,4,5],[5,0,1,2],[1,3,2],[4,0,5]]
  | _, M => M.faceCycles

theorem plate_codes :
    M.plates.map (List.map (peakCode ∘ dartVertex M.skeleton)) = M.chambers := by
  cases M <;> decide +kernel

theorem plate_live : ∀ u ∈ M.plates, u ≠ [] := by cases M <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem exact_weave :
    (weave (ribbons (oldEdgeList M.segments)) (faceArcs M.startBook)).Perm (faceArcs M.plates) := by
  cases M <;> decide +kernel

theorem centre_weave :
    (weave (ribbons (oldEdgeList M.segments)) (faceArcs M.spinning.initial)).Perm (faceArcs M.plates) :=
  (weave_preserves_perm _ (M.rearrange.flatMap_right cycleArcs)).trans M.exact_weave

theorem centre_euler :
    M.plates.length + M.spinning.initial.length = (ribbons (oldEdgeList M.segments)).length + 2 := by
  rw [M.rearrange.length_eq]
  cases M <;> decide +kernel

def near (a b : Peak k) : Prop := a=b ∨ ∃ e : M.Segment, M.skeleton.Joins e a b

instance near_decide (a b : Peak k) : Decidable (M.near a b) := by
  unfold near Graph.Joins
  infer_instance

set_option maxHeartbeats 3000000 in
theorem two_steps : ∀ v : Peak k, ∃ t, M.near (.inr ()) t ∧ M.near t v := by
  cases M <;> decide +kernel

theorem step {a b : Peak k} (h : M.near a b) :
    VertexReach M.skeleton (oldEdgeList M.segments) a b := by
  rcases h with rfl|⟨e,he⟩
  · exact .refl _
  · exact .rel _ _ ⟨_,List.mem_map.mpr ⟨e,M.seg_all e,rfl⟩,he⟩

theorem root_reach (v : Peak k) :
    VertexReach M.skeleton (oldEdgeList M.segments) (.inr ()) v := by
  obtain ⟨t,h,h'⟩ := M.two_steps v
  exact .trans _ _ _ (M.step h) (M.step h')

theorem centre_connected (u v : Peak k) :
    VertexReach M.skeleton (oldEdgeList M.segments) u v :=
  .trans _ _ _ (.symm _ _ (M.root_reach u)) (M.root_reach v)

variable (d : M.Segment → ℕ)
abbrev ground := NativeLanes.graph d M.skeleton
abbrev turns := NativeLanes.DartRotation.subdivide d M.spinning
abbrev perimeters := refinedFaces d M.plates
abbrev bands := newEdgeList d M.segments

theorem ground_weave :
    (weave (ribbons (M.bands d)) (faceArcs (M.turns d).initial)).Perm (faceArcs (M.perimeters d)) ∧
    (M.perimeters d).length + (M.turns d).initial.length = (ribbons (M.bands d)).length+2 ∧
    (M.perimeters d).length = M.plates.length :=
  native_splice_certificate d M.spinning M.segments M.plates M.seg_nodup M.seg_all
    M.centre_weave M.centre_euler

theorem ground_connected :
    Connected (M.turns d).initial (ribbons (M.bands d)) :=
  Native.connected_from_native _ _ (connected_subdivision M.skeleton d M.segments M.seg_all M.centre_connected)

theorem ground_loopless : (M.ground d).Loopless := graph_loopless _ _ M.loopless

theorem ground_unique : (pairedDarts (ribbons (M.bands d))).Nodup :=
  Rotation.DartRotation.ribbons_nodup_darts _ (newEdge_nodup _ _ M.seg_nodup)

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.ground_weave
#print axioms Kuratowski.OnePart.Mode.ground_connected
