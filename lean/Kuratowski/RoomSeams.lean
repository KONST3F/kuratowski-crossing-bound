import Kuratowski.LaneSubdivision

/-! Seam composition for labelled chambers. Inactive half-darts are
inserted in exactly the corresponding vertex and face sectors.
Each chamber then supplies its own edge pairs and refined face book;
the global weave separates by vertex IDs, and Euler counts glue. -/
namespace Kuratowski.Rotation.RoomSeams

open RoomSplice
open Classical
noncomputable section

variable {α : Type} [DecidableEq α]

/-- At the vertex sector following the reverse dart, insert the same
placeholder path as at the outgoing face sector. Old involution fixes
each fresh placeholder, so the two insertions give literally the same
global left-face turns. -/
theorem insert_inactive_sectors
    (vs fs : FaceBook α) (ps : List (α×α)) (add : α→List α)
    (fresh : ∀ a y, y∈add a → y∉pairedDarts ps)
    (hBook : (weave ps (faceArcs vs)).Perm (faceArcs fs)) :
    (weave ps (faceArcs (expandBook (add ∘ treeMate ps) vs))).Perm
      (faceArcs (expandBook add fs)) := by
  rw [faceArcs_expand,faceArcs_expand,weave_is_treeMate]
  have h := hBook
  rw [weave_is_treeMate] at h
  have H := h.flatMap_right fun p => pathArcs p.1 (add p.1) p.2
  rw [List.flatMap_map] at H
  rw [List.map_flatMap]
  refine (List.Perm.flatMap_left _ ?_).trans H
  intro p hp
  rcases p with ⟨a,b⟩
  have hh (x : α) (hx : x∈add (treeMate ps a)) : treeMate ps x=x :=
    treeMate_fixed (fresh _ _ hx)
  exact List.Perm.of_eq (mapSource_pathArcs _ _ _ _ hh)

structure Chamber where
  boundary : List α
  interior : FaceBook α
  edges : List (α×α)
  faces : FaceBook α
  localDarts : (pairedDarts edges).Nodup
  eligible : admissiblePairs (boundary++interior.flatten) edges
  localBook : (weave edges (cycleArcs boundary ++ faceArcs interior)).Perm (faceArcs faces)
  disk_counts : faces.length + interior.length=edges.length+1

namespace Chamber
variable (R : Chamber (α:=α))

def work : List α := R.boundary ++ R.interior.flatten
def arcs : List (α×α) := cycleArcs R.boundary ++ faceArcs R.interior

theorem arcs_as_book : R.arcs=faceArcs (R.boundary::R.interior) := by
  simp [arcs,faceArcs]

theorem arcSource_mem {a b : α} (h : (a,b)∈R.arcs) : a∈R.work := by
  rw [R.arcs_as_book] at h
  obtain ⟨w,hw,ha⟩ := List.mem_flatMap.mp h
  exact List.mem_flatten.mpr ⟨w,hw,(mem_cycleArcs ha).1⟩

theorem faces_used : R.work.Perm R.faces.flatten := by
  have H := R.localBook
  change (weave R.edges R.arcs).Perm (faceArcs R.faces) at H
  rw [weave_is_treeMate,R.arcs_as_book] at H
  exact same_darts_of_src_perm _ _ _ H

theorem edge_source_in {a b : α} (h : (a,b)∈R.edges) : a∈R.work :=
  (R.eligible _ h).1

theorem edge_target_in {a b : α} (h : (a,b)∈R.edges) : b∈R.work :=
  (R.eligible _ h).2.1

theorem paired_in {d : α} (h : d∈pairedDarts R.edges) : d∈R.work := by
  obtain ⟨⟨a,b⟩,hp,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with (rfl|h)
  · exact R.edge_source_in hp
  · have H := List.mem_singleton.mp h
    exact H.symm ▸ R.edge_target_in hp

end Chamber

def allEdges (rooms : List (Chamber (α:=α))) : List (α×α) := rooms.flatMap Chamber.edges
def allInterior (rooms : List (Chamber (α:=α))) : FaceBook α := rooms.flatMap Chamber.interior
def allFaces (rooms : List (Chamber (α:=α))) : FaceBook α := rooms.flatMap Chamber.faces
def allWork (rooms : List (Chamber (α:=α))) : List α := rooms.flatMap Chamber.work
def allArcs (rooms : List (Chamber (α:=α))) : List (α×α) := rooms.flatMap Chamber.arcs

theorem weave_append_arcs (ps A B : List (α×α)) :
    weave ps (A++B)=weave ps A ++ weave ps B := by
  rw [weave_is_treeMate,weave_is_treeMate,weave_is_treeMate,List.map_append]

theorem weave_fixes (ps as : List (α×α))
    (h : ∀ p∈as, p.1∉pairedDarts ps) : weave ps as=as := by
  rw [weave_is_treeMate]
  calc
    as.map (mapSource (treeMate ps)) = as.map id := List.map_congr_left (fun p hp => Prod.ext (treeMate_fixed (h p hp)) rfl)
    _ = _ := List.map_id _

theorem paired_allEdges (rooms : List (Chamber (α:=α))) :
    pairedDarts (allEdges rooms)=rooms.flatMap (fun R => pairedDarts R.edges) := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    simp only [allEdges,List.flatMap_cons] at *
    rw [show ∀ x y, pairedDarts (x++y)=pairedDarts x++pairedDarts y from by
      intro x y; exact List.flatMap_append,ih]

theorem allEdges_paired_in (rooms : List (Chamber (α:=α))) {d : α}
    (h : d∈pairedDarts (allEdges rooms)) : d∈allWork rooms := by
  rw [paired_allEdges] at h
  obtain ⟨R,hR,hd⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨R,hR,R.paired_in hd⟩

theorem work_disjoint_head (R : Chamber (α:=α)) (rooms : List (Chamber (α:=α)))
    (hN : (allWork (R::rooms)).Nodup) : R.work.Disjoint (allWork rooms) :=
  fun _ ha hb => (List.nodup_append.mp hN).2.2 _ ha _ hb rfl

theorem allArcs_source_in (rooms : List (Chamber (α:=α))) {p : α×α} (hp : p∈allArcs rooms) :
    p.1∈allWork rooms := by
  obtain ⟨R,hR,hQ⟩ := List.mem_flatMap.mp hp
  exact List.mem_flatMap.mpr ⟨R,hR,R.arcSource_mem hQ⟩

theorem weave_asynchronous (rooms : List (Chamber (α:=α))) (hN : (allWork rooms).Nodup) :
    weave (allEdges rooms) (allArcs rooms) = rooms.flatMap (fun R => weave R.edges R.arcs) := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    have H := work_disjoint_head R rs hN
    have Htail : (allWork rs).Nodup := (List.nodup_append.mp hN).2.1
    have tailFix : weave R.edges (allArcs rs)=allArcs rs :=
      weave_fixes _ _ (fun p hp hh => H (R.paired_in hh) (allArcs_source_in rs hp))
    have headFix : weave (allEdges rs) (weave R.edges R.arcs)=weave R.edges R.arcs := by
      apply weave_fixes
      intro p hp hQ
      rw [weave_is_treeMate] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact H (treeMate_mem R.localDarts R.eligible (R.arcSource_mem hq)) (allEdges_paired_in rs hQ)
    change weave (R.edges ++ allEdges rs) (R.arcs ++ allArcs rs) =
      weave R.edges R.arcs ++ rs.flatMap (fun R => weave R.edges R.arcs)
    rw [weave_append,weave_append_arcs,tailFix,weave_append_arcs,headFix,ih Htail]

theorem allFaces_arcs (rooms : List (Chamber (α:=α))) :
    faceArcs (allFaces rooms)=rooms.flatMap (fun R => faceArcs R.faces) := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    simp only [allFaces,List.flatMap_cons,faceArcs,List.flatMap_append] at *
    rw [ih]

theorem global_faces (rooms : List (Chamber (α:=α))) (hN : (allWork rooms).Nodup) :
    (weave (allEdges rooms) (allArcs rooms)).Perm (faceArcs (allFaces rooms)) := by
  rw [weave_asynchronous _ hN,allFaces_arcs]
  exact List.Perm.flatMap_left _ (fun R _ => R.localBook)

theorem allFaces_count (rooms : List (Chamber (α:=α))) :
    (allFaces rooms).length + (allInterior rooms).length=(allEdges rooms).length+rooms.length := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    simp only [allFaces,allInterior,allEdges,List.flatMap_cons,List.length_append,List.length_cons] at *
    have H := R.disk_counts
    omega

theorem allArcs_reorder (rooms : List (Chamber (α:=α))) :
    (faceArcs (rooms.map Chamber.boundary) ++ faceArcs (allInterior rooms)).Perm (allArcs rooms) := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    have H (a b c d : List (α×α)) : ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=b) (l₂:=c)).append_left a |>.append_right d
    change ((cycleArcs R.boundary ++ faceArcs (rs.map Chamber.boundary)) ++
      faceArcs (R.interior++allInterior rs)).Perm (R.arcs++allArcs rs)
    have hAppend : faceArcs (R.interior++allInterior rs) =
        faceArcs R.interior ++ faceArcs (allInterior rs) := List.flatMap_append
    rw [hAppend]
    exact (H _ _ _ _).trans (ih.append_left R.arcs)

/-- Global seam theorem. The chamber refinements share the actual
pre-spliced boundary inventories, not arbitrary event matrices. Fresh
room darts must be separate from base ribbon ends. The refined face
permutation and Euler count are obtained without a geometry axiom. -/
theorem glue_room_books (vs fs : FaceBook α) (base : List (α×α)) (add : α→List α)
    (rooms : List (Chamber (α:=α)))
    (fresh_add : ∀ a y, y∈add a → y∉pairedDarts base)
    (fresh_rooms : ∀ x∈(allInterior rooms).flatten, x∉pairedDarts base)
    (hBound : rooms.map Chamber.boundary=expandBook add fs)
    (hND : (allWork rooms).Nodup)
    (hBase : (weave base (faceArcs vs)).Perm (faceArcs fs))
    (hEuler : fs.length+vs.length=base.length+2) :
    let V := expandBook (add ∘ treeMate base) vs ++ allInterior rooms
    let E := base ++ allEdges rooms
    let F := allFaces rooms
    (weave E (faceArcs V)).Perm (faceArcs F) ∧ F.length+V.length=E.length+2 := by
  have hFix : weave base (faceArcs (allInterior rooms))=faceArcs (allInterior rooms) := by
    apply weave_fixes
    intro p hp
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp hp
    exact fresh_rooms _ (List.mem_flatten.mpr ⟨w,hw,(mem_cycleArcs h).1⟩)
  have hAc := insert_inactive_sectors vs fs base add fresh_add hBase
  have hReorder := allArcs_reorder rooms
  rw [hBound] at hReorder
  have hB : rooms.length=fs.length := by
    have H := congrArg List.length hBound
    simpa only [List.length_map,expandBook_old_face_count] using H
  refine ⟨?_,?_⟩
  · simp only [weave_append,faceArcs,List.flatMap_append]
    rw [← faceArcs,← faceArcs,weave_append_arcs,hFix]
    exact (weave_preserves_perm _ ((hAc.append_right _).trans hReorder)).trans (global_faces rooms hND)
  · simp only [List.length_append,expandBook_old_face_count]
    have H := allFaces_count rooms
    omega

end
end Kuratowski.Rotation.RoomSeams

#print axioms Kuratowski.Rotation.RoomSeams.insert_inactive_sectors
#print axioms Kuratowski.Rotation.RoomSeams.weave_asynchronous
#print axioms Kuratowski.Rotation.RoomSeams.glue_room_books

