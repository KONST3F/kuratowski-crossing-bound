import ResumeGeometryFamily
import Kuratowski.SpanningExtraction

/-! The global surface after adding all room ribbons. The proof
requires only the unrefined, possibly slotted, rotation. -/
namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α R K Z : Type} [DecidableEq α]

def onPairs {β : Type} (f : α → β) (p : α×α) := (f p.1,f p.2)

omit [DecidableEq α] in
theorem paired_onPairs {β : Type} (f : α → β) (ps : List (α×α)) :
    pairedDarts (ps.map (onPairs f)) = (pairedDarts ps).map f := by
  simp [pairedDarts,onPairs,List.flatMap_map,List.map_flatMap]

theorem weave_onPairs {β : Type} [DecidableEq β] (f : α ↪ β) (ps as : List (α×α)) :
    weave (ps.map (onPairs f)) (as.map (onPairs f)) = (weave ps as).map (onPairs f) := by
  induction ps generalizing as with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have H (x : α) : swapDart (f a) (f b) (f x)=f (swapDart a b x) := by
      simp only [swapDart,f.injective.eq_iff]
      split_ifs <;> rfl
    change weave (ps.map (onPairs f))
      ((as.map (onPairs f)).map (mapSource (swapDart (f a) (f b)))) =
      (weave ps (as.map (mapSource (swapDart a b)))).map (onPairs f)
    rw [← ih]
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left (fun p _ => Prod.ext (H p.1) rfl)

theorem book_onPairs {β : Type} [DecidableEq β] (f : α ↪ β)
    {ps : List (α×α)} {vs fs : FaceBook α} (hb : (weave ps (faceArcs vs)).Perm (faceArcs fs)) :
    (weave (ps.map (onPairs f)) (faceArcs (vs.map (List.map f)))).Perm
      (faceArcs (fs.map (List.map f))) := by
  rw [LaneSubdivision.faceArcs_map,LaneSubdivision.faceArcs_map]
  change (weave (ps.map (onPairs f)) ((faceArcs vs).map (onPairs f))).Perm
    ((faceArcs fs).map (onPairs f))
  rw [weave_onPairs]
  exact hb.map _

namespace Rooms
variable (W : Rooms α R K Z) (rs : List R) (vs : FaceBook α) (ps : List (α×α))

def finalV := vs.map (List.map W.old) ++ W.inside rs
def finalE := ps.map (onPairs W.old) ++ W.links rs

theorem boundary_eq :
    (W.panels rs).map Chamber.boundary = (W.boundaries rs).map (List.map W.old) := by
  simp only [panels,boundaries,List.map_map,Function.comp_def,W.boundary]

theorem global_euler (he : (W.boundaries rs).length + vs.length = ps.length+2) :
    (W.panes rs).length + (W.finalV rs vs).length = (W.finalE rs ps).length+2 := by
  have H := allFaces_count (W.panels rs)
  change (W.panes rs).length + (W.inside rs).length =
    (W.links rs).length + (rs.map W.cell).length at H
  simp only [boundaries,finalV,finalE,List.length_map,List.length_append] at *
  omega

theorem global_weave (hn : (W.boundaries rs).flatten.Nodup)
    (hb : (weave ps (faceArcs vs)).Perm (faceArcs (W.boundaries rs))) :
    (weave (W.finalE rs ps) (faceArcs (W.finalV rs vs))).Perm
      (faceArcs (W.panes rs)) := by
  have hFix : weave (ps.map (onPairs W.old)) (faceArcs (W.inside rs)) =
      faceArcs (W.inside rs) := by
    apply weave_fixes
    intro p hp h
    obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp hp
    have hSrc := List.mem_flatten.mpr ⟨w,hw,(mem_cycleArcs hh).1⟩
    rw [paired_onPairs] at h
    obtain ⟨x,_,he⟩ := List.mem_map.mp h
    exact W.outside rs x (he.symm ▸ hSrc)
  have hr := allArcs_reorder (W.panels rs)
  rw [W.boundary_eq] at hr
  have H := book_onPairs W.old hb
  rw [finalE,finalV,weave_append,show ∀ x y : FaceBook W.Dart,
    faceArcs (x++y) = faceArcs x ++ faceArcs y from fun _ _ => List.flatMap_append,
    weave_append_arcs,hFix]
  exact (weave_preserves_perm _ ((H.append_right _).trans hr)).trans
    (global_faces _ (W.work_clean hn))

theorem vertices_clean (hn : (W.boundaries rs).flatten.Nodup)
    (hv : vs.flatten.Nodup) : (W.finalV rs vs).flatten.Nodup := by
  rw [finalV,List.flatten_append,← List.map_flatten,List.nodup_append]
  refine ⟨hv.map W.old.injective,W.inside_clean hn,?_⟩
  intro a ha b hb he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact W.outside rs x (he.symm ▸ hb)

theorem ribbons_clean (hn : (W.boundaries rs).flatten.Nodup)
    (hp : (pairedDarts ps).Nodup)
    (fresh : ∀ r ∈ rs, ∀ x ∈ pairedDarts (W.room r).pairs, x ∉ pairedDarts ps) :
    (pairedDarts (W.finalE rs ps)).Nodup := by
  rw [finalE,show ∀ x y : List (W.Dart × W.Dart),
    pairedDarts (x++y) = pairedDarts x ++ pairedDarts y from fun _ _ => List.flatMap_append,
    paired_onPairs,List.nodup_append]
  refine ⟨hp.map W.old.injective,W.links_clean hn,?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨r,hr,h⟩ := (W.links_old rs x).mp (he.symm ▸ hb)
  exact fresh r hr x h hx

theorem vertex_nonempty (hv : ∀ u ∈ vs, u ≠ []) : ∀ u ∈ W.finalV rs vs, u ≠ [] := by
  intro u hu
  rcases List.mem_append.mp hu with hm|hm
  · obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hm
    simpa using hv _ hv'
  · obtain ⟨r,_,i,j,_,rfl⟩ := W.inner_record hm
    exact List.cons_ne_nil _ _
end Rooms
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Rooms.global_weave
#print axioms Kuratowski.Rotation.Sweep.Rooms.global_euler
