import Kuratowski.SeamMap

/-! Disjoint union of two spherical scenes before a vertex splice.
Their paired slots act independently; each face stays on its own side. -/
namespace Kuratowski.Rotation.Painted
open Classical TwoSum
noncomputable section
variable {α E : Type} [DecidableEq α]

def Apart (S T : Scene α E) := ∀ a ∈ S.W.flatten, a ∉ T.W.flatten

theorem Scene.occurs (S : Scene α E) {a : α} (ha : a ∈ pairedDarts S.ps) :
    a ∈ S.W.flatten := by
  obtain ⟨⟨x,y⟩,hp,h⟩ := List.mem_flatMap.mp ha
  change a ∈ [x,y] at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl
  · exact (S.fit _ hp).1
  · exact (S.fit _ hp).2.1

theorem Scene.face_slots (S : Scene α E) : S.W.flatten.Perm S.faces.flatten := by
  have H := S.arcs
  rw [weave_is_treeMate] at H
  exact same_darts_of_src_perm _ _ _ H

theorem mate_append (ps qs : List (α × α)) (a : α) :
    treeMate (ps++qs) a = treeMate qs (treeMate ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    exact ih (swapDart x y a)

omit [DecidableEq α] in
theorem source {W : FaceBook α} {p : α × α} (h : p ∈ faceArcs W) : p.1 ∈ W.flatten := by
  have he : (faceArcs W).map Prod.fst = W.flatten := by
    simp [faceArcs,List.map_flatMap,map_src_cycleArcs]
  rw [← he]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

namespace Apart
variable {S T : Scene α E} (h : Apart S T)
include h

theorem symm : Apart T S := fun a ha hb => h a hb ha

theorem clean : (S.W ++ T.W).flatten.Nodup := by
  rw [List.flatten_append]
  exact List.nodup_append.mpr ⟨S.clean,T.clean,fun x hx _ hy he => h x hx (he.symm ▸ hy)⟩

theorem fresh : (pairedDarts (S.ps ++ T.ps)).Nodup := by
  rw [pairedDarts,List.flatMap_append]
  exact List.nodup_append.mpr ⟨S.fresh,T.fresh,
    fun x hx _ hy he => h x (S.occurs hx) (he.symm ▸ T.occurs hy)⟩

theorem mate_left {a : α} (ha : a ∈ S.W.flatten) :
    treeMate (S.ps++T.ps) a = treeMate S.ps a := by
  rw [mate_append]
  exact treeMate_fixed (fun ht => h _ (treeMate_mem S.fresh S.fit ha) (T.occurs ht))

theorem mate_right {a : α} (ha : a ∈ T.W.flatten) :
    treeMate (S.ps++T.ps) a = treeMate T.ps a := by
  rw [mate_append,treeMate_fixed (ps:=S.ps) (x:=a) (fun hs => h _ (S.occurs hs) ha)]

theorem arcs : (weave (S.ps++T.ps) (faceArcs (S.W ++ T.W))).Perm
    (faceArcs (S.faces ++ T.faces)) := by
  rw [faceArcs_append,faceArcs_append,weave_is_treeMate,List.map_append]
  apply List.Perm.append
  · apply List.Perm.trans _ S.arcs
    rw [weave_is_treeMate]
    apply List.Perm.of_eq
    exact List.map_congr_left (fun _ hp => Prod.ext (h.mate_left (source hp)) rfl)
  · apply List.Perm.trans _ T.arcs
    rw [weave_is_treeMate]
    apply List.Perm.of_eq
    exact List.map_congr_left (fun _ hp => Prod.ext (h.mate_right (source hp)) rfl)

theorem cross_faces {a b : α} (ha : a ∈ S.W.flatten) (hb : b ∈ T.W.flatten) :
    ¬ SameWord (S.faces ++ T.faces) (treeMate (S.ps++T.ps) a) (treeMate (S.ps++T.ps) b) := by
  rw [h.mate_left ha,h.mate_right hb]
  rintro ⟨w,hw,hx,hy⟩
  rcases List.mem_append.mp hw with hs | ht
  · exact h _ (S.face_slots.mem_iff.mpr (List.mem_flatten.mpr ⟨w,hs,hy⟩))
      (treeMate_mem T.fresh T.fit hb)
  · exact h _ (treeMate_mem S.fresh S.fit ha)
      (T.face_slots.mem_iff.mpr (List.mem_flatten.mpr ⟨w,ht,hx⟩))

end Apart
#print axioms Apart.arcs
#print axioms Apart.cross_faces
end
end Kuratowski.Rotation.Painted
