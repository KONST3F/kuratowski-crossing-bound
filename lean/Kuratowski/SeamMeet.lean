import Kuratowski.SeamPair

/-! A vertex sum joins exactly one vertex word and exactly one face word.
The face join is at the corresponding mates of the two vertex cuts. -/
namespace Kuratowski.Rotation.Painted
open Classical TwoSum
noncomputable section
variable {α E : Type}

theorem preserves_word {U W : FaceBook α} {a b : α} (j : VertexJoin a b U W)
    {x y : α} (h : SameWord U x y) : SameWord W x y := by
  obtain ⟨w,hw,hx,hy⟩ := h
  rw [j.merged]
  rcases List.mem_cons.mp (j.first.extracted.mem_iff.mp hw) with rfl | hw
  · have H (z : α) (hz : z ∈ j.first.original) :
        z ∈ a :: (j.second.tail ++ b :: j.first.tail) := by
      rcases List.mem_cons.mp (j.first.rotated_perm.mem_iff.mp hz) with rfl | hh
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hh))
    exact ⟨_,List.mem_cons_self,H _ hx,H _ hy⟩
  rcases List.mem_cons.mp (j.second.extracted.mem_iff.mp hw) with rfl | hw
  · have H (z : α) (hz : z ∈ j.second.original) :
        z ∈ a :: (j.second.tail ++ b :: j.first.tail) := by
      rcases List.mem_cons.mp (j.second.rotated_perm.mem_iff.mp hz) with rfl | hh
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hh)
    exact ⟨_,List.mem_cons_self,H _ hx,H _ hy⟩
  exact ⟨w,List.mem_cons_of_mem _ hw,hx,hy⟩

theorem reach_join {U X W : FaceBook α} {a b : α} (j : VertexJoin a b U W)
    {ps qs : List (α × α)} (hW : ∀ w ∈ X, w ∈ U) (hp : ∀ p ∈ ps, p ∈ qs)
    {x y : α} (h : ForestReach X ps x y) : ForestReach W qs x y := by
  induction h with
  | refl => exact .refl _
  | vertex h =>
    obtain ⟨w,hw,hx,hy⟩ := h
    exact .vertex (preserves_word j ⟨w,hW _ hw,hx,hy⟩)
  | edge he => exact .edge (hp _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

variable [DecidableEq α] {S T : Scene α E} {W : FaceBook α} {a b : α}

theorem joined_conn (ha : a ∈ S.W.flatten) (hb : b ∈ T.W.flatten)
    (j : VertexJoin a b (S.W ++ T.W) W) (p : (S.W ++ T.W).flatten.Perm W.flatten) :
    SpanningExtraction.Connected W (S.ps ++ T.ps) := by
  have ab : ForestReach W (S.ps ++ T.ps) a b := by
    apply ForestReach.vertex
    rw [j.merged]
    exact ⟨_,List.mem_cons_self,List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩
  have anchor (x : α) (hx : x ∈ W.flatten) : ForestReach W (S.ps ++ T.ps) a x := by
    have hh := p.mem_iff.mpr hx
    rw [List.flatten_append] at hh
    rcases List.mem_append.mp hh with h | h
    · exact reach_join j (fun _ hw => List.mem_append_left _ hw)
        (fun _ hp => List.mem_append_left _ hp) (S.conn _ ha _ h)
    · exact ab.trans (reach_join j (fun _ hw => List.mem_append_right _ hw)
        (fun _ hp => List.mem_append_right _ hp) (T.conn _ hb _ h))
  exact fun x hx y hy => (anchor x hx).symm.trans (anchor y hy)

theorem swap_mates (f : α → α) (hf : Function.Injective f) (a b : α)
    (arcs : List (α × α)) :
    (arcs.map (mapSource (swapDart a b))).map (mapSource f) =
    (arcs.map (mapSource f)).map (mapSource (swapDart (f a) (f b))) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨x,y⟩ _
  apply Prod.ext
  · simp only [Function.comp_apply,mapSource,swapDart,hf.eq_iff,apply_ite f]
  · rfl

namespace Apart
variable (h : Apart S T)
include h

theorem faces_join (ha : a ∈ S.W.flatten) (hb : b ∈ T.W.flatten)
    (j : VertexJoin a b (S.W ++ T.W) W) :
    ∃ B : FaceBook α, (∀ f ∈ B, f ≠ []) ∧
      (weave (S.ps++T.ps) (faceArcs W)).Perm (faceArcs B) ∧
      B.length + W.length = (S.ps++T.ps).length + 2 := by
  let m := treeMate (S.ps++T.ps)
  have hP : (S.W ++ T.W).flatten.Perm (S.faces++T.faces).flatten := by
    rw [List.flatten_append,List.flatten_append]
    exact S.face_slots.append T.face_slots
  have hA : m a ∈ (S.faces++T.faces).flatten := by
    unfold m
    rw [h.mate_left ha,List.flatten_append]
    exact List.mem_append_left _ (S.face_slots.mem_iff.mp (treeMate_mem S.fresh S.fit ha))
  have hB : m b ∈ (S.faces++T.faces).flatten := by
    unfold m
    rw [h.mate_right hb,List.flatten_append]
    exact List.mem_append_right _ (T.face_slots.mem_iff.mp (treeMate_mem T.fresh T.fit hb))
  obtain ⟨B,⟨k⟩⟩ := VertexJoin.exists_of_apart _ _ _ hA hB (h.cross_faces ha hb)
  refine ⟨B,k.nonempty_words ?_,?_,?_⟩
  · intro w hw
    exact (List.mem_append.mp hw).elim (S.ne w) (T.ne w)
  · rw [weave_is_treeMate]
    have he := h.arcs
    rw [weave_is_treeMate] at he
    apply ((j.arc_perm h.clean).symm.map _).trans
    rw [swap_mates _ (treeMate_involutive h.fresh).injective]
    exact (he.map _).trans (k.arc_perm (hP.nodup_iff.mp h.clean))
  · have hw := j.length_delta
    have hf := k.length_delta
    have hs := S.euler
    have ht := T.euler
    rw [List.length_append] at hw hf ⊢
    omega

theorem join (eq : S.ink = T.ink) (ha : a ∈ S.W.flatten) (hb : b ∈ T.W.flatten)
    (j : VertexJoin a b (S.W ++ T.W) W) :
    ∃ R : Scene α E, R.W = W ∧ R.ps = S.ps ++ T.ps ∧ R.ink = S.ink := by
  obtain ⟨B,hn,har,he⟩ := h.faces_join ha hb j
  have p := same_darts_of_src_perm (S.W++T.W) W _ (j.arc_perm h.clean)
  have pp := p
  rw [List.flatten_append] at pp
  let R : Scene α E := {
    W := W
    ps := S.ps ++ T.ps
    faces := B
    ink := S.ink
    clean := p.nodup_iff.mp h.clean
    words := j.nonempty_words (fun w hw => (List.mem_append.mp hw).elim (S.words w) (T.words w))
    live := by rw [j.merged]; exact List.cons_ne_nil _ _
    fresh := h.fresh
    fit := by
      intro q hq
      rcases List.mem_append.mp hq with u | u
      · obtain ⟨x,y,z⟩ := S.fit q u
        exact ⟨pp.mem_iff.mp (List.mem_append_left _ x),pp.mem_iff.mp (List.mem_append_left _ y),z⟩
      · obtain ⟨x,y,z⟩ := T.fit q u
        exact ⟨pp.mem_iff.mp (List.mem_append_right _ x),pp.mem_iff.mp (List.mem_append_right _ y),z⟩
    conn := joined_conn ha hb j p
    ne := hn
    arcs := har
    euler := he
    paired := by
      intro q hq
      rcases List.mem_append.mp hq with u | u
      · exact S.paired q u
      · rw [eq]; exact T.paired q u
    covered := by
      intro x hx hh
      rw [pairedDarts,List.flatMap_append]
      rcases List.mem_append.mp (pp.mem_iff.mpr hx) with u | u
      · exact List.mem_append_left _ (S.covered _ u hh)
      · rw [eq] at hh
        exact List.mem_append_right _ (T.covered _ u hh) }
  exact ⟨R,rfl,rfl,rfl⟩

end Apart
#print axioms Apart.faces_join
#print axioms Apart.join
end
end Kuratowski.Rotation.Painted
