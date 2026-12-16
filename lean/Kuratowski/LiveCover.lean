import Kuratowski.PoleDeletion
import DartDeletion

namespace Kuratowski.Rotation.PoleDeletion
open scoped Classical
open FaceSimplicity DartDeletion
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable [DecidableEq (DType E)] (v : V)
variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)
variable (hC : UnitRouting.Stage.DeletionThree G) (hV : 3≤Fintype.card V)

def ghosts := (D.word v).map flip

def liveWord (L : List (DType E)) := L.filter (fun d => decide (active (G:=G) v d))

def liveBook (F : FaceBook (DType E)) := F.map (liveWord (G:=G) v)

omit [Fintype V] [DecidableEq (DType E)] in
theorem liveWord_mem (L : List (DType E)) (d : DType E) :
    d∈liveWord (G:=G) v L ↔ d∈L ∧ active (G:=G) v d := by simp [liveWord]

omit [Fintype V] [DecidableEq (DType E)] in
theorem liveBook_flat (F : FaceBook (DType E)) :
    (liveBook (G:=G) v F).flatten=liveWord (G:=G) v F.flatten := by
  induction F with
  | nil => rfl
  | cons w F ih =>
    change liveWord (G:=G) v w ++ (liveBook (G:=G) v F).flatten =
      liveWord (G:=G) v (w++F.flatten)
    rw [ih]
    unfold liveWord
    rw [List.filter_append]

omit [Fintype V] [DecidableEq (DType E)] in
theorem liveBook_nodup (F : FaceBook (DType E)) (h : F.flatten.Nodup) :
    (liveBook (G:=G) v F).flatten.Nodup := by
  rw [liveBook_flat]
  exact List.filter_sublist.nodup h

variable (hG : G.Loopless)

omit [Fintype V] [DecidableEq (DType E)] in
private theorem active_iff_avoid_ghost {d : DType E} (h : d∉D.word v) :
    active (G:=G) v d ↔ d∉ghosts v D := by
  rw [active,incident_iff_star_slots D v]
  have hh : d∈ghosts v D ↔ flip d∈D.word v := by
    rw [ghosts,List.mem_map]
    exact ⟨fun ⟨e,he,he'⟩ => (show e=flip d from by
      simpa only [flip_twice] using congrArg FaceSimplicity.flip he') ▸ he,
      fun he => ⟨flip d,he,flip_twice _⟩⟩
  rw [hh]
  simp [h]

include hC hV in
omit [DecidableEq (DType E)] in
private theorem wordLive (x : V) (hx : x≠v) :
    ∃ d∈D.word x, active (G:=G) v d := by
  let y : OutsideVertex v := ⟨x,hx⟩
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (restrictWord_nonempty v D hC hV y)
  obtain ⟨d,hd,h⟩ := List.mem_filterMap.mp hq
  have he := (project_spec v q).mp h
  exact ⟨d,hd,he ▸ q.1.val.property⟩

omit [Fintype V] in
private theorem unstar_fixed {d : DType E} (h : ¬active (G:=G) v d) :
    treeMate (ribbons (unstar es G v)) d=d := by
  apply treeMate_fixed
  intro hi
  obtain ⟨p,hp,hd⟩ := List.mem_flatMap.mp hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have hh : d.1=e := by
    rcases List.mem_cons.mp hd with h|h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst (List.mem_singleton.mp h)
  have hEdge : ¬ G.Incident e.val v := of_decide_eq_true (List.mem_filter.mp he).2
  exact h (show ¬ G.Incident d.1.val v from hh.symm ▸ hEdge)

omit [Fintype V] in
private theorem mapSource_center (C : List (DType E))
    (hC : C=D.word v) :
    ((cycleArcs C).map (mapSource (treeMate (ribbons (unstar es G v)))))=cycleArcs C := by
  conv_rhs => rw [← List.map_id (cycleArcs C)]
  apply List.map_congr_left
  rintro ⟨a,b⟩ hab
  have ha := (mem_cycleArcs hab).1
  have hI : ¬active (G:=G) v a := by
    intro h
    exact h ((incident_iff_star_slots D v a).mpr (Or.inl (hC ▸ ha)))
  simp [mapSource,unstar_fixed v es hI]

include hC hV in
private theorem cover_live_for_slot (cover : List (DType E)) (rest : FaceBook (DType E))
    (hN : (D.word v::cover::rest).flatten.Nodup)
    (hBook : (weave (ribbons (unstar es G v)) (faceArcs D.initial)).Perm
      (faceArcs (D.word v::cover::rest)))
    (d : DType E) (hd : d∈cover) (hOut : dartVertex G d≠v) :
    ∃ q∈cover, active (G:=G) v q ∧ dartVertex G q=dartVertex G d := by
  let w := dartVertex G d
  by_contra hn
  have hNo (a : DType E) (ha : a∈cover) (hOwner : dartVertex G a=w) :
      ¬active (G:=G) v a := fun h => hn ⟨a,ha,h,hOwner⟩
  obtain ⟨z,hz,hzAct⟩ := wordLive v D hC hV w hOut
  have hc : ∀ a b, (a,b)∈cycleArcs (D.word w) → a∈cover → b∈cover := by
    intro a b hab ha
    have hₐ := (D.contents w a).mp (mem_cycleArcs hab).1
    have hArc : (a,b)∈faceArcs (D.word v::cover::rest) := by
      apply hBook.mem_iff.mp
      rw [weave_is_treeMate]
      refine List.mem_map.mpr ⟨(a,b),List.mem_flatMap.mpr ⟨D.word w,D.mem_initial_word w,hab⟩,?_⟩
      change (treeMate (ribbons (unstar es G v)) a,b)=(a,b)
      rw [unstar_fixed v es (hNo a ha hₐ)]
    exact face_mem_closed _ cover (List.mem_cons_of_mem _ List.mem_cons_self) hN a b hArc ha
  have hg := close_cycle (D.word w) d ((D.contents w d).mpr rfl) hd hc z hz
  exact hNo z hg ((D.contents w z).mp hz) hzAct

private theorem avoid_flat_of_front {A : Type} (C : List A) (W : FaceBook A)
    (hN : (C::W).flatten.Nodup) {d : A} (h : d∈W.flatten) : d∉C :=
  fun hc => (List.nodup_append.mp hN).2.2 _ hc _ h rfl

omit [Fintype V] in
private theorem filtered_book_of_cut (W : FaceBook (DType E))
    (hW : ∀ d∈W.flatten,d∉D.word v) : CutAll (ghosts v D) W = liveBook (G:=G) v W := by
  rw [cutAll_eq]
  apply List.map_congr_left
  intro w hw
  apply List.filter_congr
  intro d hd
  exact decide_eq_decide.mpr (active_iff_avoid_ghost v D (hW d (List.mem_flatten.mpr ⟨w,hw,hd⟩))).symm

include hEs hAll hC hV hG in
/-- The deletion has one actual live exterior face containing an actual
outgoing dart at every old pole neighbor. There are no ghost slots in
either resulting book. -/
theorem live_cover (F : FaceBook (DType E)) (hFN : F.flatten.Nodup)
    (hFNE : ∀ f∈F,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hS : ∀ f∈F, (f.map (dartVertex G ∘ flip)).Nodup) :
    ∃ (oldVertices : FaceBook (DType E)) (oldCover : List (DType E)) (oldRest : FaceBook (DType E)),
      D.initial.Perm (D.word v::oldVertices) ∧
      (weave (ribbons (unstar es G v)) (faceArcs (liveBook (G:=G) v oldVertices))).Perm
        (faceArcs (liveBook (G:=G) v (oldCover::oldRest))) ∧
      (liveBook (G:=G) v (oldCover::oldRest)).flatten.Nodup ∧
      (∀ f∈liveBook (G:=G) v (oldCover::oldRest),f≠[]) ∧
      F.length=(D.word v).length+oldRest.length ∧
      (∀ a∈D.word v, ∃ q∈liveWord (G:=G) v oldCover,
          dartVertex G q=dartVertex G (flip a)) := by
  obtain ⟨cover,rest,hB,hN,hL,hCovers,hRest⟩ :=
    native_star_book D es hEs hAll v F hBook hFN hS hG
  obtain ⟨L,R,hW⟩ := List.mem_iff_append.mp (D.mem_initial_word v)
  let W := L++R
  have hWP : D.initial.Perm (D.word v::W) := hW ▸ List.perm_middle
  have hWN := hWP.flatten.nodup_iff.mp D.initial_nodup
  have hX : ∀ d∈W.flatten,d∉D.word v := fun d h => avoid_flat_of_front _ _ hWN h
  have hY : ∀ d∈(cover::rest).flatten,d∉D.word v := fun d h => avoid_flat_of_front _ _ hN h
  have hArc : ((faceArcs W).map (mapSource (treeMate (ribbons (unstar es G v))))).Perm
      (faceArcs (cover::rest)) := by
    have hA := (weave_preserves_perm (ribbons (unstar es G v)) (hWP.symm.flatMap_right cycleArcs)).trans hB
    rw [weave_is_treeMate] at hA
    change ((cycleArcs (D.word v) ++ faceArcs W).map
      (mapSource (treeMate (ribbons (unstar es G v))))).Perm
      (cycleArcs (D.word v) ++ faceArcs (cover::rest)) at hA
    rw [List.map_append,mapSource_center v D es _ rfl] at hA
    exact (List.perm_append_left_iff _).mp hA
  have activeRest (f : List (DType E)) (hf : f∈rest) (d : DType E) (hd : d∈f) :
      active (G:=G) v d := by
    have hD : d∈rest.flatten := List.mem_flatten.mpr ⟨f,hf,hd⟩
    intro hI
    rcases (incident_iff_star_slots D v d).mp hI with h|h
    · exact hY d (List.mem_append_right _ hD) h
    · have hcover := hCovers (flip d) h
      rw [flip_twice] at hcover
      have hh := (List.nodup_append.mp hN).2.1
      exact (List.nodup_append.mp hh).2.2 _ hcover _ hD rfl
  have liveC (a : DType E) (ha : a∈D.word v) :
      ∃ q∈cover, active (G:=G) v q ∧ dartVertex G q=dartVertex G (flip a) :=
    cover_live_for_slot v D es hC hV cover rest hN hB (flip a) (hCovers a ha)
      (((D.contents v a).mp ha) ▸ flip_owner_ne hG a)
  have hSafeW : Safe (ghosts v D) W := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (hWP.mem_iff.mpr (List.mem_cons_of_mem _ hf))
    have hne : x≠v := by
      intro he
      subst x
      obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (D.nonempty v)
      exact hX d (List.mem_flatten.mpr ⟨_,hf,hd⟩) hd
    obtain ⟨d,hd,hAct⟩ := wordLive v D hC hV x hne
    exact ⟨d,hd,(active_iff_avoid_ghost v D (hX d (List.mem_flatten.mpr ⟨_,hf,hd⟩))).mp hAct⟩
  have hSafeF : Safe (ghosts v D) (cover::rest) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (D.nonempty v)
      obtain ⟨d,hd,hAct,_⟩ := liveC a ha
      exact ⟨d,hd,(active_iff_avoid_ghost v D (hY d (List.mem_append_left _ hd))).mp hAct⟩
    · obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (hFNE f (hRest f hf))
      exact ⟨d,hd,(active_iff_avoid_ghost v D
        (hY d (List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,hd⟩)))).mp (activeRest f hf d hd)⟩
  have hMate := treeMate_involutive (DartRotation.ribbons_nodup_darts (unstar es G v) (List.filter_sublist.nodup hEs))
  have hs : ∀ x∈ghosts v D,∀ a,treeMate (ribbons (unstar es G v)) a=x ↔ a=x := by
    intro x hx a
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    have hBad : ¬active (G:=G) v (flip b) := by
      intro h
      exact h ((incident_iff_star_slots D v (flip b)).mpr (Or.inr (by simpa only [flip_twice] using hb)))
    have hh := unstar_fixed v es hBad
    exact ⟨fun h => hMate.injective (h.trans hh.symm),fun h => h ▸ hh⟩
  have hRel := cutAll_relation (ghosts v D) (treeMate (ribbons (unstar es G v))) hs W (cover::rest)
    (List.nodup_append.mp hWN).2.1 (List.nodup_append.mp hN).2.1 hSafeW hSafeF hArc
  rw [filtered_book_of_cut v D W hX,filtered_book_of_cut v D (cover::rest) hY] at hRel
  refine ⟨W,cover,rest,hWP,?_,liveBook_nodup v (cover::rest) (List.nodup_append.mp hN).2.1,?_,hL,?_⟩
  · rw [weave_is_treeMate]
    exact hRel
  · rw [← filtered_book_of_cut v D (cover::rest) hY]
    exact cutAll_nonempty_word hSafeF
  · intro a ha
    obtain ⟨d,hd,hAct,hV⟩ := liveC a ha
    exact ⟨d,(liveWord_mem v cover d).mpr ⟨hd,hAct⟩,hV⟩

#print axioms live_cover

end
end Kuratowski.Rotation.PoleDeletion

