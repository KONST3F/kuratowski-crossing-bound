import Kuratowski.TwinArcs

/-! Every selected ribbon contributes one new narrow face, including
when its strand never reaches an original vertex. Exterior faces keep
their cyclic order (with the new unpaired gaps inserted). -/
namespace Kuratowski.Twin
open Rotation Slot
open scoped Classical
noncomputable section

variable {α : Type} {δ : Flags α} {O : FaceBook α} {P : List (Plate α)} {R : List (α×α)}

def innerPart (δ : Flags α) (d : α) : List (Slot α) := if δ.joint d then [link d] else []

def narrow (δ : Flags α) (p : α×α) : List (Slot α) :=
  back p.2 :: (innerPart δ p.1 ++ back p.1 :: innerPart δ p.2)

def exterior (δ : Flags α) (J : α→α) (d : α) : List (Slot α) :=
  if δ.bend (J d) then [gap (J d)] else []

variable [DecidableEq α]

theorem Layout.outer_result (H : Layout δ O P R) {F : FaceBook α}
    (hF : ((faceArcs (rows O P)).map (mapSource (treeMate R))).Perm (faceArcs F)) :
    (((faceArcs (rows O P)).flatMap (outerArcs δ)).map
      (mapSource (treeMate (upPairs δ P R)))).Perm
      (faceArcs (F.map (List.flatMap (fun x => front x::exterior δ (treeMate R) x)))) := by
  rw [spread_book,List.map_flatMap]
  apply List.Perm.trans _ (hF.flatMap_right _)
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  rintro ⟨x,y⟩ h
  obtain ⟨w,hw,ha⟩ := List.mem_flatMap.mp h
  have hx : x∈(rows O P).flatten := List.mem_flatten.mpr ⟨_,hw,(mem_cycleArcs ha).1⟩
  have hI := treeMate_involutive H.surface.unique x
  cases h : δ.bend x <;> simp [outerArcs,exterior,mapSource,hI,h,pathArcs,H.last_mate hx,H.gap_fixed]

theorem Layout.inner_step (H : Layout δ O P R) {x y : α}
    (hc : hasChord R x y) (hx : δ.on x=true) (hy : δ.on y=true) :
    (stripArcs δ (treeMate (bars δ P)) x).map (mapSource (treeMate (upPairs δ P R))) =
      pathArcs (back y) (innerPart δ x) (back x) := by
  have hD := paired_in H.surface.valid (chord_left hc)
  have he := H.front_mate hD
  rw [treeMate_of_chord H.surface.unique hc,lastSlot,ite_eq_left hy] at he
  cases hh : δ.joint x
  · simp [stripArcs,hx,hh,innerPart,pathArcs,mapSource,he]
  · have hm := H.link_mate ((H.bar_mem x).mpr ⟨hD,hx,hh⟩)
    have hr := congrArg (treeMate (upPairs δ P R)) hm
    rw [treeMate_involutive H.ribbon_nd _] at hr
    simp [stripArcs,hx,hh,innerPart,pathArcs,mapSource,he,hr.symm]

theorem Layout.inner_result (H : Layout δ O P R) :
    (((rows O P).flatten.flatMap (stripArcs δ (treeMate (bars δ P)))).map
      (mapSource (treeMate (upPairs δ P R)))).Perm (faceArcs ((selected δ R).map (narrow δ))) := by
  let g := stripArcs δ (treeMate (bars δ P))
  have hf : (rows O P).flatten.flatMap g = ((rows O P).flatten.filter δ.on).flatMap g := by
    generalize (rows O P).flatten = L
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.flatMap_cons,ih]
      cases h : δ.on x
      · simp [g,stripArcs,h]
      · simp [h]
  rw [hf]
  apply ((H.active.symm.flatMap_right g).map _).trans
  rw [pairedDarts,List.flatMap_assoc,List.map_flatMap,faceArcs,List.flatMap_map]
  apply List.Perm.flatMap_left
  rintro ⟨x,y⟩ hp
  obtain ⟨hp,hx⟩ := List.mem_filter.mp hp
  have hy : δ.on y=true := (H.sync _ hp).trans hx
  change δ.on x=true at hx
  change (([x,y].flatMap g).map _).Perm (cycleArcs (narrow δ (x,y)))
  simp only [narrow,cycleArcs,pathArcs_break,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,g,H.inner_step (Or.inl hp) hx hy,H.inner_step (Or.inr hp) hy hx]
  exact .refl _

theorem Layout.result (H : Layout δ O P R) : Surface (upRows δ O P) (upPairs δ P R) := by
  obtain ⟨F,hn,hF,hL⟩ := H.surface.sphere
  refine ⟨H.nodup,H.nonempty,H.words,H.ribbon_nd,H.admissible,H.connected,
    F.map (List.flatMap (fun x => front x::exterior δ (treeMate R) x)) ++
      (selected δ R).map (narrow δ),?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hh|hh
    · exact spread_nonempty _ _ hn _ hh
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hh
      simp [narrow]
  · apply (H.row_arcs.map _).trans
    simp only [List.map_append,faceArcs,List.flatMap_append]
    exact (H.outer_result hF).append H.inner_result
  · rw [List.length_append,List.length_map,List.length_map,up_length,upPairs_length]
    omega

#print axioms Layout.result
end
end Kuratowski.Twin
