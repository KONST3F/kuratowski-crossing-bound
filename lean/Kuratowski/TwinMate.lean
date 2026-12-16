import Kuratowski.TwinDarts

/-! The two ends of each old ribbon are doubled in opposite orders;
internal links are a second, disjoint partial matching. -/
namespace Kuratowski.Twin
open Rotation Slot
open scoped Classical
noncomputable section

variable {α : Type} {δ : Flags α} {O : FaceBook α} {P : List (Plate α)} {R : List (α×α)}

theorem chord_left {x y : α} (h : hasChord R x y) : x∈pairedDarts R :=
  paired_iff.mpr ⟨_,h⟩

theorem cable_pair {x y : α} (sync : ∀ p∈R,δ.on p.2=δ.on p.1) (h : hasChord R x y) :
    hasChord (upPairs δ P R) (lastSlot δ x) (front y) := by
  have hh (p : α×α) (hp : p∈R) :
      hasChord (upPairs δ P R) (lastSlot δ p.1) (front p.2) ∧
      hasChord (upPairs δ P R) (lastSlot δ p.2) (front p.1) := by
    have H := sync _ hp
    cases hm : δ.on p.1
    · rw [lastSlot,lastSlot,H,hm]
      have hp' : (front p.1,front p.2)∈upPairs δ P R := List.mem_append_left _
        (List.mem_flatMap.mpr ⟨p,hp,by simp [hm]⟩)
      exact ⟨Or.inl hp',Or.inr hp'⟩
    · rw [lastSlot,lastSlot,H,hm]
      exact ⟨Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp [hm]⟩)),
        Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp [hm]⟩))⟩
  rcases h with h|h
  · exact (hh _ h).1
  · exact (hh _ h).2

theorem bar_link {x y : α} (h : hasChord (bars δ P) x y) :
    hasChord (upPairs δ P R) (link x) (link y) := by
  rcases h with h|h
  · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem plate_link {t : Plate α} (ht : t∈P) (hd : δ.on t.x=true) :
    (t.x,t.z)∈bars δ P := List.mem_flatMap.mpr ⟨_,ht,by simp [Plate.ports,hd]⟩

theorem paired_in {L : List α} (h : admissiblePairs L R) {x : α} (hx : x∈pairedDarts R) : x∈L := by
  obtain ⟨y,h|h⟩ := paired_iff.mp hx
  · exact (‹admissiblePairs L R› _ h).1
  · exact (‹admissiblePairs L R› _ h).2.1

theorem paired_neq (hn : (pairedDarts R).Nodup) {x y : α} (h : (x,y)∈R) : x≠y := by
  have hd := (List.nodup_flatMap.mp hn).1 _ h
  exact (List.nodup_cons.mp hd).1 ∘ (fun he => List.mem_singleton.mpr he)

theorem selected_flat (sync : ∀ p∈R,δ.on p.2=δ.on p.1) :
    pairedDarts (selected δ R)=(pairedDarts R).filter δ.on := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    have hh := sync _ List.mem_cons_self
    specialize ih (fun q h => sync _ (List.mem_cons_of_mem _ h))
    cases h : δ.on p.1 <;> simp [selected,pairedDarts,hh,h] at ih ⊢ <;> exact ih

variable [DecidableEq α]

theorem Layout.admissible (H : Layout δ O P R) :
    admissiblePairs (upRows δ O P).flatten (upPairs δ P R) := by
  have part (d : Slot α) (h : d∈pairedDarts (upPairs δ P R)) : d∈(upRows δ O P).flatten := by
    apply H.flatten.mem_iff.mpr
    rcases List.mem_append.mp (H.ribbon_flat.mem_iff.mp h) with h|h
    · obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨_,paired_in H.surface.valid hx,
        List.mem_append_left _ (List.mem_append_left _ he)⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨hm,h1,h2⟩ := (H.bar_mem x).mp hx
      exact List.mem_flatMap.mpr ⟨_,hm,by simp [slab,h1,h2]⟩
  rintro ⟨x,y⟩ hp
  exact ⟨part x (paired_iff.mpr ⟨_,Or.inl hp⟩),part y (paired_iff.mpr ⟨_,Or.inr hp⟩),
    paired_neq H.ribbon_nd hp⟩

theorem Layout.active (H : Layout δ O P R) :
    (pairedDarts (selected δ R)).Perm ((rows O P).flatten.filter δ.on) := by
  rw [selected_flat H.sync]
  apply nodup_perm_same_members _ _ (H.surface.unique.filter _) (H.surface.nd.filter _)
  intro x
  rw [List.mem_filter,List.mem_filter]
  exact ⟨fun h => ⟨paired_in H.surface.valid h.1,h.2⟩,fun h => ⟨H.covered _ h.1 h.2,h.2⟩⟩

theorem Layout.cable (H : Layout δ O P R) {x y : α} (h : hasChord R x y) :
    hasChord (upPairs δ P R) (lastSlot δ x) (front y) := cable_pair H.sync h

theorem Layout.last_mate (H : Layout δ O P R) {d : α} (hd : d∈(rows O P).flatten) :
    treeMate (upPairs δ P R) (lastSlot δ d) = front (treeMate R d) := by
  by_cases h : d∈pairedDarts R
  · obtain ⟨e,he⟩ := paired_iff.mp h
    rw [treeMate_of_chord H.surface.unique he]
    exact treeMate_of_chord H.ribbon_nd (H.cable he)
  · have hδ : δ.on d=false := Bool.eq_false_iff.mpr (fun hm => h (H.covered _ hd hm))
    rw [treeMate_fixed h,lastSlot,ite_eq_right (by simp [hδ] : ¬δ.on d=true)]
    apply treeMate_fixed
    intro hm
    rcases List.mem_append.mp (H.ribbon_flat.mem_iff.mp hm) with hm|hm
    · obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hm
      exact h ((show d=x from first_base hb).symm ▸ hx)
    · simp at hm

theorem Layout.front_mate (H : Layout δ O P R) {d : α} (hd : d∈(rows O P).flatten) :
    treeMate (upPairs δ P R) (front d) = lastSlot δ (treeMate R d) := by
  have hh := H.last_mate (treeMate_mem H.surface.unique H.surface.valid hd)
  rw [treeMate_involutive H.surface.unique d] at hh
  exact (congrArg (treeMate (upPairs δ P R)) hh).symm.trans (treeMate_involutive H.ribbon_nd _)

theorem Layout.gap_fixed (H : Layout δ O P R) (d : α) :
    treeMate (upPairs δ P R) (gap d)=gap d := by
  apply treeMate_fixed
  intro hm
  rcases List.mem_append.mp (H.ribbon_flat.mem_iff.mp hm) with hm|hm
  · obtain ⟨x,_,hb⟩ := List.mem_flatMap.mp hm
    cases hh : δ.on x <;> simp [firstPair,hh] at hb
  · simp at hm

theorem Layout.link_mate (H : Layout δ O P R) {d : α} (hd : d∈pairedDarts (bars δ P)) :
    treeMate (upPairs δ P R) (link d) = link (treeMate (bars δ P) d) := by
  obtain ⟨q,hq⟩ := paired_iff.mp hd
  rw [treeMate_of_chord H.barsND hq]
  exact treeMate_of_chord H.ribbon_nd (bar_link hq)

#print axioms Layout.last_mate
end
end Kuratowski.Twin
