import Kuratowski.CellCrop
import Kuratowski.PlanarFromCells

/-! Crop only the endpoint spokes of each realized wire; retain the
middle route and all existing joins exactly. Old geometry separates
cropped wire interiors, and every patch excludes them. -/
namespace Kuratowski.BoundaryCodes.Matching.Placed.Clipping

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} {M : Matching n} {C : M.Placed} (L : C.Clipping)

theorem tree_crop_join (p : M.Chord) :
    (L.outward p.val).point oneT=(L.inward (M.mate p.val)).point zeroT := by
  simp only [L.outward_end,L.inward_start,Placed.portFold,M.terminal_small,M.terminal_large]

theorem tree_crop_only (p : M.Chord) :
    (L.outward p.val).OnlyJoin (L.inward (M.mate p.val)) := by
  intro s t h
  obtain ⟨a,ha,ha1,_⟩ := L.outward_old p.val s
  obtain ⟨b,hb,hb0,_⟩ := L.inward_old (M.mate p.val) t
  obtain ⟨he,hf⟩ := C.tree_only p a b (ha.trans (h.trans hb.symm))
  exact ⟨ha1.mp he,hb0.mp hf⟩

def treeCropped (p : M.Chord) : Arc :=
  Arc.concatSeparated _ _ (L.tree_crop_join p) (L.tree_crop_only p)

@[simp] theorem treeCropped_start (p : M.Chord) : (L.treeCropped p).point zeroT=L.startFolded p.val := by
  simp [treeCropped]
@[simp] theorem treeCropped_end (p : M.Chord) : (L.treeCropped p).point oneT=L.startFolded (M.mate p.val) := by
  simp [treeCropped]

theorem treeCropped_interior (p : M.Chord) (X : Plane) :
    (L.treeCropped p).interiorContains X ↔
      (L.outward p.val).interiorContains X ∨ X=C.foldPoint (M.joinPort p) ∨
      (L.inward (M.mate p.val)).interiorContains X := by
  simp only [treeCropped,Arc.concatSeparated_interior,L.outward_end,Placed.portFold,M.terminal_small]

variable {i j : Fin n}

theorem cap_left_crop_join (h : i<j) (hi : M.mate i=i) :
    (L.outward i).point oneT=(Placed.cap h).point zeroT := by
  rw [L.outward_end,Placed.cap_start,C.live_port_fixed hi]

theorem cap_right_crop_join (h : i<j) (hj : M.mate j=j) :
    (Placed.cap h).point oneT=(L.inward j).point zeroT := by
  rw [L.inward_start,Placed.cap_end,C.live_port_fixed hj]

theorem cap_left_crop_only (h : i<j) (hi : M.mate i=i) :
    (L.outward i).OnlyJoin (Placed.cap h) := by
  intro s t he
  obtain ⟨a,ha,ha1,_⟩ := L.outward_old i s
  have H := C.cap_left_only h hi a t (ha.trans he)
  exact ⟨ha1.mp H.1,H.2⟩

theorem cap_right_crop_only (h : i<j) (hj : M.mate j=j) :
    (Placed.cap h).OnlyJoin (L.inward j) := by
  intro s t he
  obtain ⟨b,hb,hb0,_⟩ := L.inward_old j t
  have H := C.cap_right_only h hj s b (he.trans hb.symm)
  exact ⟨H.1,hb0.mp H.2⟩

def residualCroppedLeft (h : i<j) (hi : M.mate i=i) : Arc :=
  Arc.concatSeparated _ _ (L.cap_left_crop_join h hi) (L.cap_left_crop_only h hi)

@[simp] theorem residualCroppedLeft_last (h : i<j) (hi : M.mate i=i) :
    (L.residualCroppedLeft h hi).point oneT=(Placed.cap h).point oneT := by
  simp [residualCroppedLeft]

theorem residualCrop_right_join (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j) :
    (L.residualCroppedLeft h hi).point oneT=(L.inward j).point zeroT :=
  (L.residualCroppedLeft_last h hi).trans (L.cap_right_crop_join h hj)

theorem residualCrop_right_only (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : (L.residualCroppedLeft h hi).OnlyJoin (L.inward j) := by
  intro s t he
  obtain ⟨b,hb,hb0,_⟩ := L.inward_old j t
  rcases (Arc.concatSeparated_trace _ _ (L.cap_left_crop_join h hi) (L.cap_left_crop_only h hi) _).mp
    ⟨s,he⟩ with (⟨a,ha⟩|⟨a,ha⟩)
  · obtain ⟨a',ha',_,_⟩ := L.outward_old i a
    exact (C.distinct_live_spokes_disjoint (ne_of_lt h) hi hs a' b (ha'.trans (ha.trans hb.symm))).elim
  · have H := C.cap_right_only h hj a b (ha.trans hb.symm)
    have ht := hb0.mp H.2
    have H := (ht ▸ he).trans (L.residualCrop_right_join h hi hj).symm
    exact ⟨Arc.gluedPoint_injective _ _ (L.cap_left_crop_join h hi) (L.cap_left_crop_only h hi) H,ht⟩

def residualCropped (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : Arc :=
  Arc.concatSeparated _ _ (L.residualCrop_right_join h hi hj) (L.residualCrop_right_only h hi hj hs)

@[simp] theorem residualCropped_first (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) :
    (L.residualCropped h hi hj hs).point zeroT=L.startFolded i := by
  simp [residualCropped,residualCroppedLeft]

@[simp] theorem residualCropped_last (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) :
    (L.residualCropped h hi hj hs).point oneT=L.startFolded j := by
  simp [residualCropped]

set_option maxHeartbeats 2000000 in
theorem residualCropped_interior (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) (X : Plane) :
    (L.residualCropped h hi hj hs).interiorContains X ↔
      (L.outward i).interiorContains X ∨ X=port i ∨ (Placed.cap h).interiorContains X ∨
      X=port j ∨ (L.inward j).interiorContains X := by
  unfold residualCropped
  rw [Arc.concatSeparated_interior,L.residualCroppedLeft_last,Placed.cap_end]
  unfold residualCroppedLeft
  rw [Arc.concatSeparated_interior,L.outward_end,C.live_port_fixed hi]
  tauto

end
end Kuratowski.BoundaryCodes.Matching.Placed.Clipping

namespace Kuratowski.BoundaryCodes.Matching.WireRecipe

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} {M : Matching n} {C : M.Placed} (L : C.Clipping)

def croppedArc : M.WireRecipe→Arc
  | .tree p => L.treeCropped p
  | .residual _ _ ho hi hj hs => L.residualCropped ho hi hj hs

theorem cropped_start (e : M.WireRecipe) : (croppedArc L e).point zeroT=L.startFolded e.first := by
  cases e <;> simp [croppedArc,first]
theorem cropped_end (e : M.WireRecipe) : (croppedArc L e).point oneT=L.startFolded e.last := by
  cases e <;> simp [croppedArc,last]

private theorem left_stem_inside_old {i : Fin n} {X : Plane} (h : (L.outward i).interiorContains X) :
    (C.outwardFolded i).interiorContains X := by
  obtain ⟨t,h0,h1,he⟩ := h
  obtain ⟨s,hs,hs1,hs0⟩ := L.outward_old i t
  refine ⟨s,lt_of_le_of_ne s.property.1 (fun h => h0.ne ((hs0.mp h.symm).2.symm)),
    lt_of_le_of_ne s.property.2 (fun h => h1.ne (hs1.mp h)),hs.trans he⟩

private theorem right_stem_inside_old {i : Fin n} {X : Plane} (h : (L.inward i).interiorContains X) :
    (C.inwardFolded i).interiorContains X := by
  obtain ⟨t,h0,h1,he⟩ := h
  obtain ⟨s,hs,hs0,hs1⟩ := L.inward_old i t
  refine ⟨s,lt_of_le_of_ne s.property.1 (fun h => h0.ne ((hs0.mp h.symm).symm)),
    lt_of_le_of_ne s.property.2 (fun h => h1.ne ((hs1.mp h).2)),hs.trans he⟩

theorem cropped_interior_subset (e : M.WireRecipe) {X : Plane} :
    (croppedArc L e).interiorContains X → (e.arc C).interiorContains X := by
  intro h
  cases e with
  | tree p =>
    change (L.treeCropped p).interiorContains X at h
    apply (C.treeArc_interior p X).mpr
    rcases (L.treeCropped_interior p X).mp h with (h|h|h)
    · exact Or.inl (left_stem_inside_old L h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (right_stem_inside_old L h))
  | residual i j hI hL hR hS =>
    change (L.residualCropped hI hL hR hS).interiorContains X at h
    apply (C.residualArc_interior hI hL hR hS X).mpr
    rcases (L.residualCropped_interior hI hL hR hS X).mp h with (h|h|h|h|h)
    · exact Or.inl (left_stem_inside_old L h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (right_stem_inside_old L h))))

theorem cropped_interior_by_components (e : M.WireRecipe) {X : Plane}
    (h : (croppedArc L e).interiorContains X) :
    ∃ (j : Fin n), e.HasSlot j ∧
      ((L.outward j).interiorContains X ∨ X=C.portFold j ∨ (L.inward j).interiorContains X)
      ∨ e.Cap X := by
  -- In the cap case any endpoint slot may witness the outer existential.
  cases e with
  | tree p =>
    have H := (L.treeCropped_interior p X).mp h
    rcases H with (h|h|h)
    · exact ⟨p.val,Or.inl ⟨Or.inl rfl,Or.inl h⟩⟩
    · exact ⟨p.val,Or.inl ⟨Or.inl rfl,Or.inr (Or.inl
        (h.trans (congrArg C.foldPoint (M.terminal_small p)).symm))⟩⟩
    · exact ⟨M.mate p.val,Or.inl ⟨Or.inr rfl,Or.inr (Or.inr h)⟩⟩
  | residual i j ho hi hj hs =>
    have H := (L.residualCropped_interior ho hi hj hs X).mp h
    rcases H with (h|h|h|h|h)
    · exact ⟨i,Or.inl ⟨Or.inl rfl,Or.inl h⟩⟩
    · exact ⟨i,Or.inl ⟨Or.inl rfl,Or.inr (Or.inl (h.trans (C.live_port_fixed hi).symm))⟩⟩
    · exact ⟨i,Or.inr h⟩
    · exact ⟨j,Or.inl ⟨Or.inr rfl,Or.inr (Or.inl (h.trans (C.live_port_fixed hj).symm))⟩⟩
    · exact ⟨j,Or.inl ⟨Or.inr rfl,Or.inr (Or.inr h)⟩⟩

/-- A trimmed wire has no interior point in any chosen owner patch. The
only possible contacts with its endpoint patches are its new endpoints. -/
theorem cropped_wire_avoids_patch (e : M.WireRecipe) {k : Fin n} (P : C.Patch k)
    (hs : ∀ j, e.HasSlot j → M.sign j=M.sign k → L.level j=P.scale)
    {X : Plane} (h : (croppedArc L e).interiorContains X) : ¬ P.inside X := by
  rintro hX
  rcases cropped_interior_by_components L e h with ⟨j,⟨hj,h⟩|h⟩
  · have H {r : ℝ} (h0 : 0≤r) (h1 : r≤1) (hr : L.level j<r)
        (he : C.foldPoint (affine r (C.center j) (M.terminal j))=X) : False := by
      by_cases h : M.sign j=M.sign k
      · exact P.exit_after_scale h (hs j hj h ▸ hr) (he.symm ▸ hX)
      · exact P.foreign_spoke_outside (Ne.symm h) h0 h1 (he.symm ▸ hX)
    rcases h with (⟨t,h0,h1,he⟩|he|⟨t,h0,h1,he⟩)
    · rw [L.outward_sample] at he
      have hh := Placed.cropRadius_bounds (L.level_nonneg j) (L.level_lt_one j).le t.property.1 t.property.2
      exact H hh.1 hh.2 (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (L.level_lt_one j)) h0)) he
    · have hA : C.foldPoint (affine 1 (C.center j) (M.terminal j))=X := by
        simpa [affine,Placed.portFold] using he.symm
      exact H (by norm_num) (by norm_num) (L.level_lt_one j) hA
    · rw [L.inward_sample] at he
      have hh := Placed.cropRadius_bounds (L.level_nonneg j) (L.level_lt_one j).le
        (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)
      exact H hh.1 hh.2 (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (L.level_lt_one j))
        (sub_pos.mpr h1))) he
  · exact (lt_asymm (e.cap_above h)) (P.inside_below hX)

end
end Kuratowski.BoundaryCodes.Matching.WireRecipe

#print axioms Kuratowski.BoundaryCodes.Matching.WireRecipe.croppedArc
#print axioms Kuratowski.BoundaryCodes.Matching.WireRecipe.cropped_interior_subset
#print axioms Kuratowski.BoundaryCodes.Matching.WireRecipe.cropped_wire_avoids_patch

