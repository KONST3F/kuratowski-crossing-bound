import Kuratowski.CellPatch

/-! Crop each folded spoke at a vertex-dependent radius. For a marked
crossing vertex use its isolated patch scale; for an ordinary vertex use
scale zero. Arcs are again actual continuous piecewise-linear arcs. -/
namespace Kuratowski.BoundaryCodes.Matching.Placed

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} {M : Matching n} (C : M.Placed)

def cropRadius (ε r : ℝ) : ℝ := ε+(1-ε)*r

theorem cropRadius_bounds {ε r : ℝ} (hε : 0≤ε) (hε' : ε≤1) (hr : 0≤r) (hr' : r≤1) :
    0≤cropRadius ε r ∧ cropRadius ε r≤1 := by
  have H := mul_nonneg (sub_nonneg.mpr hε') hr
  have H' := mul_nonneg (sub_nonneg.mpr hε') (sub_nonneg.mpr hr')
  unfold cropRadius
  constructor <;> linarith only [H,H',hε]

theorem cropRadius_eq_one {ε r : ℝ} (hε : ε<1) : cropRadius ε r=1 ↔ r=1 := by
  unfold cropRadius
  constructor
  · intro h
    have H : (1-ε)*(r-1)=0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (sub_pos.mpr hε).ne')
  · rintro rfl
    ring

theorem cropRadius_eq_zero {ε r : ℝ} (hε : 0≤ε) (hε' : ε<1) (hr : 0≤r) :
    cropRadius ε r=0 ↔ ε=0 ∧ r=0 := by
  unfold cropRadius
  constructor
  · intro h
    have H := mul_nonneg (sub_nonneg.mpr hε'.le) hr
    have he : ε=0 := by linarith only [H,h,hε]
    rw [he] at h
    exact ⟨he,by simpa using h⟩
  · rintro ⟨rfl,rfl⟩
    simp

structure Clipping (_C : M.Placed) where
  level : Fin n→ℝ
  level_nonneg : ∀ i, 0≤level i
  level_lt_one : ∀ i, level i<1
  same : ∀ i j, M.sign i=M.sign j → level i=level j

namespace Clipping
variable {C} (L : C.Clipping)

def start (i : Fin n) : Plane := affine (L.level i) (C.center i) (M.terminal i)

def startFolded (i : Fin n) : Plane := C.foldPoint (L.start i)

theorem start_ne_terminal (i : Fin n) : L.start i≠M.terminal i := by
  intro h
  have he : affine 1 (C.center i) (M.terminal i)=M.terminal i := by simp [affine]
  have H := affine_parameter_injective (C.center_not_terminal i i) (h.trans he.symm)
  exact (L.level_lt_one i).ne H

private def rawOut (i : Fin n) : Arc := affineArc (L.start i) (M.terminal i) (L.start_ne_terminal i)

private def rawIn (i : Fin n) : Arc := affineArc (M.terminal i) (L.start i) (L.start_ne_terminal i).symm

theorem rawOut_sample (i : Fin n) (t : UnitInterval) :
    (L.rawOut i).point t=affine (cropRadius (L.level i) t.val) (C.center i) (M.terminal i) := by
  change affine t (L.start i) (M.terminal i)=_
  apply Prod.ext <;> (simp only [start,affine,cropRadius]; ring)

theorem rawIn_sample (i : Fin n) (t : UnitInterval) :
    (L.rawIn i).point t=affine (cropRadius (L.level i) (1-t.val)) (C.center i) (M.terminal i) := by
  change affine t (M.terminal i) (L.start i)=_
  apply Prod.ext <;> (simp only [start,affine,cropRadius]; ring)

private theorem crop_out_window (i : Fin n) : WithinWindow (hullSize n) (L.rawOut i) := by
  intro t
  rw [L.rawOut_sample]
  have H := cropRadius_bounds (L.level_nonneg i) (L.level_lt_one i).le t.property.1 t.property.2
  exact C.affine_window i H.1 H.2

private theorem crop_in_window (i : Fin n) : WithinWindow (hullSize n) (L.rawIn i) := by
  intro t
  rw [L.rawIn_sample]
  have H := cropRadius_bounds (L.level_nonneg i) (L.level_lt_one i).le
    (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)
  exact C.affine_window i H.1 H.2

def outward (i : Fin n) : Arc :=
  Fold.arc (L.rawOut i) (hullSize n) (by unfold hullSize; omega) (L.crop_out_window i)

def inward (i : Fin n) : Arc :=
  Fold.arc (L.rawIn i) (hullSize n) (by unfold hullSize; omega) (L.crop_in_window i)

theorem outward_sample (i : Fin n) (t : UnitInterval) :
    (L.outward i).point t=C.foldPoint (affine (cropRadius (L.level i) t.val)
      (C.center i) (M.terminal i)) := congrArg C.foldPoint (L.rawOut_sample i t)

theorem inward_sample (i : Fin n) (t : UnitInterval) :
    (L.inward i).point t=C.foldPoint (affine (cropRadius (L.level i) (1-t.val))
      (C.center i) (M.terminal i)) := congrArg C.foldPoint (L.rawIn_sample i t)

@[simp] theorem outward_start (i : Fin n) : (L.outward i).point zeroT=L.startFolded i := by
  rw [L.outward_sample]
  simp [zeroT,cropRadius,startFolded,start]
@[simp] theorem outward_end (i : Fin n) : (L.outward i).point oneT=C.portFold i := by
  rw [L.outward_sample]
  simp [oneT,cropRadius,affine,Placed.portFold]
@[simp] theorem inward_start (i : Fin n) : (L.inward i).point zeroT=C.portFold i := by
  rw [L.inward_sample]
  simp [zeroT,cropRadius,affine,Placed.portFold]
@[simp] theorem inward_end (i : Fin n) : (L.inward i).point oneT=L.startFolded i := by
  rw [L.inward_sample]
  simp [oneT,cropRadius,startFolded,start]

theorem outward_old (i : Fin n) (t : UnitInterval) :
    ∃ s : UnitInterval, (C.outwardFolded i).point s=(L.outward i).point t ∧
      (s=oneT ↔ t=oneT) ∧ (s=zeroT ↔ L.level i=0 ∧ t=zeroT) := by
  have H := cropRadius_bounds (L.level_nonneg i) (L.level_lt_one i).le t.property.1 t.property.2
  let s : UnitInterval := ⟨cropRadius (L.level i) t.val,H⟩
  refine ⟨s, (C.outwardFolded_point i s).trans (L.outward_sample i t).symm,?_⟩
  constructor
  · constructor
    · intro he
      exact Subtype.ext ((cropRadius_eq_one (L.level_lt_one i)).mp (congrArg Subtype.val he))
    · intro he
      exact Subtype.ext ((cropRadius_eq_one (L.level_lt_one i)).mpr (congrArg Subtype.val he))
  · constructor
    · intro he
      have hh := (cropRadius_eq_zero (L.level_nonneg i) (L.level_lt_one i) t.property.1).mp
        (congrArg Subtype.val he)
      exact ⟨hh.1,Subtype.ext hh.2⟩
    · rintro ⟨he,ht⟩
      exact Subtype.ext ((cropRadius_eq_zero (L.level_nonneg i) (L.level_lt_one i) t.property.1).mpr
        ⟨he,congrArg Subtype.val ht⟩)

theorem inward_old (i : Fin n) (t : UnitInterval) :
    ∃ s : UnitInterval, (C.inwardFolded i).point s=(L.inward i).point t ∧
      (s=zeroT ↔ t=zeroT) ∧ (s=oneT ↔ L.level i=0 ∧ t=oneT) := by
  have H := cropRadius_bounds (L.level_nonneg i) (L.level_lt_one i).le
    (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)
  let s : UnitInterval := ⟨1-cropRadius (L.level i) (1-t.val),
    sub_nonneg.mpr H.2,sub_le_self _ H.1⟩
  have hS : 1-s.val=cropRadius (L.level i) (1-t.val) := by dsimp [s]; ring
  refine ⟨s, ?_,?_⟩
  · rw [C.inwardFolded_point,L.inward_sample]
    exact congrArg C.foldPoint (by rw [hS])
  constructor
  · constructor
    · intro he
      have hR : cropRadius (L.level i) (1-t.val)=1 := by
        have h := congrArg Subtype.val he
        change 1-cropRadius (L.level i) (1-t.val)=0 at h
        linarith only [h]
      have hT := (cropRadius_eq_one (L.level_lt_one i)).mp hR
      exact Subtype.ext (by change t.val=0; linarith only [hT])
    · intro he
      subst t
      apply Subtype.ext
      change 1-cropRadius (L.level i) (1-0)=0
      rw [sub_zero,(cropRadius_eq_one (L.level_lt_one i)).mpr rfl,sub_self]
  · constructor
    · intro he
      have hR : cropRadius (L.level i) (1-t.val)=0 := by
        have h := congrArg Subtype.val he
        change 1-cropRadius (L.level i) (1-t.val)=1 at h
        linarith only [h]
      have H' := (cropRadius_eq_zero (L.level_nonneg i) (L.level_lt_one i)
        (sub_nonneg.mpr t.property.2)).mp hR
      exact ⟨H'.1,Subtype.ext (by change t.val=1; linarith only [H'.2])⟩
    · rintro ⟨hε,rfl⟩
      apply Subtype.ext
      change 1-cropRadius (L.level i) (1-1)=1
      rw [hε,sub_self]
      simp [cropRadius]

theorem start_same_patch {i j : Fin n} (P : C.Patch i) (h : M.sign j=M.sign i) (he : L.level j=P.scale) :
    L.startFolded j=P.localPort j := by simp [startFolded,start,Patch.localPort,Patch.localPoint,he,
      C.coherent j i h]

theorem prep_outside_patch {i j : Fin n} (P : C.Patch i) (h : M.sign j=M.sign i)
    (he : L.level j=P.scale) (t : UnitInterval) (ht : t≠zeroT) :
    ¬ P.inside ((L.outward j).point t) := by
  rw [L.outward_sample]
  refine P.exit_after_scale h ?_
  have h0 : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  rw [he,cropRadius]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr P.small) h0)

theorem prep_inward_outside_patch {i j : Fin n} (P : C.Patch i) (h : M.sign j=M.sign i)
    (he : L.level j=P.scale) (t : UnitInterval) (ht : t≠oneT) :
    ¬ P.inside ((L.inward j).point t) := by
  rw [L.inward_sample]
  refine P.exit_after_scale h ?_
  have h0 : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
  rw [he,cropRadius]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr P.small) (sub_pos.mpr h0))

end Clipping
end
end Kuratowski.BoundaryCodes.Matching.Placed

#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Clipping.outward
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Clipping.outward_old
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Clipping.inward_old
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Clipping.prep_outside_patch

