import Kuratowski.PLDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact affine-segment intersection tests used for rational polygonal
drawing certificates. These are geometric, not just ledger computations. -/
namespace Kuratowski.PL.Segment
open Kuratowski.PL
noncomputable section

def common (a b c d x : Plane) : Prop :=
  ∃ r s : ℝ, 0≤r ∧ r≤1 ∧ 0≤s ∧ s≤1 ∧ affine r a b=x ∧ affine s c d=x

def denom (a b c d : Plane) : ℝ := det (displacement a b) (displacement c d)

def numeratorLeft (a c d : Plane) : ℝ := det (displacement a c) (displacement c d)

def numeratorRight (a b c : Plane) : ℝ := det (displacement a c) (displacement a b)

private theorem eq_coordinates {a b c d : Plane} {r s : ℝ} (h : affine r a b=affine s c d) :
    r*(b.1-a.1)-s*(d.1-c.1)=c.1-a.1 ∧ r*(b.2-a.2)-s*(d.2-c.2)=c.2-a.2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [affine] at h1
  simp only [affine] at h2
  constructor <;> linarith only [h1,h2]

theorem necessary {a b c d : Plane} {r s : ℝ} (h : affine r a b=affine s c d) :
    numeratorLeft a c d=r*denom a b c d ∧ numeratorRight a b c=s*denom a b c d := by
  obtain ⟨h1,h2⟩ := eq_coordinates h
  unfold numeratorLeft numeratorRight denom det displacement
  dsimp only
  constructor <;> rw [← h1,← h2] <;> ring

def leftParameter (a b c d : Plane) : ℝ := numeratorLeft a c d / denom a b c d
def rightParameter (a b c d : Plane) : ℝ := numeratorRight a b c / denom a b c d

theorem affine_meeting {a b c d : Plane} (h : denom a b c d ≠ 0) :
    affine (leftParameter a b c d) a b = affine (rightParameter a b c d) c d := by
  unfold leftParameter rightParameter
  apply Prod.ext
  · simp only [affine]
    field_simp [h]
    unfold denom numeratorLeft numeratorRight det displacement
    dsimp only
    ring
  · simp only [affine]
    field_simp [h]
    unfold denom numeratorLeft numeratorRight det displacement
    dsimp only
    ring

/-- A nonparallel pair has exactly one intersection of the supporting
lines, and the closed segments meet iff both calculated parameters
belong to [0,1]. Any selected point has the exact coordinate shown. -/
theorem common_iff_nondegenerate {a b c d x : Plane} (h : denom a b c d≠0) :
    common a b c d x ↔
      0≤leftParameter a b c d ∧ leftParameter a b c d≤1 ∧
      0≤rightParameter a b c d ∧ rightParameter a b c d≤1 ∧
      x=affine (leftParameter a b c d) a b := by
  constructor
  · rintro ⟨r,s,hr,hr',hs,hs',hx,hy⟩
    obtain ⟨hl,hh⟩ := necessary (hx.trans hy.symm)
    have hR : leftParameter a b c d=r := (div_eq_iff h).mpr hl
    have hS : rightParameter a b c d=s := (div_eq_iff h).mpr hh
    simpa only [hR,hS] using (show 0≤r ∧ r≤1 ∧ 0≤s ∧ s≤1 ∧ x=affine r a b
      from ⟨hr,hr',hs,hs',hx.symm⟩)
  · rintro ⟨hr,hr',hs,hs',rfl⟩
    exact ⟨_,_,hr,hr',hs,hs',rfl,(affine_meeting h).symm⟩

theorem no_meeting_of_parallel {a b c d : Plane} (h : denom a b c d=0)
    (hn : numeratorLeft a c d≠0) {x : Plane} : ¬ common a b c d x := by
  rintro ⟨r,s,_,_,_,_,hr,hs⟩
  apply hn
  simpa only [h,mul_zero] using (necessary (hr.trans hs.symm)).1

/-- A projected affine linear cut: in the equality case, an intersection
must be on the indicated supporting coordinate line. -/
theorem projected_boundary {x : Plane} {a b c d : Plane} {k : ℝ}
    (ha : a.1≤k) (hb : b.1≤k) (hc : k≤c.1) (hd : k≤d.1)
    (h : common a b c d x) : x.1=k := by
  obtain ⟨r,s,hr,hr',hs,hs',hx,hy⟩ := h
  have hl := congrArg Prod.fst hx
  have hh := congrArg Prod.fst hy
  simp only [affine] at hl hh
  have hl1 := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ha)
  have hl2 := mul_nonneg hr (sub_nonneg.mpr hb)
  have hh1 := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hc)
  have hh2 := mul_nonneg hs (sub_nonneg.mpr hd)
  linarith only [hl,hh,hl1,hl2,hh1,hh2]

theorem no_meeting_of_projected_gap {x : Plane} {a b c d : Plane} {k l : ℝ}
    (ha : a.1≤k) (hb : b.1≤k) (hc : l≤c.1) (hd : l≤d.1) (hkl : k<l) :
    ¬ common a b c d x := by
  rintro ⟨r,s,hr,hr',hs,hs',hx,hy⟩
  have hl := congrArg Prod.fst hx
  have hh := congrArg Prod.fst hy
  simp only [affine] at hl hh
  have hl1 := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ha)
  have hl2 := mul_nonneg hr (sub_nonneg.mpr hb)
  have hh1 := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hc)
  have hh2 := mul_nonneg hs (sub_nonneg.mpr hd)
  linarith only [hl,hh,hl1,hl2,hh1,hh2,hkl]

end
end Kuratowski.PL.Segment

