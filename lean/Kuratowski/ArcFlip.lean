import ArcConcatenate
import Mathlib.Tactic.FieldSimp

/-! Exact reversal of an actual PL arc, including knot and direction
reindexing. Reorientation does not change all-meeting or crossing cost. -/
namespace Kuratowski.PL.Arc
open Classical
noncomputable section

def flipTime (t : UnitInterval) : UnitInterval :=
  ⟨1-t.val,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩

@[simp] theorem flipTime_zero : flipTime zeroT=oneT := by
  apply Subtype.ext
  norm_num [flipTime,zeroT,oneT]

@[simp] theorem flipTime_one : flipTime oneT=zeroT := by
  apply Subtype.ext
  norm_num [flipTime,zeroT,oneT]

@[simp] theorem flipTime_twice (t : UnitInterval) : flipTime (flipTime t)=t := by
  apply Subtype.ext
  simp [flipTime]

theorem flipTime_inj : Function.Injective flipTime :=
  fun s t h => (flipTime_twice s).symm.trans ((congrArg flipTime h).trans (flipTime_twice t))

theorem flipTime_lt_iff (s t : UnitInterval) : flipTime s<flipTime t ↔ t<s := by
  change (1-s.val<1-t.val ↔ t.val<s.val)
  exact sub_lt_sub_iff_left _

theorem flipTime_le_iff (s t : UnitInterval) : flipTime s≤flipTime t ↔ t≤s := by
  change (1-s.val≤1-t.val ↔ t.val≤s.val)
  exact sub_le_sub_iff_left _

@[simp] theorem affine_flip (a b : Plane) (r : ℝ) :
    affine (1-r) a b = affine r b a := by
  apply Prod.ext <;> (simp only [affine]; ring)

def flipped (A : Arc) : Arc where
  pieces := A.pieces
  positive := A.positive
  knot i := flipTime (A.knot i.rev)
  ordered := fun _ _ h => (flipTime_lt_iff _ _).mpr (A.ordered (Fin.rev_lt_rev.mpr h))
  first := by simp [Fin.rev_zero,A.last]
  last := by simp [Fin.rev_last,A.first]
  point t := A.point (flipTime t)
  continuous := by
    apply A.continuous.comp
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _
  segment_affine := by
    intro i t h0 h1
    let j := i.rev
    let a := A.knot j.castSucc
    let b := A.knot j.succ
    have H0 : flipTime b≤t := by simpa only [Fin.rev_castSucc] using h0
    have H1 : t≤flipTime a := by simpa only [Fin.rev_succ] using h1
    have J0 : a≤flipTime t := by
      exact (flipTime_le_iff _ _).mp ((flipTime_twice t).symm ▸ H1)
    have J1 : flipTime t≤b := by
      exact (flipTime_le_iff _ _).mp ((flipTime_twice t).symm ▸ H0)
    have HAB : a.val<b.val := A.ordered Fin.castSucc_lt_succ
    have he := A.segment_affine j (flipTime t) J0 J1
    simp only [Fin.rev_castSucc,Fin.rev_succ,flipTime_twice]
    change A.point (flipTime t) =
       affine ((t.val-(1-b.val))/((1-a.val)-(1-b.val))) (A.point b) (A.point a)
    rw [he,← affine_flip]
    have HH : b.val-a.val ≠ 0 := (sub_pos.mpr HAB).ne'
    have HI : (1-a.val)-(1-b.val) ≠ 0 := by linarith only [HAB]
    congr 1
    change 1-(1-t.val-a.val)/(b.val-a.val) = (t.val-(1-b.val))/((1-a.val)-(1-b.val))
    field_simp [HH,HI]
    ring
  simple := by
    intro s t h
    rcases A.simple _ _ h with (h|⟨hs,ht⟩|⟨hs,ht⟩)
    · exact Or.inl (flipTime_inj h)
    · exact Or.inr (Or.inr ⟨flipTime_inj (hs.trans flipTime_one.symm),
       flipTime_inj (ht.trans flipTime_zero.symm)⟩)
    · exact Or.inr (Or.inl ⟨flipTime_inj (hs.trans flipTime_zero.symm),
       flipTime_inj (ht.trans flipTime_one.symm)⟩)

@[simp] theorem flipped_zero (A : Arc) : A.flipped.point zeroT=A.point oneT :=
  congrArg A.point flipTime_zero

@[simp] theorem flipped_one (A : Arc) : A.flipped.point oneT=A.point zeroT :=
  congrArg A.point flipTime_one

theorem flipped_interior (A : Arc) (X : Plane) :
    A.flipped.interiorContains X ↔ A.interiorContains X := by
  have H (t : UnitInterval) :
      zeroT<t ∧ t<oneT ↔ zeroT<flipTime t ∧ flipTime t<oneT := by
    change (0<t.val ∧ t.val<1) ↔ (0<1-t.val ∧ 1-t.val<1)
    constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith only [h0,h1]
  constructor
  · rintro ⟨t,h0,h1,he⟩
    exact ⟨flipTime t,(H t).mp ⟨h0,h1⟩ |>.1,(H t).mp ⟨h0,h1⟩ |>.2,he⟩
  · rintro ⟨t,h0,h1,he⟩
    exact ⟨flipTime t,(H t).mp ⟨h0,h1⟩ |>.1,(H t).mp ⟨h0,h1⟩ |>.2,
      (congrArg A.point (flipTime_twice t)).trans he⟩

theorem flipped_open (A : Arc) (i : Fin A.pieces) (X : Plane) :
    A.flipped.onOpenSegment i X ↔ A.onOpenSegment i.rev X := by
  let a := A.knot i.rev.castSucc
  let b := A.knot i.rev.succ
  constructor
  · rintro ⟨t,h0,h1,he⟩
    change A.point (flipTime t)=X at he
    change flipTime (A.knot i.castSucc.rev)<t at h0
    change t<flipTime (A.knot i.succ.rev) at h1
    rw [Fin.rev_castSucc] at h0
    rw [Fin.rev_succ] at h1
    refine ⟨flipTime t,?_,?_,he⟩
    · exact (flipTime_lt_iff _ _).mp ((flipTime_twice t).symm ▸ h1)
    · exact (flipTime_lt_iff _ _).mp ((flipTime_twice t).symm ▸ h0)
  · rintro ⟨t,h0,h1,he⟩
    refine ⟨flipTime t,?_,?_,(congrArg A.point (flipTime_twice t)).trans he⟩
    · change flipTime (A.knot i.castSucc.rev)<flipTime t
      rw [Fin.rev_castSucc]
      exact (flipTime_lt_iff _ _).mpr h1
    · change flipTime t<flipTime (A.knot i.succ.rev)
      rw [Fin.rev_succ]
      exact (flipTime_lt_iff _ _).mpr h0

theorem flipped_direction (A : Arc) (i : Fin A.pieces) :
    A.flipped.direction i = -(A.direction i.rev) := by
  unfold direction flipped
  dsimp only
  rw [Fin.rev_succ, Fin.rev_castSucc,flipTime_twice,flipTime_twice]
  apply Prod.ext <;> (simp only [displacement,Prod.fst_neg,Prod.snd_neg]; ring)

theorem flipped_proper (A B : Arc) (X : Plane) :
    A.flipped.ProperBetween B X ↔ A.ProperBetween B X := by
  have hall (i : Fin A.pieces) (j : Fin B.pieces) :
      det (A.flipped.direction i) (B.direction j) = -det (A.direction i.rev) (B.direction j) := by
    rw [A.flipped_direction]
    simp only [det,Prod.fst_neg,Prod.snd_neg]
    ring
  constructor
  · rintro ⟨i,j,hi,hj,hdet⟩
    exact ⟨i.rev,j,(A.flipped_open i X).mp hi,hj,fun he =>
      hdet ((hall i j).trans ((congrArg (fun r : ℝ => -r) he).trans neg_zero))⟩
  · rintro ⟨i,j,hi,hj,hdet⟩
    have hI : i.rev.rev=i := Fin.rev_involutive i
    have H := (A.flipped_open i.rev X)
    rw [hI] at H
    exact ⟨i.rev,j,H.mpr hi,hj,by
      rw [hall,hI]
      exact neg_ne_zero.mpr hdet⟩

end
end Kuratowski.PL.Arc

#print axioms Kuratowski.PL.Arc.flipped
#print axioms Kuratowski.PL.Arc.flipped_proper

