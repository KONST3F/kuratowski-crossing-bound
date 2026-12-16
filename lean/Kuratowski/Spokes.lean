import Kuratowski.PLDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A geometric one-vertex building block for a future rotation certificate
realizer. Chord matching, noninterleaving, and planarization bookkeeping
are separate from the exact spokes below. -/
namespace Kuratowski.PL.Spokes
open Kuratowski.PL
noncomputable section

def parabola (x : ℝ) : Plane := (x,x^2)

def apex (m : ℝ) : Plane := (0,-m)

/-- Signed height above the tangent at the point with parameter t. -/
def tangentGap (t : ℝ) (x : Plane) : ℝ := x.2-2*t*x.1+t^2

theorem gap_parabola (t x : ℝ) : tangentGap t (parabola x)=(x-t)^2 := by
  unfold tangentGap parabola
  dsimp only
  ring

theorem gap_apex (t m : ℝ) : tangentGap t (apex m)=t^2-m := by
  unfold tangentGap apex
  dsimp only
  ring

theorem gap_affine (t r : ℝ) (x y : Plane) :
    tangentGap t (affine r x y)=(1-r)*tangentGap t x+r*tangentGap t y := by
  unfold tangentGap affine
  dsimp only
  ring

theorem chord_gap_nonnegative (t a b s : ℝ) (hs : 0≤s) (hs' : s≤1) :
    0≤tangentGap t (affine s (parabola a) (parabola b)) := by
  rw [gap_affine,gap_parabola,gap_parabola]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg _))
    (mul_nonneg hs (sq_nonneg _))

theorem spoke_gap_negative (t m r : ℝ) (hm : t^2<m) (hr : r<1) :
    tangentGap t (affine r (apex m) (parabola t))<0 := by
  rw [gap_affine,gap_apex,gap_parabola,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hm)

/-- A straight spoke from the common vertex cannot meet a parabola chord
before reaching its own endpoint. -/
theorem spoke_chord_meeting {t a b m r s : ℝ} (hm : t^2<m) (hr : r≤1)
    (hs : 0≤s) (hs' : s≤1)
    (meet : affine r (apex m) (parabola t)=affine s (parabola a) (parabola b)) : r=1 := by
  by_contra hn
  have H := spoke_gap_negative t m r hm (lt_of_le_of_ne hr hn)
  rw [meet] at H
  exact (not_lt_of_ge (chord_gap_nonnegative t a b s hs hs')) H

/-- A point of the parabola does not lie in the interior of a
nondegenerate chord. At the endpoints the corresponding label agrees. -/
theorem chord_hits_parabola {a b t s : ℝ} (hab : a≠b)
    (hs : 0≤s) (hs' : s≤1) (meet : affine s (parabola a) (parabola b)=parabola t) :
    (s=0 ∧ t=a) ∨ (s=1 ∧ t=b) := by
  have h := congrArg (tangentGap t) meet
  rw [gap_affine,gap_parabola,gap_parabola,gap_parabola,sub_self] at h
  by_cases h0 : s=0
  · subst s
    have hh : (a-t)^2=0 := by simpa using h
    exact Or.inl ⟨rfl,(sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm⟩
  by_cases h1 : s=1
  · subst s
    have hh : (b-t)^2=0 := by simpa using h
    exact Or.inr ⟨rfl,(sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm⟩
  · exfalso
    have hs0 : 0<s := lt_of_le_of_ne hs (Ne.symm h0)
    have hs1 : 0<1-s := sub_pos.mpr (lt_of_le_of_ne hs' h1)
    have hp : 0 < (1-s)*(a-t)^2+s*(b-t)^2 := by
      by_cases ha : a=t
      · have hb : b-t≠0 := sub_ne_zero.mpr (fun hb=>hab (ha.trans hb.symm))
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs1.le (sq_nonneg _)) (mul_pos hs0 (sq_pos_of_ne_zero hb))
      · exact add_pos_of_pos_of_nonneg (mul_pos hs1 (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)))
          (mul_nonneg hs0.le (sq_nonneg _))
    rw [h] at hp
    norm_num at hp

/-- Distinct spokes from the apex cannot meet except at the apex.
This gives a single joint with the desired order, rather than one
joint per chord. -/
theorem spokes_meet_only_at_apex {a b m r s : ℝ} (hab : a≠b) (ha : a^2<m) (hb : b^2<m)
    (meet : affine r (apex m) (parabola a)=affine s (apex m) (parabola b)) :
    r=0 ∧ s=0 := by
  have h1 := congrArg Prod.fst meet
  have h2 := congrArg Prod.snd meet
  simp only [affine,apex,parabola,mul_zero,zero_add] at h1
  simp only [affine,apex,parabola] at h2
  have h2' : r*(a^2+m)=s*(b^2+m) := by linarith only [h2]
  have hEq : r*s*(b-a)*(a*b-m)=0 := calc
    _ = (r*a)*(s*(b^2+m))-(s*b)*(r*(a^2+m)) := by ring
    _ = 0 := by rw [h1,h2',sub_self]
  have hlt : a*b<m := by nlinarith only [ha,hb,sq_nonneg (a-b)]
  have he : r*s=0 := (mul_eq_zero.mp
    ((mul_eq_zero.mp hEq).resolve_right (sub_ne_zero.mpr (ne_of_lt hlt)))).resolve_right
      (sub_ne_zero.mpr (Ne.symm hab))
  rcases mul_eq_zero.mp he with h|h
  · subst r
    have hh : s*(b^2+m)=0 := by simpa using h2'.symm
    exact ⟨rfl,(mul_eq_zero.mp hh).resolve_right (by nlinarith only [ha,sq_nonneg a,sq_nonneg b])⟩
  · subst s
    have hh : r*(a^2+m)=0 := by simpa using h2'
    exact ⟨(mul_eq_zero.mp hh).resolve_right (by nlinarith only [hb,sq_nonneg a,sq_nonneg b]),rfl⟩

/-- The order at the apex is exact, with no possible equal directions. -/
theorem spokes_order {a b m : ℝ} (hab : a<b) (ha : a^2<m) (hb : b^2<m) :
    det (displacement (apex m) (parabola a)) (displacement (apex m) (parabola b))<0 := by
  have hlt : a*b<m := by nlinarith only [ha,hb,sq_nonneg (a-b)]
  have h : det (displacement (apex m) (parabola a)) (displacement (apex m) (parabola b))=
      (b-a)*(a*b-m) := by
    unfold det displacement apex parabola
    dsimp only
    ring
  rw [h]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hlt)

end
end Kuratowski.PL.Spokes

