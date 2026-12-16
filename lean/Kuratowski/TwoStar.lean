import Kuratowski.SegmentCheck
import Kuratowski.Polygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact local inverse-contraction geometry. After a coordinate choice,
the two contiguous port groups lie beyond opposite sides of a slab.
Two stars are drawn outward from the new centers, and the reconnecting
edge remains in the slab. This module does not isolate a disk in an
arbitrary existing drawing or identify its cyclic ordering. -/
namespace Kuratowski.PL.TwoStar
open Kuratowski.PL
noncomputable section

theorem affine_x_interval {a b : Plane} {r : ℝ} (h : a.1 ≤ b.1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    a.1 ≤ (affine r a b).1 ∧ (affine r a b).1 ≤ b.1 := by
  have H := mul_nonneg hr (sub_nonneg.mpr h)
  have H' := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h)
  constructor <;> simp only [affine] <;> linarith only [H,H']

theorem affine_x_strict_left {a b : Plane} {r : ℝ} (h : b.1<a.1) (hr : 0<r) :
    (affine r a b).1<a.1 := by
  have H := mul_pos hr (sub_pos.mpr h)
  change (1-r)*a.1+r*b.1<a.1
  linarith only [H]

theorem affine_x_strict_right {a b : Plane} {r : ℝ} (h : a.1<b.1) (hr : 0<r) :
    a.1<(affine r a b).1 := by
  have H := mul_pos hr (sub_pos.mpr h)
  change a.1<(1-r)*a.1+r*b.1
  linarith only [H]

private theorem affine_left_zero {a b : Plane} {r : ℝ} (h : a.1≠b.1)
    (hr : (affine r a b).1=a.1) : r=0 := by
  have h0 : r*(b.1-a.1)=0 := by
    change (1-r)*a.1+r*b.1=a.1 at hr
    linarith only [hr]
  exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (Ne.symm h))

private theorem affine_right_one {a b : Plane} {r : ℝ} (h : a.1≠b.1)
    (hr : (affine r a b).1=b.1) : r=1 := by
  have h0 : (r-1)*(b.1-a.1)=0 := by
    change (1-r)*a.1+r*b.1=b.1 at hr
    linarith only [hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (Ne.symm h)))

/-- The bridge meets a left star spoke only at the left center. -/
theorem left_bridge_only_center {l r p : Plane} {s t : ℝ}
    (hc : l.1<r.1) (hp : p.1<l.1) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (meet : affine s l p=affine t l r) : s=0 ∧ t=0 := by
  have hB := (affine_x_interval hc.le ht ht').1
  rw [← meet] at hB
  have hs0 : s=0 := by
    by_contra hn
    exact (not_lt_of_ge hB) (affine_x_strict_left hp (lt_of_le_of_ne hs (Ne.symm hn)))
  subst s
  have he := congrArg Prod.fst meet.symm
  have he' : (affine t l r).1=l.1 := by simpa [affine] using he
  exact ⟨rfl,affine_left_zero hc.ne he'⟩

/-- The bridge meets a right star spoke only at the right center. -/
theorem right_bridge_only_center {l r p : Plane} {s t : ℝ}
    (hc : l.1<r.1) (hp : r.1<p.1) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (meet : affine s r p=affine t l r) : s=0 ∧ t=1 := by
  have hB := (affine_x_interval hc.le ht ht').2
  rw [← meet] at hB
  have hs0 : s=0 := by
    by_contra hn
    exact (not_lt_of_ge hB) (affine_x_strict_right hp (lt_of_le_of_ne hs (Ne.symm hn)))
  subst s
  have he := congrArg Prod.fst meet.symm
  have he' : (affine t l r).1=r.1 := by simpa [affine] using he
  exact ⟨rfl,affine_right_one hc.ne he'⟩

/-- Left and right spokes have disjoint closed traces. -/
theorem opposite_disjoint {l r p q : Plane} {s t : ℝ}
    (hc : l.1<r.1) (hp : p.1<l.1) (hq : r.1<q.1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    affine s l p≠affine t r q := by
  intro meet
  have hL : (affine s l p).1 ≤ l.1 := by
    have H := mul_nonneg hs (sub_nonneg.mpr hp.le)
    change (1-s)*l.1+s*p.1 ≤ l.1
    linarith only [H]
  have hR : r.1 ≤ (affine t r q).1 := by
    have H := mul_nonneg ht (sub_nonneg.mpr hq.le)
    change r.1 ≤ (1-t)*r.1+t*q.1
    linarith only [H]
  rw [meet] at hL
  exact (not_le_of_gt hc) (hR.trans hL)

/-- Noncollinear rays from any one center meet only at that center. -/
theorem same_center_only_center {o p q : Plane} {s t : ℝ}
    (hn : det (displacement o p) (displacement o q)≠0)
    (meet : affine s o p=affine t o q) : s=0 ∧ t=0 := by
  obtain ⟨H,K⟩ := Segment.necessary meet
  have H' : (0:ℝ)=s*det (displacement o p) (displacement o q) := by
    simpa [Segment.numeratorLeft,Segment.denom,det,displacement] using H
  have K' : (0:ℝ)=t*det (displacement o p) (displacement o q) := by
    simpa [Segment.numeratorRight,Segment.denom,det,displacement] using K
  exact ⟨(mul_eq_zero.mp H'.symm).resolve_right hn,(mul_eq_zero.mp K'.symm).resolve_right hn⟩

def slope (o p : Plane) : ℝ := (p.2-o.2)/(p.1-o.1)

theorem determinant_slope {o p q : Plane} (hp : p.1≠o.1) (hq : q.1≠o.1) :
    det (displacement o p) (displacement o q) =
      (p.1-o.1)*(q.1-o.1)*(slope o q-slope o p) := by
  unfold det displacement slope
  dsimp only
  field_simp [sub_ne_zero.mpr hp,sub_ne_zero.mpr hq]

/-- Direction order within either outward half-plane is exactly the order
of slopes; no angle or arctangent approximation is involved. -/
theorem slope_order {o p q : Plane}
    (h : (p.1<o.1 ∧ q.1<o.1) ∨ (o.1<p.1 ∧ o.1<q.1)) :
    0<det (displacement o p) (displacement o q) ↔ slope o p<slope o q := by
  have H : 0 < (p.1-o.1)*(q.1-o.1) := by
    rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr hq)
    · exact mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)
  have hp : p.1≠o.1 := h.elim (fun h => h.1.ne) (fun h=>h.1.ne')
  have hq : q.1≠o.1 := h.elim (fun h => h.2.ne) (fun h=>h.2.ne')
  rw [determinant_slope hp hq,mul_pos_iff_of_pos_left H,sub_pos]

end
end Kuratowski.PL.TwoStar

