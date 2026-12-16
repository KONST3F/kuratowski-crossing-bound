import Kuratowski.SewSpline

/-! A polygonal analogue of inversion in the plane. On each square of
radius r between 1 and R the radii are reversed and each of the four
sides is mapped strictly monotonically. A two-slope tangential coordinate
makes the whole transformation piecewise affine without approximating
a circular inversion. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section

def sq (p : Plane) := max |p.1| |p.2|
def turnU (R r z : ℝ) := R+1-r+R*(z-r)
def turnL (R r z : ℝ) := -(R+1-r)+(z+r)/R
def turn (R r z : ℝ) := max (turnU R r z) (turnL R r z)
def invert (R : ℝ) (p : Plane) := (turn R (sq p) p.1, turn R (sq p) p.2)

private theorem inc_turn {R : ℝ} (hR : 1<R) (r : ℝ) : StrictMono (turn R r) := by
  intro u v huv
  have hp : 0<R := by linarith
  have h₁ : turnU R r u < turnU R r v :=
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right huv _) hp) _
  have h₂ : turnL R r u < turnL R r v :=
    add_lt_add_right (div_lt_div_of_pos_right (add_lt_add_left huv _) hp) _
  exact max_lt (lt_max_of_lt_left h₁) (lt_max_of_lt_right h₂)

private theorem turn_hi {R r : ℝ} (hR : 1<R) (hr : r<R) :
    turnL R r r < turnU R r r := by
  unfold turnU turnL
  have H := (div_lt_one (show 0<R by linarith)).mpr hr
  rw [add_div]
  linarith

private theorem turn_lo {R r : ℝ} (hR : 1<R) (hr : 1<r) :
    turnU R r (-r) < turnL R r (-r) := by
  unfold turnU turnL
  rw [neg_add_cancel,zero_div]
  linarith [mul_lt_mul_of_pos_left hr (show 0<R by linarith)]

theorem turn_pos {R r : ℝ} (hR : 1<R) (hr : r<R) : turn R r r=R+1-r := by
  unfold turn
  rw [max_eq_left (turn_hi hR hr).le]
  simp [turnU]

theorem turn_neg {R r : ℝ} (hR : 1<R) (ha : 1≤r) : turn R r (-r)= -(R+1-r) := by
  have h : turnU R r (-r) ≤ turnL R r (-r) := by
    rcases ha.eq_or_lt with he|hl
    · subst r; unfold turnU turnL; rw [neg_add_cancel,zero_div]; linarith
    · exact (turn_lo hR hl).le
  unfold turn
  rw [max_eq_right h]
  simp [turnL]

theorem turn_range {R r z : ℝ} (hR : 1<R) (ha : 1≤r) (hb : r<R) (hz : |z|≤r) :
    |turn R r z| ≤ R+1-r := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h := (inc_turn hR r).monotone hl
  have h' := (inc_turn hR r).monotone hu
  rw [turn_neg hR ha] at h
  rw [turn_pos hR hb] at h'
  exact abs_le.mpr ⟨h,h'⟩

private theorem turn_exact {R r z : ℝ} (hR : 1<R) (ha : 1≤r) (hb : r<R) (hz : |z|=r) :
    |turn R r z| = R+1-r := by
  have hp : 0 ≤ R+1-r := by linarith
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    rw [hz,turn_pos hR hb,abs_of_nonneg hp]
  · rw [abs_of_nonpos h] at hz
    rw [show z = -r by linarith,turn_neg hR ha,abs_neg,abs_of_nonneg hp]

theorem invert_radius {R : ℝ} {p : Plane} (hR : 1<R) (ha : 1≤sq p) (hb : sq p<R) :
    sq (invert R p)=R+1-sq p := by
  apply le_antisymm
  · exact max_le (turn_range hR ha hb (le_max_left _ _)) (turn_range hR ha hb (le_max_right _ _))
  · rcases le_total |p.1| |p.2| with h|h
    · exact le_max_of_le_right (turn_exact (z:=p.2) hR ha hb (max_eq_right h).symm).ge
    · exact le_max_of_le_left (turn_exact (z:=p.1) hR ha hb (max_eq_left h).symm).ge

theorem invert_inj {R : ℝ} {p q : Plane} (hR : 1<R)
    (hp : 1≤sq p) (hp' : sq p<R) (hq : 1≤sq q) (hq' : sq q<R)
    (eq : invert R p = invert R q) : p=q := by
  have he := congrArg sq eq
  rw [invert_radius hR hp hp',invert_radius hR hq hq'] at he
  have hr : sq p=sq q := by linarith
  unfold invert at eq
  rw [hr] at eq
  exact Prod.ext ((inc_turn hR _).injective (congrArg Prod.fst eq))
    ((inc_turn hR _).injective (congrArg Prod.snd eq))

theorem invert_corner {R : ℝ} (hR : 1<R) : invert R (1,1)=(R,R) := by
  have hr : sq (1,1)=1 := by norm_num [sq]
  unfold invert; rw [hr,turn_pos hR hR]; simp

/-- Sufficient genericity for the four absolute-value/max splits and
the two tangential changes of slope to be clear of an old event. -/
structure Gap (p : Plane) : Prop where
  x : p.1≠0
  y : p.2≠0
  add : 4 < |p.1+p.2|
  sub : 4 < |p.1-p.2|

private theorem not_seam {x y : ℝ} (hs : 4 < |x+y|) (hd : 4 < |x-y|) :
    |x| ≠ |y| := by
  intro h
  have hf : (x-y)*(x+y)=0 := by
    have hh := congrArg (fun t : ℝ => t^2) h
    rw [sq_abs,sq_abs] at hh
    linarith
  rcases mul_eq_zero.mp hf with h'|h'
  · rw [h',abs_zero] at hd
    linarith
  · rw [h',abs_zero] at hs
    linarith

private theorem turn_no_tie {R x y r : ℝ} (hR : 1<R) (ha : 1<r) (hb : r<R)
    (hr : r=max |x| |y|) (hs : 4 < |x+y|) (hd : 4 < |x-y|) : turnU R r x ≠ turnL R r x := by
  rcases le_total |y| |x| with h|h
  · rw [max_eq_left h] at hr
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hr
      rw [←hr]; exact (turn_hi hR hb).ne'
    · rw [abs_of_nonpos hx] at hr
      rw [show x= -r by linarith]; exact (turn_lo hR ha).ne
  · rw [max_eq_right h] at hr
    have hx : -r ≤ x ∧ x ≤ r := abs_le.mp (hr.symm ▸ h)
    have hgap : 4 < r-x := by
      rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy] at hr
        rw [abs_of_nonpos (by linarith : x-y ≤ 0)] at hd
        linarith
      · rw [abs_of_nonpos hy] at hr
        rw [abs_of_nonpos (by linarith : x+y ≤ 0)] at hs
        linarith
    have hp : 0<R := by linarith
    have haux := mul_lt_mul_of_pos_left hgap hp
    have hdiv : 0≤(x+r)/R := div_nonneg (by linarith) hp.le
    unfold turnU turnL
    linarith

theorem invert_spline {Z : UnitInterval → Prop} {p : UnitInterval → Plane} {R : ℝ}
    (hR : 1<R) (hx : Spline Z (fun t => (p t).1)) (hy : Spline Z (fun t => (p t).2))
    (h : ∀ t, Z t → 1<sq (p t) ∧ sq (p t)<R ∧ Gap (p t)) :
    Spline Z (fun t => (invert R (p t)).1) ∧ Spline Z (fun t => (invert R (p t)).2) := by
  have hc : Spline Z (fun _ => R+1) := by
    obtain ⟨_,_,a,b,u,_⟩ := hx
    exact Spline.const _ (u _ a) (u _ b)
  have hr : Spline Z (fun t => sq (p t)) :=
    (hx.abs (fun t ht => (h t ht).2.2.x)).max (hy.abs (fun t ht => (h t ht).2.2.y))
      (fun t ht => not_seam (h t ht).2.2.add (h t ht).2.2.sub)
  have hq := hc.sub hr
  constructor
  · refine (hq.add ((hx.sub hr).scalar R)).max (hq.neg.add ((hx.add hr).div R)) ?_
    intro t ht
    obtain ⟨ha,hb,hg⟩ := h t ht
    exact turn_no_tie hR ha hb rfl hg.add hg.sub
  · refine (hq.add ((hy.sub hr).scalar R)).max (hq.neg.add ((hy.add hr).div R)) ?_
    intro t ht
    obtain ⟨ha,hb,hg⟩ := h t ht
    exact turn_no_tie hR ha hb (max_comm _ _) (by rw [add_comm]; exact hg.add)
      (by rw [abs_sub_comm]; exact hg.sub)

#print axioms invert_radius
#print axioms invert_inj
#print axioms invert_spline
end
end Kuratowski.PL.Sew

