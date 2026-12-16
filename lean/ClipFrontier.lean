
import FaceHull

/-! Frontier preservation for a genuine convex clip. The two actual
supporting reserve contacts bound *all* old-cell points on the cut line;
new boundary coverage then yields the next hull certificate, rather than
assuming it. -/
namespace Kuratowski.ClipFrontier
open ParabolaCut DartSignRun DartInterior RoomSignGeometry DartContact FaceHull

theorem affine_lower_contact (m c a b sample t : ℝ)
    (hab : a<b) (ha : m*a+c=0) (hb : 0≤m*b+c)
    (hs : 0<m*sample+c) (ht : 0≤m*t+c) : a≤t := by
  have hm : 0<m := by
    obtain (h | h | h) := lt_trichotomy m 0
    · have hh := mul_lt_mul_of_neg_left hab h
      linarith
    · simp [h] at ha hs
      linarith
    · exact h
  by_contra ht'
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge ht') hm
  linarith

theorem affine_upper_contact (m c a b sample t : ℝ)
    (hab : a<b) (ha : 0≤m*a+c) (hb : m*b+c=0)
    (hs : 0<m*sample+c) (ht : 0≤m*t+c) : t≤b := by
  have hm : m<0 := by
    obtain (h | h | h) := lt_trichotomy m 0
    · exact h
    · simp [h] at hb hs
      linarith
    · have hh := mul_lt_mul_of_pos_left hab h
      linarith
  by_contra ht'
  have hh := mul_lt_mul_of_neg_left (lt_of_not_ge ht') hm
  linarith

/-- Two actual old supporting edges through the contacts, each weak on the
other contact and strict at an interior sample, bracket every point on the
new line that satisfies those old supports. -/
theorem contact_span {H : ℝ} (p : Chord H) (leftEdge rightEdge : Segment Plane)
    (a b sample t : ℝ) (hab : a<b)
    (ha : det (leftEdge.finish-leftEdge.start) (p.point a-leftEdge.start)=0)
    (hb : det (rightEdge.finish-rightEdge.start) (p.point b-rightEdge.start)=0)
    (h₁ : 0≤det (leftEdge.finish-leftEdge.start) (p.point b-leftEdge.start))
    (h₂ : 0≤det (rightEdge.finish-rightEdge.start) (p.point a-rightEdge.start))
    (hS₁ : leftOf leftEdge (p.point sample)) (hS₂ : leftOf rightEdge (p.point sample))
    (ht₁ : 0≤det (leftEdge.finish-leftEdge.start) (p.point t-leftEdge.start))
    (ht₂ : 0≤det (rightEdge.finish-rightEdge.start) (p.point t-rightEdge.start)) :
    a≤t ∧ t≤b := by
  unfold leftOf at hS₁ hS₂
  simp only [determinant_parameter] at ha hb h₁ h₂ hS₁ hS₂ ht₁ ht₂
  exact ⟨affine_lower_contact _ _ a b sample t hab ha h₁ hS₁ ht₁,
    affine_upper_contact _ _ a b sample t hab h₂ hb hS₂ ht₂⟩

noncomputable def weak (g : AffineScalar Plane) (positive : Bool) : Set Plane :=
  if positive then {x | 0 ≤ g.value x} else {x | g.value x≤0}

theorem weak_closed (g : AffineScalar Plane) (positive : Bool) : IsClosed (weak g positive) := by
  cases positive
  · exact isClosed_le g.continuous continuous_const
  · exact isClosed_le continuous_const g.continuous

theorem strict_interior_of_weak (g : AffineScalar Plane) (positive : Bool) :
    side g positive ⊆ interior (weak g positive) := by
  apply interior_maximal _ (side_open g positive)
  cases positive
  · intro x hx
    change g.value x≤0
    exact le_of_lt ((RoomCut.side_false_iff g x).mp hx)
  · intro x hx
    change 0≤g.value x
    exact le_of_lt ((RoomCut.side_true_iff g x).mp hx)

theorem frontier_weak_zero (g : AffineScalar Plane) (positive : Bool) {x : Plane}
    (hx : x∈frontier (weak g positive)) : g.value x=0 := by
  have hp : x∈weak g positive := (weak_closed g positive).closure_eq ▸ hx.1
  cases positive
  · change g.value x≤0 at hp
    exact le_antisymm hp (le_of_not_gt (fun h => hx.2 (strict_interior_of_weak g false h)))
  · change 0≤g.value x at hp
    exact le_antisymm (le_of_not_gt (fun h => hx.2 (strict_interior_of_weak g true h))) hp

theorem weak_strict_or_zero (g : AffineScalar Plane) (positive : Bool) {x : Plane}
    (hx : x∈weak g positive) : x∈side g positive ∨ g.value x=0 := by
  cases positive
  · change g.value x≤0 at hx
    exact lt_or_eq_of_le hx
  · change 0≤g.value x at hx
    exact (lt_or_eq_of_le hx).imp id Eq.symm

theorem on_line_is_point {H : ℝ} (p : Chord H) {x : Plane}
    (h : p.line.value x=0) : x=p.point x.1 := by
  rw [p.line_value] at h
  apply Prod.ext
  · rfl
  · change x.2=(p.left+p.right)*x.1-p.left*p.right
    linarith

theorem point_between_in_hull {H : ℝ} (p : Chord H) (W : Set Plane)
    (a b t : ℝ) (hab : a<b) (hta : a≤t) (htb : t≤b)
    (hA : p.point a ∈ W) (hB : p.point b ∈ W) :
    p.point t ∈ convexHull ℝ W := by
  let r := (t-a)/(b-a)
  have hD := sub_pos.mpr hab
  have hr : 0≤r := div_nonneg (sub_nonneg.mpr hta) hD.le
  have hR : r≤1 := (div_le_one hD).mpr (by linarith)
  have hmul : r*(b-a)=t-a := div_mul_cancel₀ _ (ne_of_gt hD)
  have K := (convex_convexHull ℝ W) (subset_convexHull ℝ W hA) (subset_convexHull ℝ W hB)
    (a:=1-r) (b:=r) (by linarith) hr (by ring)
  have hEq : (1-r) • p.point a+r • p.point b = p.point t := by
    apply Prod.ext
    · simp only [Chord.point,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      nlinarith
    · simp only [Chord.point,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      have hEx : (1-r)*a+r*b=t := by nlinarith
      calc
        _ = (p.left+p.right)*((1-r)*a+r*b)-p.left*p.right := by ring
        _ = _ := by rw [hEx]
  exact hEq ▸ K

/-- Actual endpoints and supports give complete frontier coverage of the
refined cell once its retained old portion is covered. On the new line
the proof explicitly inserts the real chord segment, convexly spanned
by the two computed contacts. -/
theorem frontier_after_clip {H : ℝ}
    (C W : Set Plane) (hOld : IsClosed C) (p : Chord H) (positive : Bool)
    (leftEdge rightEdge : Segment Plane) (a b sample : ℝ) (hab : a<b)
    (ha : det (leftEdge.finish-leftEdge.start) (p.point a-leftEdge.start)=0)
    (hb : det (rightEdge.finish-rightEdge.start) (p.point b-rightEdge.start)=0)
    (h₁ : 0≤det (leftEdge.finish-leftEdge.start) (p.point b-leftEdge.start))
    (h₂ : 0≤det (rightEdge.finish-rightEdge.start) (p.point a-rightEdge.start))
    (hS₁ : leftOf leftEdge (p.point sample)) (hS₂ : leftOf rightEdge (p.point sample))
    (hW₁ : ∀ x∈C, 0≤det (leftEdge.finish-leftEdge.start) (x-leftEdge.start))
    (hW₂ : ∀ x∈C, 0≤det (rightEdge.finish-rightEdge.start) (x-rightEdge.start))
    (hKeep : ∀ x∈frontier C, x∈side p.line positive → x∈convexHull ℝ W)
    (hA : p.point a∈W) (hB : p.point b∈W) :
    frontier (C ∩ weak p.line positive) ⊆ convexHull ℝ W := by
  have on (x : Plane) (hx : x∈C) (hZero : p.line.value x=0) :
      x∈convexHull ℝ W := by
    have H := on_line_is_point p hZero
    have Hw₁ := hW₁ x hx
    have Hw₂ := hW₂ x hx
    rw [H] at Hw₁ Hw₂
    have hT := contact_span p leftEdge rightEdge a b sample x.1 hab ha hb h₁ h₂ hS₁ hS₂ Hw₁ Hw₂
    exact H.symm ▸ point_between_in_hull p W a b x.1 hab hT.1 hT.2 hA hB
  intro x hx
  have hK := frontier_inter_subset C (weak p.line positive) hx
  rw [hOld.closure_eq,(weak_closed _ _).closure_eq] at hK
  obtain (h | h) := hK
  · obtain (hs | hz) := weak_strict_or_zero _ _ h.2
    · exact hKeep x h.1 hs
    · exact on x (hOld.closure_eq ▸ h.1.1) hz
  · exact on x h.1 (frontier_weak_zero _ _ h.2)

end Kuratowski.ClipFrontier

#print axioms Kuratowski.ClipFrontier.contact_span
#print axioms Kuratowski.ClipFrontier.frontier_after_clip
