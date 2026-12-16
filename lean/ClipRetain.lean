
import ClipFrontier

/-! Actual retained old edge clipping: every strictly surviving old point
lies on an emitted subdivision piece carrying the required geometric bit.
The frontier proof can therefore use the literal newly stored subpieces,
not an assumed hull of the clipped face. -/
namespace Kuratowski.ClipRetain
open DartSignRun DartInterior RoomSignGeometry AffineSubdivision ParabolaCut SignedRoom
variable (g : AffineScalar Plane)

theorem Segment.restrict_parameter (e : Segment Plane) (a b u : ℝ) :
    (DartInterior.Segment.restrictBetween e a b).at u=e.at ((1-u)*a+u*b) := by
  apply Prod.ext
  · simp only [DartInterior.Segment.restrictBetween,Segment.at,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  · simp only [DartInterior.Segment.restrictBetween,Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem restrict_open_off (e : Segment Plane) {a b : ℝ} (ha : 0≤a) (hab : a<b)
    (hb : b≤1) (hOff : e.openOff g) :
    (DartInterior.Segment.restrictBetween e a b).openOff g := by
  intro u hu hi
  rw [Segment.restrict_parameter]
  have h₁ : 0<(1-u)*a+u*b := by
    have H := mul_nonneg (by linarith : 0≤1-u) ha
    have H' := mul_pos hu (lt_of_le_of_lt ha hab)
    positivity
  have h₂ : (1-u)*a+u*b<1 := by
    have hh := weighted_lt (1-u) u a b 1 1 (by linarith) hu.le (by ring)
      (lt_of_lt_of_le hab hb)
    by_cases he : b=1
    · have hA := mul_lt_mul_of_pos_left (lt_of_lt_of_le hab hb) (by linarith : 0<1-u)
      rw [he]
      linarith
    · have HH := hh (lt_of_le_of_ne hb he)
      linarith
  exact hOff _ h₁ h₂

theorem segment_bit_at_any_point (e : Segment Plane) (hOff : e.openOff g)
    {t : ℝ} (ht : 0≤t) (hT : t≤1) (hn : g.value (e.at t)≠0) :
    e.midSign g=sign g (e.at t) := by
  let m : ℝ := 1/2
  have hm : 0≤m := by norm_num [m]
  have hM : m≤1 := by norm_num [m]
  have hMid := e.mid_nonzero g hOff
  rcases lt_trichotomy t m with hu | hu | hu
  · exact ((DartInterior.Segment.restrictBetween e t m).same_sign_if_no_event g
      (restrict_open_off g e ht hu hM hOff) hn hMid).symm
  · subst t
    rfl
  · exact (DartInterior.Segment.restrictBetween e m t).same_sign_if_no_event g
      (restrict_open_off g e hm hu hT hOff) hMid hn

theorem takeFirst_restriction (e : Segment Plane) (r : ℝ) :
    takeFirst e r = DartInterior.Segment.restrictBetween e 0 r := by
  simp [takeFirst,DartInterior.Segment.restrictBetween,Segment.at]

theorem takeLast_restriction (e : Segment Plane) (r : ℝ) :
    takeLast e r = DartInterior.Segment.restrictBetween e r 1 := by
  simp [takeLast,DartInterior.Segment.restrictBetween,Segment.at]

/-- Every strict old boundary point remains on one literal old subpiece,
and its actual bit equals the sign of that point. -/
theorem strict_point_retained (e : Segment Plane)
    (hN : g.value e.start≠0 ∨ g.value e.finish≠0) {t : ℝ}
    (ht : 0≤t) (hT : t≤1) (hStrict : g.value (e.at t)≠0) :
    ∃ f∈subdivide g e, ∃ u : ℝ, 0≤u ∧ u≤1 ∧ f.at u=e.at t ∧
      f.midSign g=sign g (e.at t) := by
  by_cases hs : opposite (g.value e.start) (g.value e.finish)
  · let r := root g e
    have hr := root_inside g e hs
    by_cases hu : t≤r
    · let f := takeFirst e r
      let u := t/r
      have hU₀ : 0≤u := div_nonneg ht hr.1.le
      have hU₁ : u≤1 := (div_le_one hr.1).mpr hu
      have hMul : u*r=t := div_mul_cancel₀ _ (ne_of_gt hr.1)
      have hAt : f.at u = e.at t := by
        change (takeFirst e r).at u=e.at t
        rw [takeFirst_restriction,Segment.restrict_parameter, mul_zero,zero_add,hMul]
      have hF : f∈subdivide g e := by
        rw [subdivide,ite_eq_left hs]
        exact List.mem_cons_self
      have hOff := subdivision_openOff _ _ hN _ hF
      exact ⟨f,hF,u,hU₀,hU₁,hAt,
        hAt ▸ segment_bit_at_any_point g f hOff hU₀ hU₁ (hAt.symm ▸ hStrict)⟩
    · let f := takeLast e r
      let u := (t-r)/(1-r)
      have hDen : 0<1-r := sub_pos.mpr hr.2.1
      have hU₀ : 0≤u := div_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) hDen.le
      have hU₁ : u≤1 := (div_le_one hDen).mpr (by linarith)
      have hMul : u*(1-r)=t-r := div_mul_cancel₀ _ (ne_of_gt hDen)
      have hAt : f.at u = e.at t := by
        change (takeLast e r).at u=e.at t
        rw [takeLast_restriction,Segment.restrict_parameter]
        congr 1
        nlinarith
      have hF : f∈subdivide g e := by
        rw [subdivide,ite_eq_left hs]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hOff := subdivision_openOff _ _ hN _ hF
      exact ⟨f,hF,u,hU₀,hU₁,hAt,
        hAt ▸ segment_bit_at_any_point g f hOff hU₀ hU₁ (hAt.symm ▸ hStrict)⟩
  · have hF : e∈subdivide g e := by rw [subdivide,ite_eq_right hs]; exact List.mem_cons_self
    exact ⟨e,hF,t,ht,hT,rfl,segment_bit_at_any_point g e (subdivision_openOff _ _ hN _ hF) ht hT hStrict⟩

variable {D S : Type}

/-- Ordinary emitted darts really are retained on the computed signed side
of their own face. This is a consequence of the boundary update, not an
extra inclusion assumption about the future hull. -/
theorem ordinary_dart_appears {H : ℝ} (p : Chord H) (phys : D→Segment Plane)
    (e : Clip D S) (hG : e.geometric p phys) (d : D) (hd : d∈e.raw.before)
    (hOrd : ∀ b, ¬ e.newOriented d b) :
    ∃ f∈e.newSigned p phys, d∈f.2 ∧ f.1.1=e.oldLabel ∧ f.1.2=(phys d).midSign p.line := by
  have hD := e.raw.uses_same_darts.mem_iff.mp hd
  obtain ⟨w,hw,hDW⟩ := List.mem_flatten.mp hD
  rw [← e.new_forgets_label p phys] at hw
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
  have hBit : (phys d).midSign p.line=f.1.2 :=
    (e.new_bit_correct p phys hG f hf d hDW).resolve_left (hOrd _)
  exact ⟨f,hf,hDW,(e.old_label_retained p phys f hf).1,hBit.symm⟩

end Kuratowski.ClipRetain

#print axioms Kuratowski.ClipRetain.strict_point_retained
#print axioms Kuratowski.ClipRetain.ordinary_dart_appears
