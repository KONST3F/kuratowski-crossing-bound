
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact proper crossings of open chords on the parabola.
The field is arbitrary: the construction stays rational for rational slots. -/
namespace Kuratowski.ConvexRoom

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Point (R : Type*) := R×R

def parabola (x : R) : Point R := (x,x*x)

def affine (u : R) (p q : Point R) : Point R :=
  ((1-u)*p.1+u*q.1,(1-u)*p.2+u*q.2)

def displacement (p q : Point R) : Point R := (q.1-p.1,q.2-p.2)

def det (p q : Point R) : R := p.1*q.2-p.2*q.1

def OpenSegment (p q X : Point R) : Prop :=
  ∃ u : R, 0<u ∧ u<1 ∧ X=affine u p q

def ProperAt (p q r s X : Point R) : Prop :=
  OpenSegment p q X ∧ OpenSegment r s X ∧ det (displacement p q) (displacement r s) ≠ 0

def Alternate (a b c d : R) : Prop :=
  (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b)

def chordHeight (a b x : R) : R := (a+b)*x-a*b

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem point_det (a b c : R) :
    det (displacement (parabola a) (parabola b))
      (displacement (parabola a) (parabola c)) = (b-a)*(c-a)*(c-b) := by
  unfold det displacement parabola
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem direction_det (a b c d : R) :
    det (displacement (parabola a) (parabola b))
      (displacement (parabola c) (parabola d)) = (b-a)*(d-c)*(c+d-a-b) := by
  unfold det displacement parabola
  ring

theorem openSegment_swap (p q X : Point R) :
    OpenSegment p q X ↔ OpenSegment q p X := by
  have oneWay (a b : Point R) : OpenSegment a b X → OpenSegment b a X := by
    rintro ⟨u,h0,h1,hu⟩
    refine ⟨1-u,by linarith,by linarith,?_⟩
    rw [hu]
    unfold affine
    congr 1 <;> ring
  exact ⟨oneWay p q,oneWay q p⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem chordHeight_at_endpoint_left (a b : R) : chordHeight a b a = a*a := by
  unfold chordHeight
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem chordHeight_at_endpoint_right (a b : R) : chordHeight a b b = b*b := by
  unfold chordHeight
  ring

theorem openSegment_parabola_iff {a b : R} (hab : a<b) (X : Point R) :
    OpenSegment (parabola a) (parabola b) X ↔
      a<X.1 ∧ X.1<b ∧ X.2=chordHeight a b X.1 := by
  constructor
  · rintro ⟨u,hu,hu',rfl⟩
    have H₁ : 0 < u*(b-a) := mul_pos hu (sub_pos.mpr hab)
    have H₂ : 0 < (1-u)*(b-a) := mul_pos (sub_pos.mpr hu') (sub_pos.mpr hab)
    constructor
    · change a < (1-u)*a+u*b
      nlinarith only [H₁]
    constructor
    · change (1-u)*a+u*b < b
      nlinarith only [H₂]
    · unfold affine parabola chordHeight
      ring
  · rintro ⟨ha,hb,hline⟩
    let u : R := (X.1-a)/(b-a)
    have H : 0 < b-a := sub_pos.mpr hab
    have hx : u*(b-a)=X.1-a := div_mul_cancel₀ _ (ne_of_gt H)
    have hx' : X.1=(1-u)*a+u*b := by nlinarith only [hx]
    refine ⟨u,div_pos (sub_pos.mpr ha) H,(div_lt_one H).mpr (by linarith),?_⟩
    apply Prod.ext hx'
    change X.2 = (1-u)*(a*a)+u*(b*b)
    rw [hline,hx']
    unfold chordHeight
    ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem parabola_gap (a b x : R) : chordHeight a b x-x*x = (x-a)*(b-x) := by
  unfold chordHeight
  ring

theorem strictly_above_parabola {a b x : R} (ha : a<x) (hb : x<b) :
    x*x<chordHeight a b x := by
  have h := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  rw [← parabola_gap] at h
  exact sub_pos.mp h

/-- Two nested chords cannot meet: the outer chord is strictly higher at
both ends of the inner one and hence over its entire interval. -/
theorem nested_gap {a b c d x : R}
    (hac : a<c) (hcd : c<d) (hdb : d<b) (hcx : c<x) (hxd : x<d) :
    chordHeight c d x < chordHeight a b x := by
  have hc : chordHeight c d c < chordHeight a b c := by
    rw [chordHeight_at_endpoint_left]
    exact strictly_above_parabola hac (hcd.trans hdb)
  have hd : chordHeight c d d < chordHeight a b d := by
    rw [chordHeight_at_endpoint_right]
    exact strictly_above_parabola (hac.trans hcd) hdb
  have hp := mul_pos (sub_pos.mpr hxd) (sub_pos.mpr hc)
  have hq := mul_pos (sub_pos.mpr hcx) (sub_pos.mpr hd)
  have hf :
      (d-c)*(chordHeight a b x-chordHeight c d x) =
        (d-x)*(chordHeight a b c-chordHeight c d c) +
        (x-c)*(chordHeight a b d-chordHeight c d d) := by
    unfold chordHeight
    ring
  have h := add_pos hp hq
  rw [← hf] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hcd)).mp h)

/-- Explicit coordinates, with no choice of root or point. -/
def crossingX (a b c d : R) : R := (c*d-a*b)/(c+d-a-b)

def crossingPoint (a b c d : R) : Point R :=
  (crossingX a b c d,chordHeight a b (crossingX a b c d))

theorem crossingX_spec {a b c d : R} (ha : a<c) (hc : c<b) (hb : b<d) :
    c < crossingX a b c d ∧ crossingX a b c d < b ∧
      chordHeight a b (crossingX a b c d) = chordHeight c d (crossingX a b c d) := by
  have hm : 0 < c+d-a-b := by linarith only [ha,hb]
  have hc1 : 0 < (c-a)*(b-c) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)
  have hc2 : 0 < (b-c)*(d-b) := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hb)
  have hx : crossingX a b c d*(c+d-a-b) = c*d-a*b := div_mul_cancel₀ _ (ne_of_gt hm)
  refine ⟨?_,?_,?_⟩
  · unfold crossingX
    exact (lt_div_iff₀ hm).mpr (by nlinarith only [hc1])
  · unfold crossingX
    exact (div_lt_iff₀ hm).mpr (by nlinarith only [hc2])
  · unfold chordHeight
    nlinarith only [hx]

theorem crossingPoint_proper {a b c d : R} (ha : a<c) (hc : c<b) (hb : b<d) :
    ProperAt (parabola a) (parabola b) (parabola c) (parabola d) (crossingPoint a b c d) := by
  obtain ⟨hcx,hxb,hm⟩ := crossingX_spec ha hc hb
  have hSlope : 0 < c+d-a-b := by linarith only [ha,hb]
  refine ⟨(openSegment_parabola_iff (ha.trans hc) _).mpr ⟨ha.trans hcx,hxb,rfl⟩,
    (openSegment_parabola_iff (hc.trans hb) _).mpr ⟨hcx,hxb.trans hb,hm⟩,?_⟩
  rw [direction_det]
  exact ne_of_gt (mul_pos (mul_pos (sub_pos.mpr (ha.trans hc)) (sub_pos.mpr (hc.trans hb))) hSlope)

omit [IsStrictOrderedRing R] in
theorem properAt_swap (p q r s X : Point R) :
    ProperAt p q r s X ↔ ProperAt r s p q X := by
  have hs : det (displacement p q) (displacement r s) =
      -det (displacement r s) (displacement p q) := by unfold det; ring
  unfold ProperAt
  rw [hs,neg_ne_zero]
  tauto

theorem parabola_openSegments_only_alternate {a b c d : R}
    (hab : a<b) (hcd : c<d) (hac : a≠c) (hbd : b≠d) {X : Point R}
    (hp : OpenSegment (parabola a) (parabola b) X)
    (hq : OpenSegment (parabola c) (parabola d) X) :
    Alternate a b c d := by
  obtain ⟨ha,hb,hl⟩ := (openSegment_parabola_iff hab X).mp hp
  obtain ⟨hc,hd,hr⟩ := (openSegment_parabola_iff hcd X).mp hq
  rcases lt_or_gt_of_ne hac with h₁|h₁ <;> rcases lt_or_gt_of_ne hbd with h₂|h₂
  · exact Or.inl ⟨h₁,hc.trans hb,h₂⟩
  · have hh := nested_gap h₁ hcd h₂ hc hd
    exact False.elim ((ne_of_lt hh) (hr.symm.trans hl))
  · have hh := nested_gap h₁ hab h₂ ha hb
    exact False.elim ((ne_of_lt hh) (hl.symm.trans hr))
  · exact Or.inr ⟨h₁,ha.trans hd,h₂⟩

theorem parabola_proper_cross_iff {a b c d : R}
    (hab : a<b) (hcd : c<d) (hac : a≠c) (hbd : b≠d) :
    (∃ X, ProperAt (parabola a) (parabola b) (parabola c) (parabola d) X) ↔ Alternate a b c d := by
  constructor
  · rintro ⟨X,hp,hq,_⟩
    exact parabola_openSegments_only_alternate hab hcd hac hbd hp hq
  · rintro (⟨ha,hc,hb⟩|⟨hc,ha,hd⟩)
    · exact ⟨crossingPoint a b c d,crossingPoint_proper ha hc hb⟩
    · exact ⟨crossingPoint c d a b,(properAt_swap _ _ _ _ _).mpr (crossingPoint_proper hc ha hd)⟩

theorem unique_parabola_crossing {a b c d : R}
    (hab : a<b) (hcd : c<d)
    {X Y : Point R} (hX : ProperAt (parabola a) (parabola b) (parabola c) (parabola d) X)
    (hY : ProperAt (parabola a) (parabola b) (parabola c) (parabola d) Y) : X=Y := by
  have hl := (openSegment_parabola_iff hab X).mp hX.1 |>.2.2
  have hr := (openSegment_parabola_iff hcd X).mp hX.2.1 |>.2.2
  have hl' := (openSegment_parabola_iff hab Y).mp hY.1 |>.2.2
  have hr' := (openSegment_parabola_iff hcd Y).mp hY.2.1 |>.2.2
  have heX := hl.symm.trans hr
  have heY := hl'.symm.trans hr'
  have hn := hX.2.2
  rw [direction_det] at hn
  have hs : c+d-a-b ≠ 0 := by
    intro hn'
    apply hn
    simp [hn']
  have hm : (c+d-a-b)*(X.1-Y.1)=0 := by
    unfold chordHeight at heX heY
    nlinarith only [heX,heY]
  have he : X.1=Y.1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hs)
  exact Prod.ext he (hl.trans ((congrArg (chordHeight a b) he).trans hl'.symm))


/-- Interior of the convex room cut from the parabola epigraph by a
higher secant over the strict interval of the two guard parameters. -/
def RoomInterior (leftGuard rightGuard : R) (X : Point R) : Prop :=
  leftGuard<X.1 ∧ X.1<rightGuard ∧ X.1*X.1<X.2 ∧
    X.2<chordHeight leftGuard rightGuard X.1

theorem internal_chord_within_room {l a b r : R}
    (hla : l<a) (hab : a<b) (hbr : b<r) {X : Point R}
    (hX : OpenSegment (parabola a) (parabola b) X) :
    RoomInterior l r X := by
  obtain ⟨hl,hr,he⟩ := (openSegment_parabola_iff hab X).mp hX
  refine ⟨hla.trans hl,hr.trans hbr,?_,?_⟩
  · rw [he]
    exact strictly_above_parabola hl hr
  · rw [he]
    exact nested_gap hla hab hbr hl hr

theorem slot_on_lower_boundary {l a r : R} (hla : l<a) (har : a<r) :
    l<(parabola a).1 ∧ (parabola a).1<r ∧ (parabola a).2=(parabola a).1*(parabola a).1 ∧
      (parabola a).2<chordHeight l r (parabola a).1 :=
  ⟨hla,har,rfl,strictly_above_parabola hla har⟩

end Kuratowski.ConvexRoom
