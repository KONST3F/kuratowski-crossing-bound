
import ConvexRoom
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-! An actual straight strip: end ports are ordered alike on the left
and right edges, and the original core edge traverses bottom to top.
All coordinates and intersections are valid over an ordered field. -/
namespace Kuratowski.CorridorGeometry

open ConvexRoom
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Data (R : Type*) [LinearOrder R] (n : Nat) where
  x0 : R
  x1 : R
  y0 : R
  y1 : R
  c0 : R
  c1 : R
  width_pos : x0<x1
  height_pos : y0<y1
  c0_inside : x0<c0 ∧ c0<x1
  c1_inside : x0<c1 ∧ c1<x1
  left : Fin n→R
  right : Fin n→R
  left_inside : ∀ i, y0<left i ∧ left i<y1
  right_inside : ∀ i, y0<right i ∧ right i<y1
  left_order : StrictMono left
  right_order : StrictMono right

def lerp (u a b : R) : R := (1-u)*a+u*b

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem lerp_constant (u a : R) : lerp u a a=a := by unfold lerp; ring

theorem lerp_strict {u a b c d : R} (h0 : 0≤u) (h1 : u≤1) (ha : a<c) (hb : b<d) :
    lerp u a b < lerp u c d := by
  by_cases hu : u=1
  · simpa [lerp,hu] using hb
  · have hh : u<1 := lt_of_le_of_ne h1 hu
    have hL := mul_pos (sub_pos.mpr hh) (sub_pos.mpr ha)
    have hR := mul_nonneg h0 (sub_nonneg.mpr hb.le)
    unfold lerp
    nlinarith only [hL,hR]

theorem lerp_inside {u a b l r : R} (h0 : 0≤u) (h1 : u≤1)
    (ha : l<a ∧ a<r) (hb : l<b ∧ b<r) :
    l<lerp u a b ∧ lerp u a b<r := by
  constructor
  · simpa only [lerp_constant] using lerp_strict h0 h1 ha.1 hb.1
  · simpa only [lerp_constant] using lerp_strict h0 h1 ha.2 hb.2

namespace Data
variable {n : Nat} (C : Data R n)

def laneLeft (i : Fin n) : Point R := (C.x0,C.left i)

def laneRight (i : Fin n) : Point R := (C.x1,C.right i)

def coreBottom : Point R := (C.c0,C.y0)

def coreTop : Point R := (C.c1,C.y1)

def colParameter (x : R) : R := (x-C.x0)/(C.x1-C.x0)

def laneHeight (i : Fin n) (x : R) : R := lerp (C.colParameter x) (C.left i) (C.right i)

def lowerGap (i : Fin n) : R := C.laneHeight i C.c0-C.y0

def upperGap (i : Fin n) : R := C.y1-C.laneHeight i C.c1

def coreParameter (i : Fin n) : R := C.lowerGap i/(C.lowerGap i+C.upperGap i)

def crossing (i : Fin n) : Point R := affine (C.coreParameter i) C.coreBottom C.coreTop

def Inside (X : Point R) : Prop := C.x0<X.1 ∧ X.1<C.x1 ∧ C.y0<X.2 ∧ X.2<C.y1

theorem colParameter_between {x : R} (h0 : C.x0<x) (h1 : x<C.x1) :
    0<C.colParameter x ∧ C.colParameter x<1 := by
  have hw := sub_pos.mpr C.width_pos
  exact ⟨div_pos (sub_pos.mpr h0) hw, (div_lt_one hw).mpr (by linarith only [h1])⟩

theorem colParameter_recover (x : R) : lerp (C.colParameter x) C.x0 C.x1=x := by
  have hh : C.colParameter x*(C.x1-C.x0)=x-C.x0 := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr C.width_pos))
  unfold lerp
  nlinarith only [hh]

theorem recover_colParameter (u : R) : C.colParameter (lerp u C.x0 C.x1)=u := by
  unfold colParameter
  apply (div_eq_iff (ne_of_gt (sub_pos.mpr C.width_pos))).mpr
  unfold lerp
  ring

theorem laneHeight_inside (i : Fin n) {x : R} (h0 : C.x0<x) (h1 : x<C.x1) :
    C.y0<C.laneHeight i x ∧ C.laneHeight i x<C.y1 := by
  have hu := C.colParameter_between h0 h1
  exact lerp_inside hu.1.le hu.2.le (C.left_inside i) (C.right_inside i)

theorem laneHeight_lerp (i : Fin n) (u x y : R) :
    C.laneHeight i (lerp u x y) = lerp u (C.laneHeight i x) (C.laneHeight i y) := by
  unfold laneHeight colParameter lerp
  field_simp [ne_of_gt (sub_pos.mpr C.width_pos)]
  ring

theorem no_lane_meeting_closed {i j : Fin n} (hij : i<j) {u v : R} (hu : 0≤u) (hu' : u≤1)
    (h : affine u (C.laneLeft i) (C.laneRight i) =
      affine v (C.laneLeft j) (C.laneRight j)) : False := by
  have hx := congrArg Prod.fst h
  change lerp u C.x0 C.x1=lerp v C.x0 C.x1 at hx
  have huv := congrArg C.colParameter hx
  rw [recover_colParameter,recover_colParameter] at huv
  subst v
  have hy := congrArg Prod.snd h
  change lerp u (C.left i) (C.right i)=lerp u (C.left j) (C.right j) at hy
  exact (ne_of_lt (lerp_strict hu hu' (C.left_order hij) (C.right_order hij))) hy

theorem no_lane_meeting {i j : Fin n} (hij : i≠j) {X : Point R}
    (hi : OpenSegment (C.laneLeft i) (C.laneRight i) X)
    (hj : OpenSegment (C.laneLeft j) (C.laneRight j) X) : False := by
  obtain ⟨u,hu,hu',he⟩ := hi
  obtain ⟨v,hv,hv',hf⟩ := hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact C.no_lane_meeting_closed h hu.le hu'.le (he.symm.trans hf)
  · exact C.no_lane_meeting_closed h hv.le hv'.le (hf.symm.trans he)

theorem lane_iff_height (i : Fin n) (X : Point R) :
    OpenSegment (C.laneLeft i) (C.laneRight i) X ↔
      C.x0<X.1 ∧ X.1<C.x1 ∧ X.2=C.laneHeight i X.1 := by
  constructor
  · rintro ⟨u,hu,hu',rfl⟩
    change C.x0<lerp u C.x0 C.x1 ∧ lerp u C.x0 C.x1<C.x1 ∧
      lerp u (C.left i) (C.right i)=C.laneHeight i (lerp u C.x0 C.x1)
    have h0 := mul_pos hu (sub_pos.mpr C.width_pos)
    have h1 := mul_pos (sub_pos.mpr hu') (sub_pos.mpr C.width_pos)
    refine ⟨?_,?_,?_⟩
    · unfold lerp; nlinarith only [h0]
    · unfold lerp; nlinarith only [h1]
    · simp only [laneHeight,recover_colParameter]
  · rintro ⟨h0,h1,hY⟩
    have hu := C.colParameter_between h0 h1
    refine ⟨C.colParameter X.1,hu.1,hu.2,Prod.ext ?_ ?_⟩
    · exact (C.colParameter_recover X.1).symm
    · exact hY

theorem lane_inside (i : Fin n) {X : Point R}
    (h : OpenSegment (C.laneLeft i) (C.laneRight i) X) : C.Inside X := by
  obtain ⟨hx0,hx1,hY⟩ := (C.lane_iff_height i X).mp h
  have hy := C.laneHeight_inside i hx0 hx1
  exact ⟨hx0,hx1,hY.symm ▸ hy.1,hY.symm ▸ hy.2⟩

theorem core_inside {X : Point R} (h : OpenSegment C.coreBottom C.coreTop X) :
    C.Inside X := by
  obtain ⟨u,hu,hu',rfl⟩ := h
  have hx := lerp_inside hu.le hu'.le C.c0_inside C.c1_inside
  have hy0 := mul_pos hu (sub_pos.mpr C.height_pos)
  have hy1 := mul_pos (sub_pos.mpr hu') (sub_pos.mpr C.height_pos)
  change C.x0<lerp u C.c0 C.c1 ∧ lerp u C.c0 C.c1<C.x1 ∧
    C.y0<lerp u C.y0 C.y1 ∧ lerp u C.y0 C.y1<C.y1
  refine ⟨hx.1,hx.2,?_,?_⟩ <;> unfold lerp
  · nlinarith only [hy0]
  · nlinarith only [hy1]

theorem gap_positive (i : Fin n) : 0<C.lowerGap i ∧ 0<C.upperGap i :=
  ⟨sub_pos.mpr (C.laneHeight_inside i C.c0_inside.1 C.c0_inside.2).1,
   sub_pos.mpr (C.laneHeight_inside i C.c1_inside.1 C.c1_inside.2).2⟩

theorem coreParameter_between (i : Fin n) : 0<C.coreParameter i ∧ C.coreParameter i<1 := by
  have hg := C.gap_positive i
  have h := add_pos hg.1 hg.2
  exact ⟨div_pos hg.1 h,(div_lt_one h).mpr (by linarith only [hg.2])⟩

theorem determinant_gap_identity (i : Fin n) :
    det (displacement (C.laneLeft i) (C.laneRight i)) (displacement C.coreBottom C.coreTop) =
      (C.x1-C.x0)*(C.lowerGap i+C.upperGap i) := by
  unfold det displacement laneLeft laneRight coreBottom coreTop lowerGap upperGap laneHeight
    colParameter lerp
  field_simp [ne_of_gt (sub_pos.mpr C.width_pos)]
  ring

theorem determinant_positive (i : Fin n) :
    0<det (displacement (C.laneLeft i) (C.laneRight i)) (displacement C.coreBottom C.coreTop) := by
  rw [C.determinant_gap_identity i]
  exact mul_pos (sub_pos.mpr C.width_pos) (add_pos (C.gap_positive i).1 (C.gap_positive i).2)

theorem crossing_proper (i : Fin n) :
    ProperAt (C.laneLeft i) (C.laneRight i) C.coreBottom C.coreTop (C.crossing i) := by
  have h := C.coreParameter_between i
  have coreSeg : OpenSegment C.coreBottom C.coreTop (C.crossing i) := ⟨_,h.1,h.2,rfl⟩
  have hInside := C.core_inside coreSeg
  refine ⟨(C.lane_iff_height i _).mpr ⟨hInside.1,hInside.2.1,?_⟩,coreSeg,
    ne_of_gt (C.determinant_positive i)⟩
  have hg := C.gap_positive i
  have hm : C.coreParameter i*(C.lowerGap i+C.upperGap i)=C.lowerGap i :=
    div_mul_cancel₀ _ (ne_of_gt (add_pos hg.1 hg.2))
  change lerp (C.coreParameter i) C.y0 C.y1 =
    C.laneHeight i (lerp (C.coreParameter i) C.c0 C.c1)
  rw [C.laneHeight_lerp]
  unfold lerp lowerGap upperGap at *
  nlinarith only [hm]

theorem crossing_unique (i : Fin n) {X : Point R}
    (hl : OpenSegment (C.laneLeft i) (C.laneRight i) X)
    (hc : OpenSegment C.coreBottom C.coreTop X) : X=C.crossing i := by
  obtain ⟨u,hu,hu',he⟩ := hc
  have hY := (C.lane_iff_height i X).mp hl |>.2.2
  rw [he] at hY
  change lerp u C.y0 C.y1=C.laneHeight i (lerp u C.c0 C.c1) at hY
  rw [C.laneHeight_lerp] at hY
  have Hg : 0<C.lowerGap i+C.upperGap i := add_pos (C.gap_positive i).1 (C.gap_positive i).2
  have hParam : u=C.coreParameter i := by
    unfold coreParameter
    apply (eq_div_iff (ne_of_gt Hg)).mpr
    unfold lowerGap upperGap lerp at *
    nlinarith only [hY]
  rw [he,hParam]
  rfl

theorem distinct_crossings : Function.Injective C.crossing := by
  intro i j h
  by_contra hn
  exact C.no_lane_meeting hn (C.crossing_proper i).1 (h.symm ▸ (C.crossing_proper j).1)

end Data
end Kuratowski.CorridorGeometry
