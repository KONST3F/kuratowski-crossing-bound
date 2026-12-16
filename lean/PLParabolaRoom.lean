import FaceClip

/-! A polygonal room for the same selected real parabola ports. Its lower
chain consists of adjacent parabola secants; extra (nonterminal) breakpoints
between ports ensure all genuine chords remain strictly inside the piecewise
linear room. This never changes the placed chord segments. -/
namespace Kuratowski.PLParabolaRoom

open RoomSignGeometry ParabolaCut RoomCut DartSignRun DartInterior
abbrev Pair := ℝ×ℝ

def sec (e : Pair) (x : ℝ) : ℝ := (e.1+e.2)*x-e.1*e.2

noncomputable def lowerLine (e : Pair) : AffineScalar Plane where
  linear := ContinuousLinearMap.snd ℝ ℝ ℝ -
    (e.1+e.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
  offset := e.1*e.2

theorem lowerLine_eval (e : Pair) (x : Plane) :
    (lowerLine e).value x=x.2-sec e x.1 := by
  simp [lowerLine,AffineScalar.value,sec]
  ring

structure Floor where
  leftWall : ℝ
  rightWall : ℝ
  high : ℝ
  lower : List Pair

def Floor.openRoom (f : Floor) : Set Plane :=
  {x | f.leftWall<x.1 ∧ x.1<f.rightWall ∧ x.2<f.high ∧
    ∀ e∈f.lower, sec e x.1 < x.2}

def Floor.closedRoom (f : Floor) : Set Plane :=
  {x | f.leftWall≤x.1 ∧ x.1≤f.rightWall ∧ x.2≤f.high ∧
    ∀ e∈f.lower, sec e x.1 ≤ x.2}

theorem lower_open (lower : List Pair) :
    IsOpen {x : Plane | ∀ e∈lower, sec e x.1 < x.2} := by
  induction lower with
  | nil => simp
  | cons e es ih =>
    have H := side_open (lowerLine e) true
    have H' : IsOpen {x : Plane | sec e x.1<x.2} := by
      convert H using 1
      ext x
      change sec e x.1 < x.2 ↔ x ∈ side (lowerLine e) true
      rw [RoomCut.side_true_iff, lowerLine_eval, sub_pos]
    convert H'.inter ih with x
    simp

theorem lower_closed (lower : List Pair) :
    IsClosed {x : Plane | ∀ e∈lower, sec e x.1 ≤ x.2} := by
  induction lower with
  | nil => simp
  | cons e es ih =>
    have H : IsClosed {x : Plane | 0 ≤ (lowerLine e).value x} :=
      isClosed_le continuous_const (lowerLine e).continuous
    have H' : IsClosed {x : Plane | sec e x.1≤x.2} := by
      convert H using 1
      ext x
      simp only [Set.mem_ofPred_eq,lowerLine_eval,sub_nonneg]
    convert H'.inter ih with x
    simp

theorem lower_convex (lower : List Pair) :
    Convex ℝ {x : Plane | ∀ e∈lower, sec e x.1 < x.2} := by
  induction lower with
  | nil => simpa using (convex_univ : Convex ℝ (Set.univ : Set Plane))
  | cons e es ih =>
    have H := side_convex (lowerLine e) true
    have H' : Convex ℝ {x : Plane | sec e x.1<x.2} := by
      convert H using 1
      ext x
      change sec e x.1 < x.2 ↔ x ∈ side (lowerLine e) true
      rw [RoomCut.side_true_iff, lowerLine_eval, sub_pos]
    convert H'.inter ih with x
    simp

theorem Floor.openRoom_open (f : Floor) : IsOpen f.openRoom :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter (lower_open f.lower)))

theorem Floor.closedRoom_closed (f : Floor) : IsClosed f.closedRoom :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter (lower_closed f.lower)))

theorem Floor.openRoom_convex (f : Floor) : Convex ℝ f.openRoom := by
  intro x hx y hy a b ha hb hab
  have P := (lower_convex f.lower) hx.2.2.2 hy.2.2.2 ha hb hab
  change f.leftWall < (a • x + b • y).1 ∧ (a • x + b • y).1 < f.rightWall ∧
    (a • x + b • y).2 < f.high ∧ _
  have hx' : f.leftWall<x.1 ∧ x.1<f.rightWall ∧ x.2<f.high := ⟨hx.1,hx.2.1,hx.2.2.1⟩
  have hy' : f.leftWall<y.1 ∧ y.1<f.rightWall ∧ y.2<f.high := ⟨hy.1,hy.2.1,hy.2.2.1⟩
  have F (t : ℝ) : a*t+b*t=t := by calc
    _ = (a+b)*t := by ring
    _ = _ := by rw [hab,one_mul]
  have C₁ := weighted_lt a b f.leftWall f.leftWall x.1 y.1 ha hb hab hx'.1 hy'.1
  have C₂ := weighted_lt a b x.1 y.1 f.rightWall f.rightWall ha hb hab hx'.2.1 hy'.2.1
  have C₃ := weighted_lt a b x.2 y.2 f.high f.high ha hb hab hx'.2.2 hy'.2.2
  rw [F] at C₁ C₂ C₃
  exact ⟨C₁,C₂,C₃,P⟩

theorem Floor.open_subset_closed (f : Floor) : f.openRoom ⊆ f.closedRoom := by
  intro x hx
  exact ⟨hx.1.le,hx.2.1.le,hx.2.2.1.le,fun e he => (hx.2.2.2 e he).le⟩

theorem Floor.open_interior_closed (f : Floor) : f.openRoom ⊆ interior f.closedRoom :=
  interior_maximal f.open_subset_closed f.openRoom_open

theorem sec_gap_at_knot (e : Pair) (x : ℝ) :
    x^2-sec e x=(x-e.1)*(x-e.2) := by
  unfold sec
  ring

theorem below_knot (e : Pair) (he : e.1<e.2) (x : ℝ)
    (hx : x ≤ e.1 ∨ e.2 ≤ x) : sec e x≤x^2 := by
  rw [← sub_nonneg,sec_gap_at_knot]
  obtain (h | h) := hx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (le_trans h he.le))
  · exact mul_nonneg (sub_nonneg.mpr (le_trans he.le h)) (sub_nonneg.mpr h)

theorem eq_at_knot_iff (e : Pair) (x : ℝ) :
    sec e x=x^2 ↔ x=e.1 ∨ x=e.2 := by
  rw [eq_comm,← sub_eq_zero,sec_gap_at_knot,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem affine_sec_diff_interpolation (u e : Pair) (a b x : ℝ) (hab : a<b)
    (hA : 0≤sec u a-sec e a) (hB : 0≤sec u b-sec e b)
    (hNonzero : sec u a-sec e a ≠ 0 ∨ sec u b-sec e b ≠ 0)
    (hx : a<x) (hX : x<b) : sec e x<sec u x := by
  have HH : (b-a)*(sec u x-sec e x) =
      (b-x)*(sec u a-sec e a)+(x-a)*(sec u b-sec e b) := by
    unfold sec
    ring
  have P : 0<(b-x)*(sec u a-sec e a)+(x-a)*(sec u b-sec e b) := by
    rcases hNonzero with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hX) (lt_of_le_of_ne hA h.symm))
        (mul_nonneg (sub_nonneg.mpr hx.le) hB)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hX.le) hA)
        (mul_pos (sub_pos.mpr hx) (lt_of_le_of_ne hB h.symm))
  rw [← HH] at P
  exact sub_pos.mp (pos_of_mul_pos_right P (sub_pos.mpr hab).le)

/-- Conditions are the exact finite check on an adjacent-knot list: no
terminal is strictly inside a listed adjacent interval, and dummy knots
ensure that the endpoint pair itself is never one listed interval. -/
structure Fits {H : ℝ} (f : Floor) (c : Chord H) : Prop where
  highEq : f.high=H
  leftFits : f.leftWall≤c.left
  rightFits : c.right≤f.rightWall
  ordered : ∀ e∈f.lower,e.1<e.2
  leftOutside : ∀ e∈f.lower,c.left≤e.1 ∨ e.2≤c.left
  rightOutside : ∀ e∈f.lower,c.right≤e.1 ∨ e.2≤c.right
  noOneSide : ∀ e∈f.lower,e≠(c.left,c.right)
  leftNeighbor : ∃ t, c.left<t ∧ t<c.right ∧ (c.left,t)∈f.lower
  rightNeighbor : ∃ t, c.left<t ∧ t<c.right ∧ (t,c.right)∈f.lower

theorem Fits.openChord_point {H : ℝ} {f : Floor} {c : Chord H} (h : Fits f c) {t : ℝ}
    (ht : c.left<t) (hT : t<c.right) : c.point t∈f.openRoom := by
  have Hcap := c.point_inside t ht hT
  have K : (c.point t).2 < H := Hcap.2
  refine ⟨lt_of_le_of_lt h.leftFits ht,lt_of_lt_of_le hT h.rightFits,
    by rw [h.highEq]; exact K,?_⟩
  intro e he
  change sec e t < sec (c.left,c.right) t
  have hA := below_knot e (h.ordered e he) c.left (h.leftOutside e he)
  have hB := below_knot e (h.ordered e he) c.right (h.rightOutside e he)
  have AL : sec (c.left,c.right) c.left=c.left^2 := by simp [sec]; ring
  have AR : sec (c.left,c.right) c.right=c.right^2 := by simp [sec]; ring
  refine affine_sec_diff_interpolation _ _ c.left c.right t c.proper
    (by rw [AL]; exact sub_nonneg.mpr hA) (by rw [AR]; exact sub_nonneg.mpr hB) ?_ ht hT
  by_contra hn
  push Not at hn
  obtain ⟨hL,hR⟩ := hn
  rw [AL,sub_eq_zero] at hL
  rw [AR,sub_eq_zero] at hR
  obtain (HL | HL) := (eq_at_knot_iff e c.left).mp hL.symm <;>
    obtain (HR | HR) := (eq_at_knot_iff e c.right).mp hR.symm
  · linarith [c.proper]
  · exact h.noOneSide e he (Prod.ext HL.symm HR.symm)
  · linarith [c.proper,h.ordered e he]
  · linarith [c.proper]

theorem Fits.only_openChord_point {H : ℝ} {f : Floor} {c : Chord H} (h : Fits f c) {x : Plane}
    (hx : x∈f.openRoom) (hZ : c.line.value x=0) :
    c.left<x.1 ∧ x.1<c.right ∧ x=c.point x.1 := by
  have hP := ClipFrontier.on_line_is_point c hZ
  obtain ⟨u,hu,hU,hUL⟩ := h.leftNeighbor
  obtain ⟨v,hv,hV,hVR⟩ := h.rightNeighbor
  refine ⟨?_ ,?_ ,hP⟩
  · have K := hx.2.2.2 (c.left,u) hUL
    rw [hP] at K
    have T : 0<(c.right-u)*(x.1-c.left) := by
      change sec (c.left,u) x.1 < sec (c.left,c.right) x.1 at K
      unfold sec at K
      nlinarith
    exact sub_pos.mp (pos_of_mul_pos_right T (sub_nonneg.mpr hU.le))
  · have K := hx.2.2.2 (v,c.right) hVR
    rw [hP] at K
    have T : 0<(v-c.left)*(c.right-x.1) := by
      change sec (v,c.right) x.1 < sec (c.left,c.right) x.1 at K
      unfold sec at K
      nlinarith
    exact sub_pos.mp (pos_of_mul_pos_right T (sub_nonneg.mpr hv.le))

/-- The same GenericRoom chord points now live in a genuine polyhedral room,
with the exact open line parameter interval. -/
theorem Fits.line_iff_open_segment {H : ℝ} {f : Floor} {c : Chord H} (h : Fits f c) (x : Plane) :
    x∈f.openRoom ∧ c.line.value x=0 ↔
      ∃ t, c.left<t ∧ t<c.right ∧ x=c.point t := by
  constructor
  · rintro ⟨hx,hz⟩
    exact ⟨x.1,h.only_openChord_point hx hz⟩
  · rintro ⟨t,ht,hu,rfl⟩
    exact ⟨h.openChord_point ht hu,c.point_value t⟩


/-- A checkable model for a lower chain in order. The wall knots belong to
the lower chain, and each wall interval is covered by one consecutive pair. -/
structure Shape (f : Floor) : Prop where
  width : f.leftWall<f.rightWall
  leftRoof : f.leftWall^2<f.high
  rightRoof : f.rightWall^2<f.high
  ordered : ∀ e∈f.lower, e.1<e.2
  leftEdge : ∃ v, (f.leftWall,v)∈f.lower
  rightEdge : ∃ u, (u,f.rightWall)∈f.lower
  cover : ∀ x, f.leftWall≤x → x≤f.rightWall →
    ∃ e∈f.lower, e.1≤x ∧ x≤e.2
  noCrossKnot : ∀ e∈f.lower, ∀ q∈f.lower,
    (q.1≤e.1 ∨ e.2≤q.1) ∧ (q.2≤e.1 ∨ e.2≤q.2)

noncomputable def lowerEdge (e : Pair) : Segment Plane :=
  ⟨(e.1,e.1^2),(e.2,e.2^2)⟩
noncomputable def Floor.rightSide (f : Floor) : Segment Plane :=
  ⟨(f.rightWall,f.rightWall^2),(f.rightWall,f.high)⟩
noncomputable def Floor.roof (f : Floor) : Segment Plane :=
  ⟨(f.rightWall,f.high),(f.leftWall,f.high)⟩
noncomputable def Floor.leftSide (f : Floor) : Segment Plane :=
  ⟨(f.leftWall,f.high),(f.leftWall,f.leftWall^2)⟩
noncomputable def Floor.boundary (f : Floor) : List (Segment Plane) :=
  f.lower.map lowerEdge ++ [f.rightSide,f.roof,f.leftSide]

theorem Shape.max_floor {f : Floor} (h : Shape f) {e : Pair} (he : e∈f.lower) {x : ℝ}
    (hx : e.1≤x) (hX : x≤e.2) (q : Pair) (hq : q∈f.lower) :
    sec q x≤sec e x := by
  obtain ⟨H₁,H₂⟩ := h.noCrossKnot q hq e he
  have P₁ := below_knot q (h.ordered q hq) e.1 H₁
  have P₂ := below_knot q (h.ordered q hq) e.2 H₂
  have A : sec e e.1=e.1^2 := by unfold sec; ring
  have B : sec e e.2=e.2^2 := by unfold sec; ring
  have HH : (e.2-e.1)*(sec e x-sec q x) =
      (e.2-x)*(sec e e.1-sec q e.1)+(x-e.1)*(sec e e.2-sec q e.2) := by
    unfold sec
    ring
  have P : 0 ≤ (e.2-x)*(sec e e.1-sec q e.1)+(x-e.1)*(sec e e.2-sec q e.2) := by
    rw [A,B]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr P₁))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr P₂))
  rw [← HH] at P
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right P (sub_pos.mpr (h.ordered e he)))

theorem interval_weight {a b x : ℝ} (hab : a<b) (hx : a≤x) (hX : x≤b) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ a+t*(b-a)=x := by
  let t := (x-a)/(b-a)
  have hp := sub_pos.mpr hab
  refine ⟨t,div_nonneg (sub_nonneg.mpr hx) hp.le, (div_le_one hp).mpr (by linarith),?_⟩
  have hn := ne_of_gt hp
  dsimp [t]
  field_simp
  ring

theorem lowerEdge_hit (e : Pair) (he : e.1<e.2) {x : ℝ}
    (hx : e.1≤x) (hX : x≤e.2) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (x,sec e x)=(lowerEdge e).at t := by
  obtain ⟨t,ht,hT,hx⟩ := interval_weight he hx hX
  refine ⟨t,ht,hT,Prod.ext ?_ ?_⟩
  · simp only [lowerEdge, Segment.at,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith
  · simp only [lowerEdge, Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    rw [← hx]
    unfold sec
    ring

theorem Shape.frontier_covered {f : Floor} (h : Shape f) {x : Plane}
    (hx : x∈frontier f.closedRoom) : FaceClip.coversBy id f.boundary x := by
  have C : x∈f.closedRoom :=
    closure_eq_iff_isClosed.mpr f.closedRoom_closed ▸ frontier_subset_closure hx
  have nI : x∉interior f.closedRoom := hx.2
  have C₁ := C.1
  have C₂ := C.2.1
  have C₃ := C.2.2.1
  by_cases L : x.1=f.leftWall
  · obtain ⟨v,hv⟩ := h.leftEdge
    have H := C.2.2.2 (f.leftWall,v) hv
    rw [L] at H
    have H₀ : sec (f.leftWall,v) f.leftWall=f.leftWall^2 := by unfold sec; simp; ring
    rw [H₀] at H
    obtain ⟨t,ht,hT,htx⟩ := interval_weight h.leftRoof H C₃
    refine ⟨f.leftSide,by simp [Floor.boundary],1-t,by linarith,by linarith,Prod.ext ?_ ?_⟩
    · simp only [id_eq, Floor.leftSide,Segment.at,Prod.fst_add,Prod.smul_fst,smul_eq_mul]; linarith
    · simp only [id_eq, Floor.leftSide,Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; linarith
  by_cases R : x.1=f.rightWall
  · obtain ⟨u,hu⟩ := h.rightEdge
    have H := C.2.2.2 (u,f.rightWall) hu
    rw [R] at H
    have H₀ : sec (u,f.rightWall) f.rightWall=f.rightWall^2 := by unfold sec; simp; ring
    rw [H₀] at H
    obtain ⟨t,ht,hT,htx⟩ := interval_weight h.rightRoof H C₃
    refine ⟨f.rightSide,by simp [Floor.boundary],t,ht,hT,Prod.ext ?_ ?_⟩
    · simp only [id_eq, Floor.rightSide,Segment.at,Prod.fst_add,Prod.smul_fst,smul_eq_mul]; linarith
    · simp only [id_eq, Floor.rightSide,Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; linarith
  by_cases U : x.2=f.high
  · obtain ⟨t,ht,hT,htx⟩ := interval_weight h.width C₁ C₂
    refine ⟨f.roof,by simp [Floor.boundary],1-t,by linarith,by linarith,Prod.ext ?_ ?_⟩
    · simp only [id_eq, Floor.roof,Segment.at,Prod.fst_add,Prod.smul_fst,smul_eq_mul]; linarith
    · simp only [id_eq, Floor.roof,Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; linarith
  have H : ∃ q∈f.lower, x.2≤sec q x.1 := by
    by_contra HH
    push Not at HH
    exact nI (f.open_interior_closed ⟨lt_of_le_of_ne C₁ (Ne.symm L),
      lt_of_le_of_ne C₂ R,lt_of_le_of_ne C₃ U,HH⟩)
  obtain ⟨q,hq,hQ⟩ := H
  obtain ⟨e,he,hE,hE'⟩ := h.cover x.1 C₁ C₂
  have E := h.max_floor he hE hE' q hq
  have E' := C.2.2.2 e he
  have Y : x.2=sec e x.1 := le_antisymm (le_trans hQ E) E'
  obtain ⟨t,ht,hT,htx⟩ := lowerEdge_hit e (h.ordered e he) hE hE'
  refine ⟨lowerEdge e,List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩),t,ht,hT,?_⟩
  calc
    x = (x.1,sec e x.1) := Prod.ext rfl Y
    _ = _ := htx

theorem Shape.boundary_left {f : Floor} (h : Shape f) {x : Plane}
    (hx : x∈f.openRoom) {d : Segment Plane} (hd : d∈f.boundary) : leftOf d x := by
  simp only [Floor.boundary,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with ⟨e,he,rfl⟩ | rfl | rfl | rfl
  · have H := hx.2.2.2 e he
    have P := mul_pos (sub_pos.mpr (h.ordered e he)) (sub_pos.mpr H)
    unfold leftOf det
    simp only [lowerEdge,Prod.fst_sub,Prod.snd_sub]
    unfold sec at P
    nlinarith
  · have P := mul_pos (sub_pos.mpr h.rightRoof) (sub_pos.mpr hx.2.1)
    unfold leftOf det
    simp only [Floor.rightSide,Prod.fst_sub,Prod.snd_sub]
    nlinarith
  · have P := mul_pos (sub_pos.mpr h.width) (sub_pos.mpr hx.2.2.1)
    unfold leftOf det
    simp only [Floor.roof,Prod.fst_sub,Prod.snd_sub]
    nlinarith
  · have P := mul_pos (sub_pos.mpr h.leftRoof) (sub_pos.mpr hx.1)
    unfold leftOf det
    simp only [Floor.leftSide,Prod.fst_sub,Prod.snd_sub]
    nlinarith


end Kuratowski.PLParabolaRoom

#print axioms Kuratowski.PLParabolaRoom.Fits.line_iff_open_segment

#print axioms Kuratowski.PLParabolaRoom.Shape.frontier_covered
#print axioms Kuratowski.PLParabolaRoom.Shape.boundary_left
