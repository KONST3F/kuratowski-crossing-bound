
import DartContactAssembly
import Mathlib.Analysis.Convex.Hull

/-! Convex-room hull and frontier facts needed by the repeated clipping
invariant. Opposite witness points are pushed to actual boundary vertices,
not added as an assumed midpoint-order condition. -/
namespace Kuratowski.FaceHull

open ParabolaCut DartSignRun DartInterior RoomSignGeometry BoundaryEmitter DartContactAssembly
variable {D : Type}

/-- A horizontally bounded closed planar set lies in the convex hull of
any set whose convex hull covers its whole frontier. The proof brackets a
point between the two extremal points of a horizontal line, without a
polygon or differentiability assumption. -/
theorem subset_convexHull_of_frontier (C W : Set Plane) (hClosed : IsClosed C)
    (M : ℝ) (hBound : ∀ x∈C, -M≤x.1 ∧ x.1≤M)
    (hFrontier : frontier C ⊆ convexHull ℝ W) :
    C ⊆ convexHull ℝ W := by
  intro x hx
  let ray := fun t : ℝ => x+t • ((1:ℝ), (0:ℝ))
  have hRay : Continuous ray := (continuous_id.smul continuous_const).const_add x
  let ts := ray ⁻¹' C
  have t0 : (0:ℝ)∈ts := by
    change x+(0:ℝ) • ((1:ℝ), (0:ℝ))∈C
    simpa using hx
  have tC : IsClosed ts := hClosed.preimage hRay
  have lower : BddBelow ts := by
    refine ⟨-M-x.1,fun t ht => ?_⟩
    have H := (hBound _ ht).1
    change -M≤x.1+t*1 at H
    linarith
  have upper : BddAbove ts := by
    refine ⟨M-x.1,fun t ht => ?_⟩
    have H := (hBound _ ht).2
    change x.1+t*1≤M at H
    linarith
  let l := sInf ts
  let r := sSup ts
  have hl : l∈ts := tC.csInf_mem ⟨0,t0⟩ lower
  have hr : r∈ts := tC.csSup_mem ⟨0,t0⟩ upper
  have hL : l≤0 := csInf_le lower t0
  have hR : 0≤r := le_csSup upper t0
  have frontierL : ray l∈frontier C := by
    refine ⟨hClosed.closure_eq.symm ▸ hl,?_⟩
    intro hi
    obtain ⟨eps,he,hStep⟩ := open_has_small_step _ isOpen_interior hi ((1:ℝ),(0:ℝ))
    have hNeg : |-(eps/2)|<eps := by
      rw [abs_neg,abs_of_pos (by linarith)]
      linarith
    have HH : ray (l-eps/2) ∈ interior C := by
      have K := hStep (-(eps/2)) hNeg
      change x+(l-eps/2) • ((1:ℝ),(0:ℝ))∈interior C
      simpa only [ray,sub_eq_add_neg,add_smul,add_assoc] using K
    have H : l≤l-eps/2 := csInf_le lower (interior_subset HH : ray (l-eps/2)∈C)
    linarith
  have frontierR : ray r∈frontier C := by
    refine ⟨hClosed.closure_eq.symm ▸ hr,?_⟩
    intro hi
    obtain ⟨eps,he,hStep⟩ := open_has_small_step _ isOpen_interior hi ((1:ℝ),(0:ℝ))
    have hPos : |eps/2|<eps := by
      rw [abs_of_pos (by linarith)]
      linarith
    have HH : ray (r+eps/2) ∈ interior C := by
      have K := hStep (eps/2) hPos
      change x+(r+eps/2) • ((1:ℝ),(0:ℝ))∈interior C
      simpa only [ray,add_smul,add_assoc] using K
    have H : r+eps/2≤r := le_csSup upper (interior_subset HH : ray (r+eps/2)∈C)
    linarith
  by_cases he : l=r
  · have eq : l=0 := by linarith
    simpa only [ray,eq,zero_smul,add_zero] using hFrontier frontierL
  · let a := r/(r-l)
    let b := -l/(r-l)
    have hD : 0<r-l := by
      have hl' : l<r := lt_of_le_of_ne (le_trans hL hR) he
      linarith
    have hA : 0≤a := div_nonneg hR hD.le
    have hB : 0≤b := div_nonneg (by linarith) hD.le
    have hab : a+b=1 := by
      dsimp [a,b]
      rw [← add_div]
      calc
        _ = (r-l)/(r-l) := by ring_nf
        _ = 1 := div_self (ne_of_gt hD)
    have hZ : a*l+b*r=0 := by
      dsimp [a,b]
      have hA := div_mul_cancel₀ r (ne_of_gt hD)
      have hB := div_mul_cancel₀ (-l) (ne_of_gt hD)
      have H : (r/(r-l)*l + -l/(r-l)*r)*(r-l) = 0 := by nlinarith
      exact (mul_eq_zero.mp H).resolve_right (ne_of_gt hD)
    have HM := (convex_convexHull ℝ W) (hFrontier frontierL) (hFrontier frontierR) hA hB hab
    have eq : a • ray l + b • ray r = x := by
      change a • (x+l • ((1:ℝ),(0:ℝ))) + b • (x+r • ((1:ℝ),(0:ℝ))) = x
      simp only [smul_add,smul_smul]
      calc
        _ = (a • x+b • x) + ((a*l) • ((1:ℝ),(0:ℝ))+(b*r) • ((1:ℝ),(0:ℝ))) := by
          abel
        _ = _ := by rw [← add_smul,← add_smul,hab,hZ,one_smul,zero_smul,add_zero]
    exact eq ▸ HM

def vertexCloud (physical : D→Segment Plane) (word : List D) : Set Plane :=
  {x | ∃ d∈word, x=(physical d).start}

theorem convex_nonpositive (g : AffineScalar Plane) :
    Convex ℝ {x | g.value x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change g.value x≤0 at hx
  change g.value y≤0 at hy
  change g.value (a • x+b • y)≤0
  rw [g.mixture x y a b hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

theorem convex_nonnegative (g : AffineScalar Plane) :
    Convex ℝ {x | 0 ≤ g.value x} := by
  intro x hx y hy a b ha hb hab
  change 0≤g.value x at hx
  change 0≤g.value y at hy
  change 0≤g.value (a • x+b • y)
  rw [g.mixture x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem opposite_actual_vertices (g : AffineScalar Plane) (physical : D→Segment Plane)
    (w : List D)
    {x y : Plane} (hx : x∈convexHull ℝ (vertexCloud physical w))
    (hy : y∈convexHull ℝ (vertexCloud physical w)) (hX : g.value x<0) (hY : 0<g.value y) :
    (∃ i∈w,g.value (physical i).start<0) ∧ (∃ j∈w,0<g.value (physical j).start) := by
  constructor
  · by_contra hn
    have H : vertexCloud physical w ⊆ {x | 0≤g.value x} := by
      rintro x ⟨i,hi,rfl⟩
      exact le_of_not_gt (fun hz => hn ⟨i,hi,hz⟩)
    exact (not_le_of_gt hX) (convexHull_min H (convex_nonnegative g) hx)
  · by_contra hn
    have H : vertexCloud physical w ⊆ {x | g.value x≤0} := by
      rintro y ⟨i,hi,rfl⟩
      exact le_of_not_gt (fun hz => hn ⟨i,hi,hz⟩)
    exact (not_le_of_gt hY) (convexHull_min H (convex_nonpositive g) hy)

theorem emits_given_vertex_sign (g : AffineScalar Plane) (physical : D→Segment Plane)
    (w : List D) (d : D) (hd : d∈w) (h : g.value (physical d).start≠0) :
    ∃ a∈emitBoundary g physical w, Atom.isMark a=false ∧ Atom.cutBit g a=sign g (physical d).start := by
  by_cases hS : AffineSubdivision.opposite (g.value (physical d).start) (g.value (physical d).finish)
  · let s := AffineSubdivision.takeFirst (physical d) (AffineSubdivision.root g (physical d))
    have hs : Atom.edge d s∈emit g d (physical d) := by
      rw [emit,ite_eq_left hS]
      exact List.mem_cons_self
    have hOff := emit_open_off g d (physical d) (Or.inl h) hs
    exact ⟨Atom.edge d s,List.mem_flatMap.mpr ⟨d,hd,hs⟩,rfl,
      s.mid_sign_from_start g hOff h⟩
  · have hs : Atom.edge d (physical d)∈emit g d (physical d) := by
      rw [emit,ite_eq_right hS,ite_eq_right h]
      exact List.mem_cons_self
    have hOff := emit_open_off g d (physical d) (Or.inl h) hs
    exact ⟨Atom.edge d (physical d),List.mem_flatMap.mpr ⟨d,hd,hs⟩,rfl,
      (physical d).mid_sign_from_start g hOff h⟩

/-- State supports the square-parabola or PL boundary model separately.
For an actual cut closed bounded room cell with full boundary cover,
exactly two reserve slots follow without a separate assumption about
opposite emitted dart bits. -/
theorem exactly_two_contacts_from_hull {H : ℝ} (p : Chord H) (physical : D→Segment Plane)
    (w : List D) (hOld : DartContactCount.Cyclic (fun a b => (physical a).finish=(physical b).start) w)
    (hne : ∀ d∈w, p.line.value (physical d).start≠0 ∨ p.line.value (physical d).finish≠0)
    (hDistinct : (parameters (emitBoundary p.line physical w)).Nodup) (sample : ℝ)
    (weakSupport : ∀ d∈w, ∀ t∈parameters (emitBoundary p.line physical w),
      0≤det ((physical d).finish-(physical d).start) (p.point t-(physical d).start))
    (strictSupport : ∀ d∈w, leftOf (physical d) (p.point sample))
    (C : Set Plane) (hC : IsClosed C) (M : ℝ) (hBd : ∀ x∈C, -M≤x.1 ∧ x.1≤M)
    (coverage : frontier C ⊆ convexHull ℝ (vertexCloud physical w))
    {x y : Plane} (hX : x∈C) (hY : y∈C) (hNeg : p.line.value x<0) (hPos : 0<p.line.value y) :
    ((emitBoundary p.line physical w).filterMap Atom.reserve?).length=2 := by
  have HH := subset_convexHull_of_frontier C (vertexCloud physical w) hC M hBd coverage
  obtain ⟨⟨d,hd,hD⟩,⟨e,he,hE⟩⟩ :=
    opposite_actual_vertices p.line physical w (HH hX) (HH hY) hNeg hPos
  obtain ⟨a,ha,hA,haBit⟩ := emits_given_vertex_sign p.line physical w d hd (ne_of_lt hD)
  obtain ⟨b,hb,hB,hbBit⟩ := emits_given_vertex_sign p.line physical w e he (ne_of_gt hE)
  apply exactly_two_emitted_contacts p physical w hOld hne hDistinct sample weakSupport strictSupport a b ha hb hA hB
  rw [haBit,hbBit]
  simp [sign,not_lt_of_gt hD,hE]

end Kuratowski.FaceHull

#print axioms Kuratowski.FaceHull.subset_convexHull_of_frontier
#print axioms Kuratowski.FaceHull.exactly_two_contacts_from_hull
