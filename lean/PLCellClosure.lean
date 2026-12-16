import RoomTapeClip

/-! The weak polyhedron of each nonempty signed PL cell is exactly the
closure of its open cell, including all endpoint contacts. Consequently a
strict geometric support of that cell is weakly supporting on the whole
closed cell, without postulating new contact inequalities. -/
namespace Kuratowski.PLCellClosure

open RoomTapeClip PLParabolaRoom RoomSignGeometry ParabolaCut DartSignRun
open DartInterior ClipFrontier

noncomputable def closedCell {I : Type} (f : Floor)
    (lines : I→AffineScalar Plane) (s : I→Bool) : Set Plane :=
  f.closedRoom ∩ ⋂ i, weak (lines i) (s i)

theorem closedCell_closed {I : Type} (f : Floor) (lines : I→AffineScalar Plane) (s : I→Bool) :
    IsClosed (closedCell f lines s) :=
  f.closedRoom_closed.inter (isClosed_iInter (fun i => weak_closed (lines i) (s i)))

theorem strict_in_weak (g : AffineScalar Plane) (b : Bool) :
    side g b ⊆ weak g b := by
  intro x hx
  cases b
  · exact le_of_lt ((RoomCut.side_false_iff g x).mp hx)
  · exact le_of_lt ((RoomCut.side_true_iff g x).mp hx)

theorem strictCell_subset {I : Type} (f : Floor) (lines : I→AffineScalar Plane) (s : I→Bool) :
    cell f.openRoom lines s ⊆ closedCell f lines s := by
  intro x hx
  refine ⟨f.open_subset_closed hx.1,Set.mem_iInter.mpr fun i => ?_⟩
  exact strict_in_weak (lines i) (s i) (Set.mem_iInter.mp hx.2 i)

def blend (x y : Plane) (t : ℝ) : Plane := (1-t) • x+t • y

theorem blend_continuous (x y : Plane) : Continuous (blend x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem strict_weighted {t a b x y : ℝ} (ht : 0<t) (hT : t≤1)
    (hx : x≤a) (hy : y<b) : (1-t)*x+t*y < (1-t)*a+t*b :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hT))
    (mul_lt_mul_of_pos_left hy ht)

theorem loose_strict_floor {f : Floor} {x y : Plane} {t : ℝ}
    (hx : x∈f.closedRoom) (hy : y∈f.openRoom) (ht : 0<t) (hT : t≤1) :
    blend x y t∈f.openRoom := by
  have K (a : ℝ) : (1-t)*a+t*a=a := by ring
  have hL := strict_weighted ht hT hx.1 hy.1
  have hR := strict_weighted ht hT hx.2.1 hy.2.1
  have hU := strict_weighted ht hT hx.2.2.1 hy.2.2.1
  rw [K] at hL hR hU
  refine ⟨hL,hR,hU,?_⟩
  intro e he
  have H := strict_weighted ht hT (hx.2.2.2 e he) (hy.2.2.2 e he)
  have S : (1-t)*sec e x.1+t*sec e y.1=sec e (blend x y t).1 := by
    simp only [blend,sec,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  rw [S] at H
  exact H

theorem loose_strict_side (g : AffineScalar Plane) (b : Bool) {x y : Plane} {t : ℝ}
    (hx : x∈weak g b) (hy : y∈side g b) (ht : 0<t) (hT : t≤1) :
    blend x y t∈side g b := by
  have H := g.mixture x y (1-t) t (by ring)
  cases b
  · change g.value x≤0 at hx
    change g.value y<0 at hy
    change g.value (blend x y t)<0
    rw [blend,H]
    simpa using strict_weighted ht hT hx hy
  · change 0≤g.value x at hx
    change 0<g.value y at hy
    change 0<g.value (blend x y t)
    rw [blend,H]
    simpa using strict_weighted ht hT hx hy

theorem closure_strictCell {I : Type} (f : Floor) (lines : I→AffineScalar Plane) (s : I→Bool)
    (hne : (cell f.openRoom lines s).Nonempty) :
    closure (cell f.openRoom lines s)=closedCell f lines s := by
  apply Set.Subset.antisymm
  · exact closure_minimal (strictCell_subset f lines s) (closedCell_closed f lines s)
  · intro x hx
    obtain ⟨y,hy⟩ := hne
    have H : Set.MapsTo (blend x y) (Set.Ioc 0 1) (cell f.openRoom lines s) := by
      intro t ht
      refine ⟨loose_strict_floor hx.1 hy.1 ht.1 ht.2,Set.mem_iInter.mpr fun i => ?_⟩
      exact loose_strict_side (lines i) (s i) (Set.mem_iInter.mp hx.2 i)
        (Set.mem_iInter.mp hy.2 i) ht.1 ht.2
    have hZ : (0:ℝ)∈closure (Set.Ioc 0 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl,zero_le_one⟩
    have R := (H.closure (blend_continuous x y)) hZ
    simpa [blend] using R

theorem closed_weak_support {I : Type} (f : Floor) (lines : I→AffineScalar Plane) (s : I→Bool)
    (hne : (cell f.openRoom lines s).Nonempty) (e : Segment Plane)
    (h : ∀ x∈cell f.openRoom lines s,leftOf e x) :
    ∀ x∈closedCell f lines s, 0≤det (e.finish-e.start) (x-e.start) := by
  have C : IsClosed {x : Plane | 0≤det (e.finish-e.start) (x-e.start)} := by
    apply isClosed_le continuous_const
    unfold det
    fun_prop
  have H : cell f.openRoom lines s ⊆ {x : Plane | 0≤det (e.finish-e.start) (x-e.start)} :=
    fun x hx => (h x hx).le
  have G := closure_minimal H C
  rw [closure_strictCell f lines s hne] at G
  exact G

theorem closed_bound {I : Type} (f : Floor) (lines : I→AffineScalar Plane) (s : I→Bool) :
    ∃ M, ∀ x∈closedCell f lines s, -M≤x.1 ∧ x.1≤M := by
  refine ⟨|f.leftWall|+|f.rightWall|+1,?_⟩
  intro x hx
  have H₁ := hx.1.1
  have H₂ := hx.1.2.1
  constructor <;> linarith [neg_abs_le f.leftWall,le_abs_self f.rightWall,
    abs_nonneg f.leftWall,abs_nonneg f.rightWall]

end Kuratowski.PLCellClosure

#print axioms Kuratowski.PLCellClosure.closure_strictCell
#print axioms Kuratowski.PLCellClosure.closed_weak_support
