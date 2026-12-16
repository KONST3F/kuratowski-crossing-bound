
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex, open sign cells and the precise open-line intersection criterion
used by the finite room Euler ledger. -/
namespace Kuratowski.RoomSignGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Finite I]

structure AffineScalar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  linear : E →L[ℝ] ℝ
  offset : ℝ

def AffineScalar.value (g : AffineScalar E) (x : E) : ℝ := g.linear x + g.offset

theorem AffineScalar.continuous (g : AffineScalar E) : Continuous g.value :=
  g.linear.continuous.add continuous_const

theorem AffineScalar.mixture (g : AffineScalar E) (x y : E) (a b : ℝ) (h : a+b=1) :
    g.value (a • x + b • y) = a*g.value x+b*g.value y := by
  simp only [AffineScalar.value,map_add,map_smul,smul_eq_mul]
  calc
    _ = a * (g.linear x) + b * (g.linear y) + (a+b)*g.offset := by rw [h,one_mul]
    _ = _ := by ring

theorem AffineScalar.step (g : AffineScalar E) (x v : E) (a : ℝ) :
    g.value (x + a • v) = g.value x + a*g.linear v := by
  simp only [AffineScalar.value,map_add,map_smul,smul_eq_mul]
  ring

def side (g : AffineScalar E) (positive : Bool) : Set E :=
  if positive then {x | 0 < g.value x} else {x | g.value x < 0}

theorem side_open (g : AffineScalar E) (pos : Bool) : IsOpen (side g pos) := by
  cases pos
  · exact isOpen_lt g.continuous continuous_const
  · exact isOpen_lt continuous_const g.continuous

theorem side_convex (g : AffineScalar E) (pos : Bool) : Convex ℝ (side g pos) := by
  cases pos with
  | false =>
    intro x hx y hy a b ha hb hab
    change g.value x < 0 at hx
    change g.value y < 0 at hy
    change g.value (a • x + b • y) < 0
    rw [g.mixture x y a b hab]
    by_cases h : a = 0
    · have h' : b=1 := by linarith
      simp only [h,zero_mul,zero_add,h',one_mul]
      exact hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm h)) hx)
        (mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy))
  | true =>
    intro x hx y hy a b ha hb hab
    change 0 < g.value x at hx
    change 0 < g.value y at hy
    change 0 < g.value (a • x + b • y)
    rw [g.mixture x y a b hab]
    by_cases h : a = 0
    · have h' : b=1 := by linarith
      simp only [h,zero_mul,zero_add,h',one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hx)
        (mul_nonneg hb (le_of_lt hy))

def cell (P : Set E) (lines : I → AffineScalar E) (sign : I → Bool) : Set E :=
  P ∩ ⋂ i, side (lines i) (sign i)

theorem cell_open (P : Set E) (hP : IsOpen P) (lines : I → AffineScalar E) (sign : I → Bool) :
    IsOpen (cell P lines sign) :=
  hP.inter (isOpen_iInter_of_finite (fun i => side_open (lines i) (sign i)))

omit [Finite I] in
theorem cell_convex (P : Set E) (hP : Convex ℝ P) (lines : I → AffineScalar E) (sign : I → Bool) :
    Convex ℝ (cell P lines sign) :=
  hP.inter (convex_iInter (fun i => side_convex (lines i) (sign i)))

/-- Any point of a nonempty open cell has a small open line interval in any
specified direction. The same interval supplies both possible directions. -/
theorem open_has_small_step (P : Set E) (hP : IsOpen P) {x : E} (hx : x∈P) (v : E) :
    ∃ eps : ℝ, 0<eps ∧ ∀ t : ℝ, |t|<eps → x+t • v ∈ P := by
  have H : Continuous fun t : ℝ => x+t • v :=
    (continuous_id.smul continuous_const).const_add x
  have h0 : (0:ℝ) ∈ (fun t : ℝ => x+t • v)⁻¹' P := by
    change x+(0:ℝ) • v ∈ P
    simpa using hx
  obtain ⟨eps,he,hB⟩ := Metric.mem_nhds_iff.mp ((hP.preimage H).mem_nhds h0)
  refine ⟨eps,he,fun t ht => hB ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht

theorem exists_one_side (P : Set E) (hP : IsOpen P) {x : E} (hx : x ∈ P)
    (g : AffineScalar E) {v : E} (hv : 0 < g.linear v) :
    (∃ y ∈ P, g.value y < 0) ∨ ∃ y ∈ P, 0 < g.value y := by
  by_cases hn : g.value x < 0
  · exact Or.inl ⟨x,hx,hn⟩
  · by_cases hp : 0 < g.value x
    · exact Or.inr ⟨x,hx,hp⟩
    · have hz : g.value x = 0 := by linarith
      obtain ⟨eps,he,hB⟩ := open_has_small_step P hP hx v
      have hh : |eps/2| < eps := by rw [abs_of_pos (by linarith)]; linarith
      exact Or.inr ⟨x+(eps/2) • v,hB _ hh,by
        rw [g.step x v, hz,zero_add]
        exact mul_pos (by linarith) hv⟩

theorem both_sides_iff_line_hits (P : Set E) (hO : IsOpen P) (hV : Convex ℝ P)
    (g : AffineScalar E) {v : E} (hv : 0 < g.linear v) :
    ((∃ x ∈ P, g.value x < 0) ∧ (∃ y ∈ P, 0 < g.value y)) ↔
      ∃ z ∈ P, g.value z = 0 := by
  constructor
  · rintro ⟨⟨x,hx,hn⟩,⟨y,hy,hp⟩⟩
    let theta := -g.value x/(g.value y-g.value x)
    have hden : 0 < g.value y-g.value x := by linarith
    have Hpos : 0 < theta := div_pos (by linarith) hden
    have Hlt : theta < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨(1-theta) • x + theta • y,hV hx hy (by linarith) Hpos.le (by ring),?_⟩
    have H : theta*(g.value y-g.value x) = -g.value x :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    rw [g.mixture x y (1-theta) theta (by ring)]
    nlinarith
  · rintro ⟨z,hz,h0⟩
    obtain ⟨eps,he,hB⟩ := open_has_small_step P hO hz v
    let δ := eps/2
    have hd : 0 < δ := by dsimp [δ]; linarith
    have hl : δ < eps := by dsimp [δ]; linarith
    have hn : |(-δ)| < eps := by rw [abs_neg,abs_of_pos hd]; exact hl
    have hp : |δ| < eps := by rw [abs_of_pos hd]; exact hl
    refine ⟨⟨z+(-δ) • v,hB _ hn,?_⟩,⟨z+δ • v,hB _ hp,?_⟩⟩
    · rw [g.step z v,h0,zero_add]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hv
    · rw [g.step z v,h0,zero_add]
      exact mul_pos hd hv

/-- All two-sided open sign cells are exactly the cells hit by the open cut
line. The geometric model may now identify that line in the room with the
open segment between its two boundary ports. -/
theorem cell_cut_criterion (P : Set E) (hO : IsOpen P) (hV : Convex ℝ P)
    (old : I → AffineScalar E) (s : I → Bool) (g : AffineScalar E)
    {v : E} (hv : 0 < g.linear v) :
    ((∃ x ∈ cell P old s, g.value x < 0) ∧ (∃ y ∈ cell P old s, 0 < g.value y)) ↔
      ∃ z ∈ cell P old s, g.value z = 0 :=
  both_sides_iff_line_hits _ (cell_open P hO old s) (cell_convex P hV old s) g hv

end Kuratowski.RoomSignGeometry

#print axioms Kuratowski.RoomSignGeometry.cell_cut_criterion
