import Kuratowski.FoldCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A new noninterleaving separator splits exactly one nonempty open cell.
Identifying the two resulting sides with named original vertex words and
their port cycle is still a separate combinatorial task. -/
namespace Kuratowski.PL.FoldCells
open Kuratowski.PL
open Kuratowski.PL.Fold
open Classical
noncomputable section

def HullInterior (n : ℕ) (p : Plane) : Prop :=
  0<p.1 ∧ p.1<n ∧ chain n p.1<p.2 ∧ p.2<secant 0 n p.1

def Region {ι : Type*} (n : ℕ) (C : ι→Cut) (σ : ι→Bool) (p : Plane) : Prop :=
  HullInterior n p ∧ OpenCell C σ p

theorem hull_open (n : ℕ) : IsOpen {p : Plane | HullInterior n p} := by
  have hTop : Continuous (fun p : Plane => secant 0 n p.1) := by
    unfold secant
    exact (continuous_const.mul continuous_fst).sub continuous_const
  change IsOpen ({p : Plane | 0<p.1} ∩ ({p : Plane | p.1<n} ∩
    ({p : Plane | chain n p.1<p.2} ∩ {p : Plane | p.2<secant 0 n p.1})))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt ((chain_continuous n).comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd hTop)))

theorem Cut.continuous_eval (C : Cut) : Continuous C.eval :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const

theorem Cut.continuous_side (C : Cut) (s : Bool) : Continuous (C.side s) := by
  cases s
  · exact C.continuous_eval.neg
  · exact C.continuous_eval

theorem signCell_open {ι : Type*} [Finite ι] (C : ι→Cut) (σ : ι→Bool) :
    IsOpen {p : Plane | OpenCell C σ p} := by
  rw [show {p : Plane | OpenCell C σ p} = ⋂ i, {p : Plane | 0<(C i).side (σ i) p} from by
    ext p
    simp [OpenCell]]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const ((C i).continuous_side (σ i)))

theorem region_open {ι : Type*} [Finite ι] (n : ℕ) (C : ι→Cut) (σ : ι→Bool) :
    IsOpen {p : Plane | Region n C σ p} :=
  (hull_open n).inter (signCell_open C σ)

theorem hull_chord {n a b : ℕ} (ha0 : 0<a) (hab : a+2 ≤ b) (hbN : b<n)
    {r : ℝ} (hr : 0<r) (hr' : r<1) :
    HullInterior n (affine r (Spokes.parabola a) (Spokes.parabola b)) := by
  have haR : (0:ℝ)<a := by exact_mod_cast ha0
  have hbR : (b:ℝ)<n := by exact_mod_cast hbN
  have hAB : (a:ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
  obtain ⟨hl,hh⟩ := TwoStar.affine_x_interval (a:=Spokes.parabola a) (b:=Spokes.parabola b) hAB hr.le hr'.le
  exact ⟨haR.trans_le hl,hh.trans_lt hbR,residual_chord_above hab hbN.le hr hr',
    chord_below_upper_cap ha0 (by omega) (by omega) hbN hr.le hr'.le⟩

theorem chain_ge_parabola {n : ℕ} (hn : 0<n) {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ n) :
    x^2 ≤ chain n x := by
  obtain ⟨i,hi,hi'⟩ := index_slab hn hl hh
  rw [chain_step_line i.isLt hi hi']
  apply sub_nonneg.mp
  have he : chainLine i x-x^2=(x-i.val)*(i.val+1-x) := by
    unfold chainLine
    ring
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hi')

/-- The portion of the separator line inside the hull is exactly its
open chord, not an unforeseen intersection with some other cell. -/
theorem separator_line_in_hull {n a b : ℕ} (hn : 0<n) (hab : a<b) {p : Plane}
    (hp : HullInterior n p)
    (hz : (separator (Spokes.parabola a) (Spokes.parabola b)).eval p=0) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ p=affine r (Spokes.parabola a) (Spokes.parabola b) := by
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  have hB : 0<(b:ℝ)-a := sub_pos.mpr hab'
  have he : (separator (Spokes.parabola a) (Spokes.parabola b)).eval p =
      ((b:ℝ)-a)*(p.2-secant a b p.1) := by
    unfold separator Spokes.parabola Cut.eval secant
    dsimp only
    ring
  have hY : p.2=secant a b p.1 := by
    rw [he] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hB.ne')
  have hf : p.1^2<(secant a b p.1) := by
    rw [← hY]
    exact (chain_ge_parabola hn hp.1.le hp.2.1.le).trans_lt hp.2.2.1
  have hp0 : 0 < (p.1-a)*(b-p.1) := by unfold secant at hf; nlinarith only [hf]
  have hL : (a:ℝ)<p.1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (h.trans hab'.le)))) hp0
  have hR : p.1<b := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hab'.le.trans h))
      (sub_nonpos.mpr h))) hp0
  let r := (p.1-a)/((b:ℝ)-a)
  have hr' : r<1 := (div_lt_one hB).mpr (by linarith only [hR])
  refine ⟨r,div_pos (sub_pos.mpr hL) hB,hr',?_⟩
  have hX : p.1=(affine r (Spokes.parabola a) (Spokes.parabola b)).1 := by
    unfold affine Spokes.parabola r
    dsimp only
    field_simp [hB.ne']
    ring
  exact Prod.ext hX (hY.trans ((congrArg (secant a b) hX).trans ((chord_y a b r).symm)))

theorem region_affine {ι : Type*} {n : ℕ} (hn : 0<n) {C : ι→Cut} {σ : ι→Bool} {a b : Plane}
    (ha : Region n C σ a) (hb : Region n C σ b) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Region n C σ (affine r a b) := by
  by_cases hh : r=1
  · simpa [hh,affine] using hb
  have h0 := lt_of_le_of_ne hr' hh
  have h1 := sub_pos.mpr h0
  have hl := add_pos_of_pos_of_nonneg (mul_pos h1 ha.1.1) (mul_nonneg hr hb.1.1.le)
  have hhL := mul_pos h1 (sub_pos.mpr ha.1.2.1)
  have hhR := mul_nonneg hr (sub_nonneg.mpr hb.1.2.1.le)
  have hCapL := mul_pos h1 (sub_pos.mpr ha.1.2.2.2)
  have hCapR := mul_nonneg hr (sub_nonneg.mpr hb.1.2.2.2.le)
  refine ⟨⟨hl,?_,affine_strictly_above hn ha.1.1.le ha.1.2.1.le hb.1.1.le hb.1.2.1.le
    ha.1.2.2.1 hb.1.2.2.1.le hr h0,?_⟩,
    open_star ha.2 (fun i => (hb.2 i).le) hr h0⟩
  · change (1-r)*a.1+r*b.1 < n
    linarith only [hhL,hhR]
  · unfold affine secant at *
    dsimp only at *
    linarith only [hCapL,hCapR]

private theorem between_signs {C : Cut} {p q : Plane} (hp : 0<C.eval p) (hq : C.eval q<0) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ C.eval (affine r p q)=0 := by
  have hd : 0<C.eval p-C.eval q := by linarith only [hp,hq]
  let r := C.eval p/(C.eval p-C.eval q)
  refine ⟨r,div_pos hp hd,(div_lt_one hd).mpr (by linarith only [hq]),?_⟩
  rw [C.eval_affine]
  unfold r
  field_simp [hd.ne']
  ring

/-- A proper noninterleaving separator can cut at most the one old cell
with its common sign code. -/
theorem unique_split_cell {ι : Type*} {n a b : ℕ} (hn : 0<n) (hab : a<b)
    {C : ι→Cut} {σ τ : ι→Bool}
    (hcode : ∀ t : ℝ, 0<t → t<1 →
      OpenCell C σ (affine t (Spokes.parabola a) (Spokes.parabola b)))
    {p q : Plane} (hp : Region n C τ p) (hq : Region n C τ q)
    (hpos : 0<(separator (Spokes.parabola a) (Spokes.parabola b)).eval p)
    (hneg : (separator (Spokes.parabola a) (Spokes.parabola b)).eval q<0) :
    σ=τ := by
  obtain ⟨r,hr,hr',he⟩ := between_signs hpos hneg
  have hcell := region_affine hn hp hq hr.le hr'.le
  obtain ⟨s,hs,hs',hsEq⟩ := separator_line_in_hull hn hab hcell.1 he
  by_contra hne
  apply different_cells_no_open_closed hne (hcode s hs hs')
  rw [← hsEq]
  exact fun i => (hcell.2 i).le

/-- A vertical nudge of a strictly interior point on a nonvertical
separator supplies centers on both sides, in the same old cell. -/
theorem both_sides {ι : Type*} [Finite ι] {n a b : ℕ} (hab : a<b)
    {C : ι→Cut} {σ : ι→Bool} {p : Plane}
    (hp : Region n C σ p)
    (hz : (separator (Spokes.parabola a) (Spokes.parabola b)).eval p=0) :
    (∃ p' : Plane, Region n C σ p' ∧ 0<(separator (Spokes.parabola a) (Spokes.parabola b)).eval p') ∧
    (∃ p' : Plane, Region n C σ p' ∧ (separator (Spokes.parabola a) (Spokes.parabola b)).eval p'<0) := by
  let m (d : ℝ) : Plane := (p.1,p.2+d)
  let U : Set ℝ := {d | Region n C σ (m d)}
  have hm : Continuous m := continuous_const.prodMk (continuous_const.add continuous_id)
  have hU : IsOpen U := hm.isOpen_preimage _ (region_open n C σ)
  have hZero : (0:ℝ)∈U := by change Region n C σ (p.1,p.2+0); simpa using hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU (0:ℝ) hZero
  have hP : ε/2∈U := hball (by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith only [hε] : 0<ε/2)]
    linarith only [hε])
  have hM : -(ε/2)∈U := hball (by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by linarith only [hε] : 0<ε/2)]
    linarith only [hε])
  have he (d : ℝ) : (separator (Spokes.parabola a) (Spokes.parabola b)).eval (m d)=
      (separator (Spokes.parabola a) (Spokes.parabola b)).eval p+((b:ℝ)-a)*d := by
    unfold separator Spokes.parabola Cut.eval m
    dsimp only
    ring
  have hB : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  refine ⟨⟨m (ε/2),hP,?_⟩,⟨m (-(ε/2)),hM,?_⟩⟩
  · rw [he,hz,zero_add]
    exact mul_pos hB (by linarith only [hε])
  · rw [he,hz,zero_add]
    exact mul_neg_of_pos_of_neg hB (by linarith only [hε])

/-- Inserting a separator with distinct noninterleaving endpoints and a
dummy between its own endpoints creates two sides in exactly one old
sign cell. The old and new vertex-word labels are not part of this theorem. -/
theorem exactly_one_cell_split {ι : Type*} [Finite ι] {n a b : ℕ}
    (ha0 : 0<a) (hab : a+2 ≤ b) (hbN : b<n)
    (A B : ι→ℝ) (hAB : ∀ i, A i<B i) (hAc : ∀ i, A i≠a) (hAd : ∀ i, A i≠b)
    (hBc : ∀ i, B i≠a) (hBd : ∀ i, B i≠b) (hN : ∀ i, Noninterleaving (A i) (B i) a b) :
    ∃! σ : ι→Bool,
      (∃ p : Plane, Region n (fun i => separator (Spokes.parabola (A i)) (Spokes.parabola (B i))) σ p ∧
        0<(separator (Spokes.parabola a) (Spokes.parabola b)).eval p) ∧
      (∃ q : Plane, Region n (fun i => separator (Spokes.parabola (A i)) (Spokes.parabola (B i))) σ q ∧
        (separator (Spokes.parabola a) (Spokes.parabola b)).eval q<0) := by
  have hn : 0<n := by omega
  have h' : a<b := by omega
  have habR : (a:ℝ)<b := by exact_mod_cast h'
  obtain ⟨σ,hσ⟩ := new_separator_has_sign_code habR A B hAB hAc hAd hBc hBd hN
  let mid := affine (1/2) (Spokes.parabola a) (Spokes.parabola b)
  have ha0' : 0 < (1:ℝ)/2 := by norm_num
  have ha1' : (1:ℝ)/2 < 1 := by norm_num
  have hMid : Region n (fun i => separator (Spokes.parabola (A i)) (Spokes.parabola (B i))) σ mid :=
    ⟨hull_chord ha0 hab hbN ha0' ha1',hσ _ ha0'.le ha1'.le⟩
  have hz : (separator (Spokes.parabola a) (Spokes.parabola b)).eval mid=0 := by
    rw [separator_eval]
    unfold mid displacement det Spokes.parabola affine
    dsimp only
    ring
  refine ⟨σ,both_sides h' hMid hz,?_⟩
  rintro τ ⟨⟨p,hp,hpos⟩,⟨q,hq,hneg⟩⟩
  exact (unique_split_cell hn h' (fun t ht ht' => hσ t ht.le ht'.le) hp hq hpos hneg).symm

end
end Kuratowski.PL.FoldCells

