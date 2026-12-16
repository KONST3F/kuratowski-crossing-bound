import Kuratowski.Fold
import Kuratowski.TwoStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex-cell geometry used by the simultaneous tree-side drawing.
A sign code chooses one side of each separator. These lemmas do not
assert that the JoinLog has been matched to exactly those sign codes. -/
namespace Kuratowski.PL.FoldCells
open Kuratowski.PL
open Kuratowski.PL.Fold
open Classical
noncomputable section

def chainLine (i : ℕ) (x : ℝ) : ℝ := ((2:ℝ)*i+1)*x-(i:ℝ)*(i+1)

theorem chain_step_line {n i : ℕ} (hi : i<n) {x : ℝ} (hl : (i:ℝ) ≤ x) (hh : x ≤ i+1) :
    chain n x=chainLine i x := by
  rw [chain_step hi hl hh]
  unfold chainLine
  ring

theorem chainLine_le_chain {n : ℕ} (hn : 0<n) (i : Fin n) {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ n) :
    chainLine i.val x ≤ chain n x := by
  obtain ⟨j,hj,hj'⟩ := index_slab hn hl hh
  rw [chain_step_line j.isLt hj hj']
  have hEq : chainLine j.val x-chainLine i.val x =
      ((j.val:ℝ)-i.val)*(2*x-((j.val:ℝ)+i.val+1)) := by
    unfold chainLine
    ring
  apply sub_nonneg.mp
  rw [hEq]
  rcases lt_trichotomy i.val j.val with h|h|h
  · have H : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    exact mul_nonneg (by linarith only [H]) (by linarith only [H,hj])
  · rw [h,sub_self,zero_mul]
  · have H : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [H]) (by linarith only [H,hj'])

/-- Convexity above the polygonal lower chain in its valid abscissa window.
A spoke from a strict cell center cannot touch the chain except at its
boundary port. -/
theorem affine_strictly_above {n : ℕ} (hn : 0<n) {a b : Plane}
    (hal : 0 ≤ a.1) (hah : a.1 ≤ n) (hbl : 0 ≤ b.1) (hbh : b.1 ≤ n)
    (ha : chain n a.1<a.2) (hb : chain n b.1 ≤ b.2) {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) :
    chain n (affine r a b).1 < (affine r a b).2 := by
  have h0 : 0 ≤ (affine r a b).1 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) hal) (mul_nonneg hr hbl)
  have h1 : (affine r a b).1 ≤ n := by
    have H := mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr hah)
    have H' := mul_nonneg hr (sub_nonneg.mpr hbh)
    change (1-r)*a.1+r*b.1 ≤ n
    linarith only [H,H']
  obtain ⟨i,hi,hi'⟩ := index_slab hn h0 h1
  rw [chain_step_line i.isLt hi hi']
  have hA := (chainLine_le_chain hn i hal hah).trans_lt ha
  have hB := (chainLine_le_chain hn i hbl hbh).trans hb
  have hp := mul_pos (sub_pos.mpr hr') (sub_pos.mpr hA)
  have hq := mul_nonneg hr (sub_nonneg.mpr hB)
  unfold chainLine affine at *
  dsimp only at *
  linarith only [hp,hq]

/-- With dummy extreme knots, no separator chord lies along the upper
cap. For ports strictly between the two extremes, even their endpoints
are strictly below the cap. -/
theorem chord_below_upper_cap {n a b : ℕ} (ha0 : 0<a) (haN : a<n) (hb0 : 0<b) (hbN : b<n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (affine r (Spokes.parabola a) (Spokes.parabola b)).2 <
      secant 0 n (affine r (Spokes.parabola a) (Spokes.parabola b)).1 := by
  have Hₐ : 0<(a:ℝ)*((n:ℝ)-a) := mul_pos (by exact_mod_cast ha0) (sub_pos.mpr (by exact_mod_cast haN))
  have Hᵦ : 0<(b:ℝ)*((n:ℝ)-b) := mul_pos (by exact_mod_cast hb0) (sub_pos.mpr (by exact_mod_cast hbN))
  have H : 0 < (1-r)*((a:ℝ)*((n:ℝ)-a))+r*((b:ℝ)*((n:ℝ)-b)) := by
    by_cases h : r=1
    · simpa [h] using Hᵦ
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hr' h)) Hₐ)
        (mul_nonneg hr Hᵦ.le)
  unfold affine Spokes.parabola secant
  dsimp only
  linarith only [H]

structure Cut where
  x : ℝ
  y : ℝ
  c : ℝ

def Cut.eval (C : Cut) (p : Plane) : ℝ := C.x*p.1+C.y*p.2+C.c

def Cut.side (C : Cut) (b : Bool) (p : Plane) : ℝ :=
  if b then C.eval p else -C.eval p

theorem Cut.eval_affine (C : Cut) (a b : Plane) (r : ℝ) :
    C.eval (affine r a b)=(1-r)*C.eval a+r*C.eval b := by
  unfold Cut.eval affine
  dsimp only
  ring

theorem Cut.side_affine (C : Cut) (s : Bool) (a b : Plane) (r : ℝ) :
    C.side s (affine r a b)=(1-r)*C.side s a+r*C.side s b := by
  cases s <;> simp only [Cut.side, Bool.false_eq_true, ite_false, ite_true]
  · rw [C.eval_affine]
    ring
  · exact C.eval_affine a b r

variable {ι : Type*}

def ClosedCell (C : ι→Cut) (σ : ι→Bool) (p : Plane) : Prop :=
  ∀ i, 0 ≤ (C i).side (σ i) p

def OpenCell (C : ι→Cut) (σ : ι→Bool) (p : Plane) : Prop :=
  ∀ i, 0 < (C i).side (σ i) p

theorem closed_star {C : ι→Cut} {σ : ι→Bool} {a b : Plane}
    (ha : ClosedCell C σ a) (hb : ClosedCell C σ b) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ClosedCell C σ (affine r a b) := by
  intro i
  rw [Cut.side_affine]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (ha i)) (mul_nonneg hr (hb i))

theorem open_star {C : ι→Cut} {σ : ι→Bool} {a b : Plane}
    (ha : OpenCell C σ a) (hb : ClosedCell C σ b) {r : ℝ} (hr : 0 ≤ r) (hr' : r<1) :
    OpenCell C σ (affine r a b) := by
  intro i
  rw [Cut.side_affine]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr') (ha i)) (mul_nonneg hr (hb i))

theorem different_cells_no_open_closed {C : ι→Cut} {σ τ : ι→Bool} {p : Plane}
    (hne : σ≠τ) (h : OpenCell C σ p) (h' : ClosedCell C τ p) : False := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hne (funext h))
  have hc := h i
  have hd := h' i
  cases hσ : σ i <;> cases hτ : τ i <;> simp [hσ,hτ,Cut.side] at hi hc hd
  all_goals linarith only [hc,hd]

/-- Distinct-cell stars may meet only at a shared boundary port. Their
centers and their open spokes are strictly inside separate sign cells. -/
theorem different_cell_spokes_meet_only_ports {C : ι→Cut} {σ τ : ι→Bool} {a b c d : Plane}
    (hne : σ≠τ) (ha : OpenCell C σ a) (hb : ClosedCell C σ b)
    (hc : OpenCell C τ c) (hd : ClosedCell C τ d)
    {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (meet : affine s a b=affine t c d) : s=1 ∧ t=1 := by
  have Hσ : ClosedCell C σ (affine s a b) := closed_star (fun i => (ha i).le) hb hs hs'
  have Hτ : ClosedCell C τ (affine t c d) := closed_star (fun i => (hc i).le) hd ht ht'
  constructor
  · by_contra h
    have H := open_star ha hb hs (lt_of_le_of_ne hs' h)
    rw [meet] at H
    exact different_cells_no_open_closed hne H Hτ
  · by_contra h
    have H := open_star hc hd ht (lt_of_le_of_ne ht' h)
    rw [← meet] at H
    exact different_cells_no_open_closed (Ne.symm hne) H Hσ

def separator (a b : Plane) : Cut :=
  ⟨a.2-b.2,b.1-a.1,(b.2-a.2)*a.1-(b.1-a.1)*a.2⟩

theorem separator_eval (a b x : Plane) :
    (separator a b).eval x=det (displacement a b) (displacement a x) := by
  unfold separator Cut.eval det displacement
  dsimp only
  ring

theorem separator_parabola (a b t : ℝ) :
    (separator (Spokes.parabola a) (Spokes.parabola b)).eval (Spokes.parabola t) =
       (b-a)*(t-a)*(t-b) := by
  rw [separator_eval]
  unfold Spokes.parabola det displacement
  dsimp only
  ring

/-- Other disjoint separators give the same strict sign to a boundary
pair and its join midpoint. This is the geometric ingredient needed
to identify the owning leaf cells in a reverse contraction log. -/
theorem midpoint_same_sign {C : Cut} {σ : Bool} {a b : Plane}
    (ha : 0<C.side σ a) (hb : 0<C.side σ b) :
    0<C.side σ (affine (1/2) a b) := by
  rw [C.side_affine]
  positivity


/-- Strict sign when a port lies between the separator endpoints. -/
theorem separator_inside {a b t : ℝ} (ha : a<t) (hb : t<b) :
    (separator (Spokes.parabola a) (Spokes.parabola b)).eval (Spokes.parabola t)<0 := by
  rw [separator_parabola]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr ha)) (sub_neg.mpr hb)

theorem separator_outside {a b t : ℝ} (hab : a<b) (h : t<a ∨ b<t) :
    0<(separator (Spokes.parabola a) (Spokes.parabola b)).eval (Spokes.parabola t) := by
  rw [separator_parabola,mul_assoc]
  apply mul_pos (sub_pos.mpr hab)
  rcases h with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hab))
  · exact mul_pos (sub_pos.mpr (hab.trans h)) (sub_pos.mpr h)

def Noninterleaving (a b c d : ℝ) : Prop :=
  ¬ ((a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b))

/-- With distinct endpoint parameters, two noninterleaving chords are
strictly separated by the line of either chord, except for the chord
on the line itself. -/
theorem noninterleaving_ends_same_sign {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d)
    (h : Noninterleaving a b c d) :
    ∃ σ : Bool,
      0<(separator (Spokes.parabola a) (Spokes.parabola b)).side σ (Spokes.parabola c) ∧
      0<(separator (Spokes.parabola a) (Spokes.parabola b)).side σ (Spokes.parabola d) := by
  rcases lt_or_gt_of_ne hac with hc|hc
  · rcases lt_or_gt_of_ne hbc with hb|hb
    · exact ⟨true,separator_outside hab (Or.inr hb),separator_outside hab (Or.inr (hb.trans hcd))⟩
    · rcases lt_or_gt_of_ne hbd with hd|hd
      · exact (h (Or.inl ⟨hc,hb,hd⟩)).elim
      · refine ⟨false,?_,?_⟩
        · change 0< - (separator (Spokes.parabola a) (Spokes.parabola b)).eval (Spokes.parabola c)
          exact neg_pos.mpr (separator_inside hc hb)
        · change 0< - (separator (Spokes.parabola a) (Spokes.parabola b)).eval (Spokes.parabola d)
          exact neg_pos.mpr (separator_inside (hc.trans hcd) hd)
  · rcases lt_or_gt_of_ne had with hd|hd
    · rcases lt_or_gt_of_ne hbd with hb|hb
      · exact ⟨true,separator_outside hab (Or.inl hc),separator_outside hab (Or.inr hb)⟩
      · exact (h (Or.inr ⟨hc,hd,hb⟩)).elim
    · exact ⟨true,separator_outside hab (Or.inl hc),separator_outside hab (Or.inl hd)⟩

/-- All of a new separator, including its midpoint, lies strictly on
one side of each previously inserted noninterleaving separator. Its
two endpoints and midpoint therefore have the same old sign code. -/
theorem new_separator_has_sign_code {c d : ℝ} (hcd : c<d) (A B : ι→ℝ)
    (hab : ∀ i, A i<B i) (hac : ∀ i, A i≠c) (had : ∀ i, A i≠d)
    (hbc : ∀ i, B i≠c) (hbd : ∀ i, B i≠d) (hn : ∀ i, Noninterleaving (A i) (B i) c d) :
    ∃ σ : ι→Bool, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      OpenCell (fun i => separator (Spokes.parabola (A i)) (Spokes.parabola (B i))) σ
        (affine s (Spokes.parabola c) (Spokes.parabola d)) := by
  have H (i : ι) := noninterleaving_ends_same_sign (hab i) hcd (hac i) (had i) (hbc i) (hbd i) (hn i)
  let σ : ι→Bool := fun i => (H i).choose
  refine ⟨σ,fun s hs hs' i => ?_⟩
  have ha := (H i).choose_spec.1
  have hb := (H i).choose_spec.2
  rw [Cut.side_affine]
  by_cases hh : s=1
  · subst s
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs' hh)) ha)
      (mul_nonneg hs hb.le)

end
end Kuratowski.PL.FoldCells

