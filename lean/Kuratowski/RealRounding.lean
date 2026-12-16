import Kuratowski.RealPrices
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quadratic transfer for an arbitrary family of finite crossing lists.
Dickson's lemma gives an attained real minimum of the family, even if its
members have no prior bound on their lengths. Only the surgery comparison,
not the inhomogeneous Kuratowski mass, will be scaled. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {E : Type}

structure Tally (E : Type) where
  n : ℕ
  row : Fin n → Option E × Option E

namespace Tally

def unitFee (w : E→ℝ) (x : Option E × Option E) := x.1.elim 0 w * x.2.elim 0 w
def amount (T : Tally E) (w : E→ℝ) : ℝ := ∑ i, unitFee w (T.row i)

def profile (T : Tally E) (x : Option E × Option E) :=
  (Finset.univ.filter fun i => T.row i=x).card

def price [Fintype E] (w : E→ℝ) (c : Option E × Option E → ℕ) :=
  ∑ x, (c x : ℝ) * unitFee w x

theorem amount_eq [Fintype E] (T : Tally E) (w : E→ℝ) :
    T.amount w = price w T.profile := by
  unfold amount price
  rw [← Finset.sum_fiberwise Finset.univ T.row]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g:=fun _ => unitFee w x) (by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2])]
  rw [Finset.sum_const,nsmul_eq_mul]
  rfl

theorem fee_nonneg (w : E→ℝ) (hw : ∀ e, 0 ≤ w e) (x : Option E × Option E) :
    0 ≤ unitFee w x := by
  have hn (a : Option E) : 0 ≤ a.elim 0 w := by cases a; exact le_rfl; apply hw
  exact mul_nonneg (hn _) (hn _)

theorem nonneg (T : Tally E) (w : E→ℝ) (hw : ∀ e, 0 ≤ w e) : 0 ≤ T.amount w :=
  Finset.sum_nonneg fun _ _ => fee_nonneg w hw _

theorem mono [Fintype E] (w : E→ℝ) (hw : ∀ e, 0 ≤ w e) : Monotone (price w) := by
  intro c d h
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h x)) (fee_nonneg w hw x)

/-- A least bill need not use the same drawing at two different tariffs. -/
theorem least [Fintype E] {Y : Type*} (T : Y → Tally E) (y : Y)
    (w : E→ℝ) (hw : ∀ e, 0 ≤ w e) : ∃ d, ∀ b, (T d).amount w ≤ (T b).amount w := by
  let c : Y → Option E × Option E → ℕ := fun a => (T a).profile
  have wf := ((Set.isPWO_of_wellQuasiOrderedLE (Set.range c)).image_of_monotone
    (mono w hw)).isWF
  have hn : (price w '' Set.range c).Nonempty := ⟨_,Set.mem_image_of_mem _ (Set.mem_range_self y)⟩
  obtain ⟨a,⟨d,rfl⟩,hd⟩ := wf.min_mem hn
  refine ⟨d,fun b => ?_⟩
  rw [amount_eq,amount_eq]
  change price w (c d) ≤ price w (c b)
  rw [hd]
  exact wf.min_le hn (Set.mem_image_of_mem _ (Set.mem_range_self b))

theorem scaled_le (T : Tally E) {s : ℝ} (hs : 0≤s) {w u : E→ℝ} (hw : ∀ e, 0 ≤ w e)
    (h : ∀ e, s * w e ≤ u e) : s^2 * T.amount w ≤ T.amount u := by
  have step (a : Option E) : s * a.elim 0 w ≤ a.elim 0 u := by
    cases a with
    | none => simp
    | some e => exact h e
  have hn (a : Option E) : 0 ≤ s * a.elim 0 w := by
    apply mul_nonneg hs
    cases a; exact le_rfl; apply hw
  rw [amount,amount,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let a := (T.row i).1
  let b := (T.row i).2
  calc
    _ = (s * a.elim 0 w) * (s * b.elim 0 w) := by unfold unitFee; dsimp only [a,b]; ring
    _ ≤ _ := mul_le_mul (step a) (step b) (hn b) ((hn a).trans (step a))

theorem le_scaled (T : Tally E) {s : ℝ} {w u : E→ℝ} (hw : ∀ e, 0 ≤ w e)
    (h : ∀ e, w e ≤ s * u e) : T.amount w ≤ s^2 * T.amount u := by
  have step (a : Option E) : a.elim 0 w ≤ s * a.elim 0 u := by
    cases a with
    | none => simp
    | some e => exact h e
  have hn (a : Option E) : 0 ≤ a.elim 0 w := by cases a; exact le_rfl; apply hw
  rw [amount,amount,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let a := (T.row i).1
  let b := (T.row i).2
  calc
    _ ≤ (s * a.elim 0 u) * (s * b.elim 0 u) :=
      mul_le_mul (step a) (step b) (hn b) ((hn a).trans (step a))
    _ = _ := by unfold unitFee; dsimp only [a,b]; ring

end Tally

def scale (n : ℕ) (u : ℝ) := ⌈(n:ℝ)*u⌉₊
def round (n : ℕ) (w : E→ℝ) : E → ℕ := fun e => scale n (w e)
def coeTariff (p : E→ℕ) : E→ℝ := fun e => (p e : ℝ)

theorem step_lower (n : ℕ) (u : ℝ) : (n:ℝ)*u ≤ scale n u := Nat.le_ceil _

theorem step_upper (n : ℕ) {u : ℝ} (hu : 1≤u) :
    (scale n u:ℝ) ≤ ((n:ℝ)+1)*u := by
  rw [add_mul,one_mul]
  exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n)
    (zero_le_one.trans hu))).le.trans (add_le_add_right hu _)

theorem step_pos {n : ℕ} (hn : 1≤n) {u : ℝ} (hu : 1≤u) : 1 ≤ scale n u :=
  Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hn : 0 < (n:ℝ)) (zero_lt_one.trans_le hu))

theorem approx_le {a b : ℝ} (hb : 0≤b)
    (h : ∀ n : ℕ, 1 ≤ n → (n:ℝ)^2 * a ≤ ((n:ℝ)+2)^2 * b) : a ≤ b := by
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (max (8*b/(a-b)) 1)
  have hone : (1:ℝ) ≤ n := (le_max_right _ _).trans hn.le
  have hp := (div_lt_iff₀ (sub_pos.mpr h')).mp ((le_max_left _ _).trans_lt hn)
  have hk := h n (by exact_mod_cast hone)
  have hl := mul_lt_mul_of_pos_left hp (zero_lt_one.trans_le hone)
  have hm := mul_le_mul_of_nonneg_right hone hb
  nlinarith

theorem lift [Fintype E] {Y : Type*} (T : Y → Tally E) (w : E→ℝ)
    (hw : ∀ e, 1≤w e) (b : ℝ) (hb : 0≤b)
    (h : ∀ n : ℕ, 1≤n → ∃ d,
      (T d).amount (coeTariff (round n w)) ≤ ((n:ℝ)+2)^2 * b) :
    ∃ d, (T d).amount w ≤ b := by
  obtain ⟨d,_⟩ := h 1 le_rfl
  have hw' : ∀ e, 0≤w e := fun e => zero_le_one.trans (hw e)
  obtain ⟨x,hx⟩ := Tally.least T d w hw'
  refine ⟨x,approx_le hb (fun n hn => ?_)⟩
  obtain ⟨y,hy⟩ := h n hn
  exact (mul_le_mul_of_nonneg_left (hx y) (sq_nonneg _)).trans
    (((T y).scaled_le (Nat.cast_nonneg n) hw' (u:=coeTariff (round n w))
      (fun e => step_lower n _)).trans hy)

end
end Kuratowski.SupportCuts.Prices
#print axioms Kuratowski.SupportCuts.Prices.lift
