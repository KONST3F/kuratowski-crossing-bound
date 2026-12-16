
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RoomEuler

/-! Sweeping distinct crossing parameters through a single chord. The
first affine sign configuration and ordered old-line events produce every
open parameter interval, with no counting by premise. -/
namespace Kuratowski.RoomSweep

open RoomEuler

variable {I : Type} [DecidableEq I]

def finish (s : I → Bool) : List I → I → Bool
  | [] => s
  | i :: is => finish (flip s i) is

theorem finish_fixed (s : I → Bool) (qs : List I) (i : I) (hi : i ∉ qs) :
    finish s qs i = s i := by
  induction qs generalizing s with
  | nil => rfl
  | cons j js ih =>
    exact (ih (flip s j) (fun h => hi (List.mem_cons_of_mem _ h))).trans
      (flip_else s (fun h => hi (List.mem_cons.mpr (Or.inl h))))

theorem finish_at (s : I → Bool) (qs : List I) (i : I) (hN : qs.Nodup) :
    finish s qs i = if i ∈ qs then !s i else s i := by
  induction qs generalizing s with
  | nil => simp [finish]
  | cons j js ih =>
    have ⟨hn,hN'⟩ := List.nodup_cons.mp hN
    by_cases h : i = j
    · subst j
      rw [finish,finish_fixed _ _ _ hn,flip_at]
      simp
    · rw [finish,ih _ hN',flip_else _ h]
      simp [h]

noncomputable def stateAt (s : I → Bool) (tau : I → ℝ) (crossed : List I) (x : ℝ) : I → Bool :=
  finish s (crossed.filter (fun i => decide (tau i < x)))

theorem stateAt_slot (s : I → Bool) (tau : I → ℝ) (crossed : List I) (x : ℝ)
    (hN : crossed.Nodup) (i : I) :
    stateAt s tau crossed x i =
      if i ∈ crossed ∧ tau i < x then !s i else s i := by
  rw [stateAt,finish_at _ _ _ (List.filter_sublist.nodup hN)]
  simp

/-- A sorted event list never changes a later line before an earlier line. -/
theorem stateAt_in_trace (s : I → Bool) (tau : I → ℝ) (crossed : List I) (x : ℝ)
    (hOrder : crossed.Pairwise (fun i j => tau i < tau j)) :
    stateAt s tau crossed x ∈ trace s crossed := by
  induction crossed generalizing s with
  | nil => exact List.mem_cons_self
  | cons i is ih =>
    have ⟨hh,hTail⟩ := List.pairwise_cons.mp hOrder
    by_cases hf : tau i < x
    · have hEq : stateAt s tau (i::is) x = stateAt (flip s i) tau is x := by
        simp [stateAt,hf,finish]
      rw [hEq,trace]
      exact List.mem_cons_of_mem _ (ih _ hTail)
    · have H : is.filter (fun j => decide (tau j < x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have h₁ := hh j hj
        simp only [decide_eq_true_eq]
        exact fun h => hf (lt_trans h₁ h)
      have hEq : stateAt s tau (i::is) x = s := by
        simp [stateAt,hf,finish,H]
      rw [hEq,trace]
      exact List.mem_cons_self

/-- Every trace state occurs at a strictly interior, non-event parameter.
This includes the first and last open segments. -/
theorem trace_realized (s : I → Bool) (tau : I → ℝ) (crossed : List I)
    (lo hi : ℝ) (hL : lo<hi) (hIn : ∀ i ∈ crossed, lo < tau i ∧ tau i < hi)
    (hOrder : crossed.Pairwise (fun i j => tau i < tau j)) {z : I → Bool}
    (hz : z ∈ trace s crossed) :
    ∃ t, lo<t ∧ t<hi ∧ (∀ i ∈ crossed, t ≠ tau i) ∧ stateAt s tau crossed t = z := by
  induction crossed generalizing s lo with
  | nil =>
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨(lo+hi)/2,by linarith,by linarith,by simp,rfl⟩
  | cons i is ih =>
    have ⟨hh,hTail⟩ := List.pairwise_cons.mp hOrder
    have H := hIn i List.mem_cons_self
    obtain (rfl | hz) := List.mem_cons.mp hz
    · let t := (lo+tau i)/2
      have hLT : t < tau i := by dsimp [t]; linarith [H.1]
      have hAll (j : I) (hj : j ∈ i::is) : t < tau j := by
        obtain (rfl | hj) := List.mem_cons.mp hj
        · exact hLT
        · exact lt_trans hLT (hh j hj)
      refine ⟨t,by dsimp [t]; linarith [H.1],lt_trans hLT H.2,fun j hj => ne_of_lt (hAll j hj),?_⟩
      have Hnil : (i::is).filter (fun j => decide (tau j < t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        simp only [decide_eq_true_eq]
        exact not_lt_of_gt (hAll j hj)
      rw [stateAt,Hnil,finish]
    · have hIn' (j : I) (hj : j ∈ is) : tau i < tau j ∧ tau j < hi :=
        ⟨hh j hj,(hIn j (List.mem_cons_of_mem _ hj)).2⟩
      obtain ⟨t,ht,hu,hne,hMatch⟩ := ih (flip s i) (tau i) H.2 hIn' hTail hz
      refine ⟨t,lt_trans H.1 ht,hu,?_,?_⟩
      · intro j hj
        obtain (rfl | hj) := List.mem_cons.mp hj
        · exact ne_of_gt ht
        · exact hne _ hj
      · simpa [stateAt,ht,finish] using hMatch

theorem sweep_iff (s : I → Bool) (tau : I → ℝ) (crossed : List I)
    (lo hi : ℝ) (hL : lo<hi) (hIn : ∀ i ∈ crossed, lo < tau i ∧ tau i < hi)
    (hOrder : crossed.Pairwise (fun i j => tau i < tau j)) (z : I → Bool) :
    z ∈ trace s crossed ↔
      ∃ t, lo<t ∧ t<hi ∧ (∀ i ∈ crossed, t ≠ tau i) ∧ stateAt s tau crossed t = z := by
  constructor
  · exact trace_realized s tau crossed lo hi hL hIn hOrder
  · rintro ⟨t,hl,hh,hn,rfl⟩
    exact stateAt_in_trace s tau crossed t hOrder

/-- An affine old-line restriction changes sign exactly when moving through
its unique zero. For zero slope the signs are constant. The endpoint and
test parameters here are off the zeros. -/
theorem affine_sign_flip (a b lo t : ℝ) (h : lo < t)
    (hl : a*lo+b ≠ 0) (ht : a*t+b ≠ 0) (ha : a ≠ 0) :
    decide (0<a*t+b) =
      if lo < -b/a ∧ -b/a < t then !(decide (0<a*lo+b)) else decide (0<a*lo+b) := by
  let root := -b/a
  have H (x : ℝ) : a*x+b = a*(x-root) := by
    have H₀ : root*a = -b := div_mul_cancel₀ _ ha
    nlinarith
  have hL : lo ≠ root := by
    intro he
    apply hl
    rw [H,he,sub_self,mul_zero]
  have hT : t ≠ root := by
    intro he
    apply ht
    rw [H,he,sub_self,mul_zero]
  change decide (0<a*t+b) = if lo<root ∧ root<t
      then !(decide (0<a*lo+b)) else decide (0<a*lo+b)
  rw [H t,H lo]
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have S (x : ℝ) : 0 < a*(x-root) ↔ x < root := by
      rw [mul_pos_iff]
      constructor
      · intro p
        obtain (⟨hpos,h⟩ | ⟨hn,h⟩) := p
        · exact (lt_asymm ha' hpos).elim
        · linarith
      · intro p
        exact Or.inr ⟨ha',by linarith⟩
    rcases lt_or_gt_of_ne hL with he | he <;> rcases lt_or_gt_of_ne hT with hf | hf
    · simp [S,he,hf,not_lt_of_gt hf]
    · simp [S,he,hf,not_lt_of_gt hf]
    · exact (lt_asymm (lt_trans he h) hf).elim
    · simp [S,not_lt_of_gt he,not_lt_of_gt hf]
  · have S (x : ℝ) : 0 < a*(x-root) ↔ root < x := by
      rw [mul_pos_iff]
      constructor
      · intro p
        obtain (⟨hpos,h⟩ | ⟨hn,h⟩) := p
        · linarith
        · exact (lt_asymm ha' hn).elim
      · intro p
        exact Or.inl ⟨ha',by linarith⟩
    rcases lt_or_gt_of_ne hL with he | he <;> rcases lt_or_gt_of_ne hT with hf | hf
    · simp [S,not_lt_of_gt hf,not_lt_of_gt he]
    · simp [S,he,hf,not_lt_of_gt he]
    · exact (lt_asymm (lt_trans he h) hf).elim
    · simp [S,he,hf,not_lt_of_gt he]

end Kuratowski.RoomSweep

#print axioms Kuratowski.RoomSweep.sweep_iff
#print axioms Kuratowski.RoomSweep.affine_sign_flip
