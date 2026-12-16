import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-! The exact coefficient certificate for a fixed routing. Individual crossing and witness
identities index their edge supports. The theorem does not construct a drawing. -/
namespace Kuratowski.Coefficient
open scoped BigOperators
open Classical
noncomputable section
universe u v z q
variable {E : Type u} [DecidableEq E]

def monomial {R : Type v} [CommMonoid R] (x : E → R) (S : Finset E) : R :=
  ∏ e ∈ S, x e

def evaluate {R : Type v} [CommSemiring R] (B : Finset E)
    (a : Finset E → R) (x : E → R) : R :=
  ∑ S ∈ B.powerset, a S * monomial x S

theorem evaluate_supported (B T : Finset E) (hTB : T ⊆ B)
    (a : Finset E → ℕ) (N : ℕ) :
    evaluate B a (fun e => if e ∈ T then N else 0) =
      ∑ S ∈ T.powerset, a S * N ^ S.card := by
  unfold evaluate
  calc
    _ = ∑ S ∈ T.powerset, a S * monomial (fun e => if e ∈ T then N else 0) S := by
      symm
      apply Finset.sum_subset (Finset.powerset_mono.mpr hTB)
      intro S _ hs
      have h : ¬ S ⊆ T := fun ht => hs (Finset.mem_powerset.mpr ht)
      have hex : ∃ e, e ∈ S ∧ e ∉ T := by
        by_contra! hno
        exact h (fun e he => hno e he)
      obtain ⟨e, he, het⟩ := hex
      have hz : monomial (fun e => if e ∈ T then N else 0) S = 0 := by
        apply Finset.prod_eq_zero (i := e) he
        simp [het]
      rw [hz, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      have ht := Finset.mem_powerset.mp hS
      rw [show monomial (fun e => if e ∈ T then N else 0) S = ∏ e ∈ S, N from
        Finset.prod_congr rfl (fun e he => ite_eq_left (ht he))]
      rw [Finset.prod_const]

theorem evaluate_nat_iff (B : Finset E) (a b : Finset E → ℕ) :
    (∀ x, evaluate B a x ≤ evaluate B b x) ↔ (∀ S ⊆ B, a S ≤ b S) := by
  constructor
  · intro h T hTB
    by_contra! hbad
    let Q := T.powerset.erase T
    let N := (∑ S ∈ Q, b S)+1
    have hN : 0 < N := by simp [N]
    have hTin : T ∈ T.powerset := Finset.mem_powerset.mpr (fun _ h => h)
    have hrest :
        (∑ S ∈ Q, b S * N ^ S.card) < N ^ T.card := by
      apply Nat.lt_of_mul_lt_mul_left (a := N)
      calc
        N * (∑ S ∈ Q, b S * N ^ S.card) =
            ∑ S ∈ Q, b S * N ^ (S.card+1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [pow_succ]
          ac_rfl
        _ ≤ ∑ S ∈ Q, b S * N ^ T.card := by
          apply Finset.sum_le_sum
          intro S hs
          obtain ⟨hn, hu⟩ := Finset.mem_erase.mp hs
          have hp : S ⊂ T := (Finset.ssubset_iff_subset_ne).2
            ⟨Finset.mem_powerset.mp hu, hn⟩
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Finset.card_lt_card hp))
        _ = (∑ S ∈ Q, b S) * N ^ T.card := by rw [Finset.sum_mul]
        _ < N * N ^ T.card := by exact Nat.mul_lt_mul_of_pos_right (by simp [N]) (Nat.pow_pos hN)
    let w : E → ℕ := fun e => if e ∈ T then N else 0
    have hle := h w
    change evaluate B a (fun e => if e ∈ T then N else 0) ≤
      evaluate B b (fun e => if e ∈ T then N else 0) at hle
    rw [evaluate_supported B T hTB, evaluate_supported B T hTB] at hle
    have ha : a T * N ^ T.card ≤ ∑ S ∈ T.powerset, a S * N ^ S.card :=
      Finset.single_le_sum (f := fun S => a S * N ^ S.card) (fun _ _ => Nat.zero_le _) hTin
    have hb : (∑ S ∈ T.powerset, b S * N ^ S.card) < a T * N ^ T.card := by
      rw [← Finset.sum_erase_add _ _ hTin]
      have hcombine := Nat.add_lt_add_right hrest (b T * N ^ T.card)
      calc
        _ < N ^ T.card + b T * N ^ T.card := hcombine
        _ = (b T+1)*N^T.card := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ hbad
    exact (Nat.not_lt_of_ge (ha.trans hle)) hb
  · intro h x
    unfold evaluate
    apply Finset.sum_le_sum
    intro S hS
    exact Nat.mul_le_mul_right _ (h S (Finset.mem_powerset.mp hS))

variable {I : Type v} {J : Type z}

def occurrence (A : Finset I) (X : I → Finset E) (S : Finset E) : ℕ :=
  (A.filter fun i => S ⊆ X i).card

def score {R : Type q} [CommSemiring R] (A : Finset I) (X : I → Finset E)
    (w : E → R) : R :=
  ∑ i ∈ A, monomial w (X i)

/-- The coefficient of the weight shift indexed by S is exactly its support occurrence. -/
theorem score_expand {R : Type*} [CommSemiring R]
    (B : Finset E) (A : Finset I) (X : I → Finset E)
    (hX : ∀ i ∈ A, X i ⊆ B) (x : E → R) :
    score A X (fun e => x e + 1) = evaluate B (fun S => (occurrence A X S : R)) x := by
  simp only [score, monomial, Finset.prod_add_one, evaluate]
  calc
    _ = ∑ i ∈ A, ∑ S ∈ B.powerset, if S ⊆ X i then ∏ e ∈ S, x e else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (hX i hi), h⟩, And.right⟩
    _ = ∑ S ∈ B.powerset, ∑ i ∈ A, if S ⊆ X i then ∏ e ∈ S, x e else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter]
      simp [occurrence, nsmul_eq_mul]

theorem score_nat_shift_iff
    (B : Finset E) (A : Finset I) (X : I → Finset E) (D : Finset J) (Y : J → Finset E)
    (hX : ∀ i ∈ A, X i ⊆ B) (hY : ∀ i ∈ D, Y i ⊆ B) :
    (∀ x : E → ℕ, score A X (fun e => x e + 1) ≤ score D Y (fun e => x e + 1)) ↔
      (∀ S ⊆ B, occurrence A X S ≤ occurrence D Y S) := by
  simp only [score_expand B A X hX, score_expand B D Y hY, Nat.cast_id]
  exact evaluate_nat_iff B _ _

omit [DecidableEq E] in
theorem score_of_nat (A : Finset I) (X : I → Finset E) (w : E → ℕ) :
    score A X (fun e => (w e : ℝ)) = (↑(score (R := ℕ) A X w) : ℝ) := by
  simp [score, monomial, Nat.cast_sum, Nat.cast_prod]

theorem score_real_iff
    (B : Finset E) (A : Finset I) (X : I → Finset E) (D : Finset J) (Y : J → Finset E)
    (hX : ∀ i ∈ A, X i ⊆ B) (hY : ∀ i ∈ D, Y i ⊆ B) :
    (∀ w : E → ℝ, (∀ e, 1 ≤ w e) → score A X w ≤ score D Y w) ↔
      (∀ S ⊆ B, occurrence A X S ≤ occurrence D Y S) := by
  constructor
  · intro h
    apply (score_nat_shift_iff B A X D Y hX hY).mp
    intro x
    have hle := h (fun e => (x e + 1 : ℕ)) (fun e => by exact_mod_cast (Nat.succ_pos (x e)))
    rw [score_of_nat A X (fun e => x e + 1), score_of_nat D Y (fun e => x e + 1)] at hle
    exact_mod_cast hle
  · intro h w hw
    let x := fun e => w e - 1
    have hEq : w = fun e => x e + 1 := funext (fun e => (sub_add_cancel (w e) 1).symm)
    rw [hEq, score_expand B A X hX, score_expand B D Y hY]
    apply Finset.sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_right
    · change (occurrence A X S : ℝ) ≤ (occurrence D Y S : ℝ)
      exact_mod_cast h S (Finset.mem_powerset.mp hS)
    · apply Finset.prod_nonneg
      intro e _
      exact sub_nonneg.mpr (hw e)

theorem occurrence_vanishes
    (A : Finset I) (X : I → Finset E) (r : ℕ)
    (hX : ∀ i ∈ A, (X i).card ≤ r) (S : Finset E) (hS : r < S.card) :
    occurrence A X S = 0 := by
  unfold occurrence
  have hz : (A.filter fun i => S ⊆ X i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    exact (Nat.not_lt_of_ge ((Finset.card_le_card h).trans (hX i hi))) hS
  simp [hz]

@[simp] theorem occurrence_empty (A : Finset I) (X : I → Finset E) :
    occurrence A X ∅ = A.card := by simp [occurrence]

theorem score_pairs {R : Type*} [CommSemiring R] (A : Finset I) (P : I → E × E)
    (hP : ∀ i ∈ A, (P i).1 ≠ (P i).2) (w : E → R) :
    score A (fun i => {(P i).1,(P i).2}) w =
      ∑ i ∈ A, w (P i).1 * w (P i).2 := by
  unfold score
  apply Finset.sum_congr rfl
  intro i hi
  simp [monomial, Finset.prod_insert, hP i hi]

/-- Numerically the three fixed-drawing conditions are exactly coefficients of degrees 0,1,2.
The indexing sets A and D retain crossing-event and witness identities, even for equal supports. -/
theorem three_certificate
    (B : Finset E) (A : Finset I) (X : I → Finset E) (D : Finset J) (Y : J → Finset E)
    (hX : ∀ i ∈ A, X i ⊆ B) (hY : ∀ i ∈ D, Y i ⊆ B)
    (hsmall : ∀ i ∈ A, (X i).card ≤ 2) :
    (∀ w : E → ℝ, (∀ e, 1 ≤ w e) → score A X w ≤ score D Y w) ↔
      (occurrence A X ∅ ≤ occurrence D Y ∅) ∧
      (∀ e ∈ B, occurrence A X {e} ≤ occurrence D Y {e}) ∧
      (∀ e ∈ B, ∀ f ∈ B, e ≠ f → occurrence A X {e,f} ≤ occurrence D Y {e,f}) := by
  rw [score_real_iff B A X D Y hX hY]
  constructor
  · intro h
    refine ⟨h ∅ (Finset.empty_subset B), fun e he => h {e} (Finset.singleton_subset_iff.mpr he), ?_⟩
    intro e he f hf _
    exact h {e,f} (Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩)
  · rintro ⟨h0,h1,h2⟩ S hS
    by_cases h : 2 < S.card
    · rw [occurrence_vanishes A X 2 hsmall S h]
      exact Nat.zero_le _
    · have hsmall' : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hsmall' with hzero | hone | htwo
      · obtain rfl := Finset.card_eq_zero.mp hzero
        exact h0
      · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hone
        exact h1 e (hS (Finset.mem_singleton_self e))
      · obtain ⟨e,f,hef,rfl⟩ := Finset.card_eq_two.mp htwo
        exact h2 e (hS (Finset.mem_insert_self _ _)) f (hS (by simp)) hef

end
end Kuratowski.Coefficient
