import Kuratowski.RealSurgery
import Kuratowski.RealRounding

/-! Quadratic surgery extension. Real edge prices are rounded upwards
after scaling by n. A pole tariff is rounded after scaling by n+1,
leaving room for every rounding error at either star. Each marked cost
is therefore inflated by at most (n+2)² before transfer back. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}

def bookTally (D : Decorated (native G F) Finset.univ) : Tally ↥F where
  n := D.m
  row i := ((D.read.a i).map Subtype.val, (D.read.b i).map Subtype.val)

theorem real_tally (D : Decorated (native G F) Finset.univ) (w : E→ℝ) :
    (bookTally D).amount (fun e => w e.val) = D.realBill (fun e => w e.val) := by
  unfold Tally.amount Decorated.realBill
  apply Finset.sum_congr rfl
  intro i _
  simp only [bookTally,Tally.unitFee]
  cases D.read.a i <;> cases D.read.b i <;> rfl

theorem cast_tally (D : Decorated (native G F) Finset.univ) (p : E→ℕ) :
    (bookTally D).amount (fun e => coeTariff p e.val) =
      (D.bill (fun e => p e.val) : ℝ) := by
  rw [real_tally,Decorated.bill,Decorated.realBill,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  cases D.read.a i <;> cases D.read.b i <;> simp [Pieces.ticket,coeTariff]

theorem bound_nonneg {w : E→ℝ} {k : ℝ} (hw : ∀ e, 1 ≤ w e)
    (h : RBook G F w k) : 0 ≤ k := by
  obtain ⟨D,hD⟩ := h
  rw [← real_tally] at hD
  exact ((bookTally D).nonneg _ (fun e => zero_le_one.trans (hw e.val))).trans hD

theorem inflated {w : E→ℝ} {u : E→ℕ} {k s : ℝ} (h : RBook G F w k)
    (hu : ∀ e∈F, (u e:ℝ) ≤ s*w e) :
    ∃ b : ℕ, bookDevice G F u b ∧ (b:ℝ) ≤ s^2 * k := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D.bill (fun e => u e.val),⟨D,le_rfl⟩,?_⟩
  rw [← cast_tally,← real_tally] at *
  apply le_trans _ (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
  exact (bookTally D).le_scaled (fun e => Nat.cast_nonneg _) (fun e => hu e.val e.property)

theorem produced {w : E→ℝ} {k : ℝ} (hw : ∀ e, 1 ≤ w e) (hk : 0 ≤ k)
    (h : ∀ n : ℕ, 1≤n → ∃ b : ℕ, bookDevice G F (round n w) b ∧
       (b:ℝ) ≤ ((n:ℝ)+2)^2*k) : RBook G F w k := by
  have H := lift (bookTally (G:=G) (F:=F)) (fun e => w e.val) (fun e => hw e.val) k hk
  suffices T : ∃ D, (bookTally (G:=G) (F:=F) D).amount (fun e => w e.val) ≤ k by
    obtain ⟨D,hD⟩ := T
    exact ⟨D,by rwa [← real_tally]⟩
  apply H
  intro n hn
  obtain ⟨b,⟨D,hD⟩,hb⟩ := h n hn
  refine ⟨D,?_⟩
  change (bookTally D).amount (fun e => coeTariff (round n w) e.val) ≤ _
  rw [cast_tally]
  exact (Nat.cast_le.mpr hD).trans hb

theorem rounded_le (n : ℕ) {w : E→ℝ} (hw : ∀ e, 1 ≤ w e) (e : E) :
    (round n w e : ℝ) ≤ ((n:ℝ)+2)*w e := by
  apply le_trans (step_upper n (hw e))
  exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hw e))

theorem merge_pos {w : E→ℝ} (hw : ∀ e, 1 ≤ w e) (a b e : E) : 1 ≤ merge a b w e := by
  rw [merge]
  split
  · linarith [hw a,hw b]
  · exact hw _

theorem expand_real (exp : Expand bookDevice) : RExpand := by
  intro V E _ _ G hG F hF a b ha hb hne hp w hw k H
  apply produced hw (bound_nonneg (merge_pos hw a b) H)
  intro n hn
  have hu : ∀ e ∈ F.erase b, (Bundles.weight (redirect a b) F (round n w) e : ℝ)
      ≤ ((n:ℝ)+2)*merge a b w e := by
    intro e he
    obtain ⟨heb,he⟩ := Finset.mem_erase.mp he
    by_cases h : e=a
    · subst e
      rw [weight_keep ha hb hne,Nat.cast_add,merge,ite_eq_left rfl,mul_add]
      exact add_le_add (rounded_le n hw _) (rounded_le n hw _)
    · rw [weight_else he h heb,merge,ite_eq_right h]
      exact rounded_le n hw _
  obtain ⟨x,hx,hb'⟩ := inflated H hu
  exact ⟨x,exp hG hF ha hb hne hp (round n w) (fun e _ => step_pos hn (hw e)) hx,hb'⟩

theorem star_round {w : E→ℝ} (hw : ∀ e, 1 ≤ w e) {s : V} {p : ℝ} (n : ℕ)
    (h : star G F w s ≤ p) : starWeight G F (round n w) s ≤ scale (n+1) p := by
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (step_lower _ _)
  rw [Nat.cast_add,Nat.cast_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [starWeight,Nat.cast_sum,star,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => step_upper n (hw e)

theorem virtual_pos {w : E→ℝ} (hw : ∀ e, 1 ≤ w e) {p : ℝ} (hp : 1 ≤ p)
    (e : Option E) : 1 ≤ virtual w p e := by
  cases e; exact hp; exact hw _

theorem virtual_round {w : E→ℝ} (hw : ∀ e, 1 ≤ w e) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (e : Option E) : (augmentedWeight (round n w) (scale (n+1) p) e : ℝ)
      ≤ ((n:ℝ)+2)*virtual w p e := by
  cases e with
  | none =>
    change (scale (n+1) p:ℝ) ≤ ((n:ℝ)+2)*p
    convert step_upper (n+1) hp using 1
    push_cast; ring
  | some e => exact rounded_le n hw e

theorem splice_real (splice : Splice bookDevice) : RSplice := by
  intro V E _ _ G hG Z w hF hw hls hrs hlt hrt p q hp hq hps hpt hqs hqt k₁ k₂ h₁ h₂
  apply produced hw (add_nonneg (bound_nonneg (virtual_pos hw hq) h₁)
    (bound_nonneg (virtual_pos hw hp) h₂))
  intro n hn
  obtain ⟨x,hx,hx'⟩ := inflated h₁ (fun e _ => virtual_round hw hq n e)
  obtain ⟨y,hy,hy'⟩ := inflated h₂ (fun e _ => virtual_round hw hp n e)
  refine ⟨x+y,splice hG Z (round n w) hF (fun e _ => step_pos hn (hw e)) hls hrs hlt hrt
    (step_pos (Nat.succ_pos n) hp) (step_pos (Nat.succ_pos n) hq)
    (star_round hw n hps) (star_round hw n hpt) (star_round hw n hqs) (star_round hw n hqt) hx hy,?_⟩
  rw [Nat.cast_add,mul_add]
  exact add_le_add hx' hy'

end
end Kuratowski.SupportCuts.Prices
#print axioms Kuratowski.SupportCuts.Prices.expand_real
#print axioms Kuratowski.SupportCuts.Prices.splice_real
