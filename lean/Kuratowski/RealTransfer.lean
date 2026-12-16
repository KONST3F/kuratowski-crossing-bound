import Kuratowski.RealInduction
import Kuratowski.RealLoop

/-! Disconnected unions, cut vertices and loops for the real-weighted estimate. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem loopless_real (z : ZeroBook) (m : MarkedBook) (expand : RExpand) (splice : RSplice)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    Bound G F := by
  suffices H : ∀ n : ℕ, ∀ S : Finset E, S.card = n → Bound G S from H _ F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard w hw
    by_cases hn : S.Nonempty
    · by_cases h : NoThin G S
      · exact decode_real hG w hw (block_real z m expand splice hG hn h w hw)
      unfold NoThin at h
      push Not at h
      obtain ⟨A,B,hu,hd,ha,hb,ht⟩ := h
      subst S
      rw [Finset.card_union_of_disjoint hd] at hcard
      have pa := Finset.card_pos.mpr ha
      have pb := Finset.card_pos.mpr hb
      obtain ⟨D₁,h₁⟩ := ih A.card (by omega) A rfl w hw
      obtain ⟨D₂,h₂⟩ := ih B.card (by omega) B rfl w hw
      obtain ⟨D,hD⟩ := real_thin hG A B hd ht w (fun e _ => hw e) D₁ D₂
      exact ⟨D,hD.trans ((add_le_add h₁ h₂).trans (disjoint_real G hd w hw))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      refine ⟨emptyDrawing G,Eq.trans_le ?_ (positive_mass G ∅ w hw)⟩
      simp [Drawing.realCost, emptyDrawing]

theorem transfer_real (z : ZeroBook) (m : MarkedBook) (expand : RExpand) (splice : RSplice)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (F : Finset E) :
    Bound G F :=
  loop_real (fun H hH => loopless_real z m expand splice H hH Finset.univ) G F

#print axioms loopless_real
#print axioms transfer_real
end
end Kuratowski.SupportCuts.Prices
