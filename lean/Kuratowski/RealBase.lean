import Kuratowski.RealRecover
import Kuratowski.RealScalars

/-! Initial and terminal steps of the real-tariff block construction. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {F : Finset E}

omit [Fintype E] in
theorem decode_real (hG:G.Loopless) (w:E→ℝ) (hw:∀e,1≤w e) {k:ℝ} (h:RBook G F w k) :
    ∃ d : Drawing G F, d.realCost w ≤ k := by
  obtain ⟨D,hD⟩:=h
  let u:F→ℝ:=fun e=>w e.val
  obtain ⟨d,hd⟩:=ambient_real (D.drawing (native_loopless hG F))
  have h' := real_drawing_le (D.drawing (native_loopless hG F)) (active D) (cardSet D)
    (fun v => by rw [natural_bill]; exact D.cost_le _ v) u (fun e=>hw e.val)
  rw [real_bill] at h'
  exact ⟨d,(hd w).trans_le (h'.trans hD)⟩

theorem generate_real (z : ZeroBook) (m : MarkedBook) (G : Graph V E) (F : Finset E)
    (hG:G.Loopless) (hn:F.Nonempty) (hs : SimpleOn G F) (hc : ActiveThree G F)
    (w : E→ℝ) (hw : ∀ e,1 ≤ w e) : RBook G F w (realWeightedCount G w F) := by
  have simple := native_simple hG hs
  have conn := native_connected hc
  by_cases h : ∀ S, ¬IsKuratowski (native G F) S
  · have size : 2 ≤ Fintype.card (Vert G F) := by
      obtain ⟨e,he⟩ := hn
      let x : F := ⟨e,he⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_,_,simple.1 x⟩⟩
    obtain ⟨D,hD⟩ := z _ simple conn size h
    have : IsEmpty (Fin D.m) := ⟨fun i => (Nat.not_lt_zero i.val) (hD ▸ i.isLt)⟩
    refine ⟨D,Eq.trans_le ?_ (positive_mass G F w hw)⟩
    exact Finset.sum_of_isEmpty _
  push Not at h
  obtain ⟨_,k,X,_⟩ := h
  obtain ⟨D,hD⟩ := m _ simple conn k X
  exact ⟨D,(marked_real D hD (fun e => w e.val) (fun e => hw e.val)).trans (native_real G F w hw)⟩

#print axioms decode_real
#print axioms generate_real
end
end Kuratowski.SupportCuts.Prices
