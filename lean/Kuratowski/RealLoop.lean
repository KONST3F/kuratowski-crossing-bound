import Kuratowski.RealScalars
import Kuratowski.LoopRestore
import ResumeGeometryThin

/-! Restoring isolated vertices and loops preserves every ordered
crossing pair. No loop can contribute to the Kuratowski sum. -/
namespace Kuratowski.SupportCuts.Prices
open PL Classical
noncomputable section

theorem loop_real
    (h : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.Loopless → Bound G Finset.univ)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (F : Finset E) : Bound G F := by
  intro w hw
  obtain ⟨D,hD⟩ := h _ (Loop.loopless G F) (fun e => w e.val) (fun e => hw e.val)
  obtain ⟨A,hA⟩ := ambient_real D
  obtain ⟨R,hR⟩ := Loop.restore G F A
  refine ⟨R,?_⟩
  have hc : R.realCost w = A.realCost w := by
    rw [Drawing.realCost_events,Drawing.realCost_events,hR]
    rfl
  have hm := native_real G (Loop.active G F) w hw
  have he : realWeightedCount G w (Loop.active G F) = realWeightedCount G w F := by
    unfold realWeightedCount Loop.active
    rw [kuratowskiSets_without_loops]
  exact ((hc.trans (hA w)).trans_le hD).trans (hm.trans_eq he)

end
end Kuratowski.SupportCuts.Prices
#print axioms Kuratowski.SupportCuts.Prices.loop_real
