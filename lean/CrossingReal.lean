import CrossingTheorem
import Kuratowski.RealTransfer
import Kuratowski.RealDoubles
import Kuratowski.RealActive

/-! Public real-weight endpoints. Real tariffs at least one are allowed on
every active edge; the other edge tariffs have no effect. -/
namespace Kuratowski.PL.Extremal
open SupportCuts
noncomputable section

/-- Weighted upper bound for every finite multigraph with real weights at least one. -/
theorem real_crossing_bound {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) :
    ∃ D : Drawing G Finset.univ, D.realCost w ≤ realWeightedCount G w Finset.univ :=
  Prices.transfer_real Zero.zeroBook markedBook
    (Prices.expand_real Twin.expand) (Prices.splice_real Rotation.Painted.splice_book)
    G Finset.univ w hw

/-- The bound is attained by a least-cost drawing for every real assignment
at least one on the active set. -/
theorem real_crossing_minimum {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (F : Finset E) (w : E → ℝ) (hw : ∀ e ∈ F, 1 ≤ w e) :
    ∃ D : Drawing G F, D.realCost w ≤ realWeightedCount G w F ∧
      ∀ T : Drawing G F, D.realCost w ≤ T.realCost w :=
  Prices.active_real (Prices.transfer_real Zero.zeroBook markedBook
    (Prices.expand_real Twin.expand) (Prices.splice_real Rotation.Painted.splice_book) G F) w hw

end
end Kuratowski.PL.Extremal

#print axioms Kuratowski.PL.Extremal.real_crossing_bound
#print axioms Kuratowski.PL.Extremal.real_crossing_minimum
