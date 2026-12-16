import FinalMarkedReduction
import ResumeGeometryMarked

/-! Public endpoints of the crossing theorem: no construction hypotheses. -/
namespace Kuratowski.PL.Extremal
open SupportCuts
noncomputable section

/-- Weighted upper bound for every finite multigraph with positive integer edge weights. -/
theorem weighted_crossing_bound {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (F : Finset E) : WeightedBound G F :=
  weighted_of_markedBook markedBook G F

/-- The drawing has at most as many crossings as Kuratowski subdivision edge sets. -/
theorem crossing_drawing {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card :=
  upper_of_markedBook markedBook G

/-- At every prescribed subdivision count, the greatest possible crossing number
exists and equals that count. -/
theorem crossing_extremal (k : ℕ) :
    IsGreatest (spectrum k) k ∧ F k = k :=
  extremal_of_markedBook markedBook k

/-- One fixed drawing works for all real weights at least one on simple cores. -/
theorem real_crossing_core {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (hG : G.IsSimple) (hc : CoreBridges.ConnectedAfterTwo G Finset.univ) :
    ∃ D : Drawing G Finset.univ, ∀ w : E → ℝ, (∀ e, 1 ≤ w e) →
      D.realCost w ≤ realWeightedCount G w Finset.univ :=
  real_core_of_marked markedBook G hG hc

end
end Kuratowski.PL.Extremal

#print axioms Kuratowski.SupportCuts.markedBook
#print axioms Kuratowski.PL.Extremal.weighted_crossing_bound
#print axioms Kuratowski.PL.Extremal.crossing_drawing
#print axioms Kuratowski.PL.Extremal.crossing_extremal
#print axioms Kuratowski.PL.Extremal.real_crossing_core
