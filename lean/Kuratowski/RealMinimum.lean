import Kuratowski.RealRounding

/-!
For fixed weights the best cost is attained by an actual PL drawing.
The geometric space of possible drawings need not be compact: it is
enough to count the multiplicities of the ordered crossing pairs.
-/
namespace Kuratowski.SupportCuts.Prices
open PL
noncomputable section
variable {V E : Type} {G : Graph V E} {F : Finset E}

def drawingTally (D : Drawing G F) : Tally E where
  n := D.crossings
  row i := (some (D.eventPair i).1, some (D.eventPair i).2)

/-- Even zero prices are allowed in the attainment statement alone. -/
theorem drawing_least [Fintype E] (D : Drawing G F) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ R : Drawing G F, ∀ T : Drawing G F, R.realCost w ≤ T.realCost w :=
  Tally.least drawingTally D w hw

theorem real_minimum [Fintype E] (h : Bound G F) (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) :
    ∃ D : Drawing G F, D.realCost w ≤ realWeightedCount G w F ∧
      ∀ T : Drawing G F, D.realCost w ≤ T.realCost w := by
  obtain ⟨S,hS⟩ := h w hw
  obtain ⟨D,hD⟩ := drawing_least S w (fun e => zero_le_one.trans (hw e))
  exact ⟨D,(hD S).trans hS,hD⟩

end
end Kuratowski.SupportCuts.Prices
#print axioms Kuratowski.SupportCuts.Prices.real_minimum
