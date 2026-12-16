import Kuratowski.SharpExtremal
import Kuratowski.LoopRestore
import Kuratowski.SupportReady
import PLRealWeights

/-! Exact scope of the remaining geometric constructions. These reductions
are conditional; their explicit input propositions must be supplied by
separate theorems before the corresponding global statements can be used. -/
namespace Kuratowski.PL.Extremal
open Classical SupportCuts
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]

theorem weighted_of_constructions (M : MarkedBook) (X : Expand bookDevice)
    (S : Splice bookDevice) (G : Graph V E) (F : Finset E) : WeightedBound G F :=
  Loop.transfer (fun G hG => weighted_of_book M X S G hG) G F

theorem upper_of_constructions (M : MarkedBook) (X : Expand bookDevice)
    (S : Splice bookDevice) (G : Graph V E) :
    ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card :=
  unit_bound G (weighted_of_constructions M X S G Finset.univ)

theorem extremal_of_constructions (M : MarkedBook) (X : Expand bookDevice)
    (S : Splice bookDevice) (k : ℕ) :
    IsGreatest (spectrum k) k ∧ F k = k := by
  have h := greatest_of_upper (fun G => upper_of_constructions M X S G) k
  exact ⟨h,h.csSup_eq⟩

/-- The drawing in the marked core can be chosen before the weights,
also when the tariffs are real. -/
theorem real_core_of_marked (M : MarkedBook) (G : Graph V E) (hG : G.IsSimple)
    (hc : CoreBridges.ConnectedAfterTwo G Finset.univ) :
    ∃ D : Drawing G Finset.univ, ∀ w : E → ℝ, (∀ e, 1 ≤ w e) →
      D.realCost w ≤ realWeightedCount G w Finset.univ := by
  by_cases hn : ∀ S, ¬IsKuratowski G S
  · obtain ⟨D,hD⟩ := Zero.simple_two_connected G hG hc hn
    exact ⟨D,D.real_iff_nat_fixed.mpr (fun w _ => (cost_zero hD w).trans_le (Nat.zero_le _))⟩
  push Not at hn
  obtain ⟨_,k,Y,_⟩ := hn
  obtain ⟨D,hD⟩ := marked_of_book M G hG hc k Y
  exact ⟨D,D.real_iff_nat_fixed.mpr hD⟩

#print axioms weighted_of_constructions
#print axioms upper_of_constructions
#print axioms extremal_of_constructions
#print axioms real_core_of_marked
end
end Kuratowski.PL.Extremal
