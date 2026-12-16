import Kuratowski.SharpReduction
import Kuratowski.TwinExpand
import SpliceFinish

/-! The crossing theorem and exact extremal formula reduce to a single
native base construction on marked simple cores. This file does not
assert existence of that construction. -/
namespace Kuratowski.PL.Extremal
open SupportCuts
noncomputable section

theorem weighted_of_markedBook (M : MarkedBook)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (F : Finset E) :
    WeightedBound G F :=
  weighted_of_constructions M Twin.expand Rotation.Painted.splice_book G F

theorem upper_of_markedBook (M : MarkedBook)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card :=
  upper_of_constructions M Twin.expand Rotation.Painted.splice_book G

theorem extremal_of_markedBook (M : MarkedBook) (k : ℕ) :
    IsGreatest (spectrum k) k ∧ F k = k :=
  extremal_of_constructions M Twin.expand Rotation.Painted.splice_book k

#print axioms weighted_of_markedBook
#print axioms upper_of_markedBook
#print axioms extremal_of_markedBook
end
end Kuratowski.PL.Extremal
