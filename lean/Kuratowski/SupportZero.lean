import Kuratowski.SupportTransfer
import Kuratowski.ZeroDrawing

/-! The zero-obstruction base is a theorem, not an input. -/
namespace Kuratowski.SupportCuts

theorem simple_zero : SimpleZero := by
  intro V E _ _ G hs hc hNo
  exact Zero.simple_two_connected G hs hc hNo

theorem weighted_of_marked (marked : SimpleMarked)
    (parallel : ParallelSurgery) (pole : PoleSurgery) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    PL.WeightedBound G F :=
  marked_zero_transfer simple_zero marked parallel pole sew G hG F

theorem unit_of_marked (marked : SimpleMarked)
    (parallel : ParallelSurgery) (pole : PoleSurgery) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) :
    ∃ D : PL.Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card :=
  unit_transfer simple_zero marked parallel pole sew G hG

#print axioms weighted_of_marked
#print axioms unit_of_marked
end Kuratowski.SupportCuts
