import Kuratowski.MarkedReturns
import Kuratowski.MarkedGrants
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)


theorem verified_budget (w : E → ℕ) (hw : ∀ e, 1≤w e) :
    P.fixedCost w + P.roomCost P.selection w ≤ weightedCount G w F :=
  P.weighted_budget P.grants P.selection w hw

#print axioms verified_budget
end
end Kuratowski.OnePart.Plan
