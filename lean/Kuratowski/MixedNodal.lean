import Kuratowski.MixedFive
import Kuratowski.MixedSixSlim

/-! Payment of a fixed mixed path against a nodal part.
Each actual charged leg lies in its own edge-set support, the mixed
part contributes precisely the prescribed trace, and no third part
can supply edges to the payment. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem mixed_nodal (C : P.Com) (r : P.Thread) (d : P.componentOf r ≠ .inl C)
    (hc : ¬Arrange.mixed P.D F C) (hr : MarkOf P.D (P.source r).val) :
    P.MixedGrant C r := by
  cases k
  · exact P.mixed_five d hc hr
  · exact P.mixed_six d hc hr

#print axioms mixed_nodal
end
end Kuratowski.OnePart.Plan
