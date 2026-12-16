import WitnessParallel
import Kuratowski.MarkedContour

/-! Conditional terminal comparison. For different landing sectors
the primary comparison suffices and the tie bit is ignored. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def tie (x y : On P.D) : Bool :=
  if site P.D x = site P.D y then P.lamp x y else false

end
end Kuratowski.OnePart.Plan
