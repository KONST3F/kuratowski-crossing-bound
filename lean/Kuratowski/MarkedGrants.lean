import Kuratowski.MarkedBudget
import Kuratowski.MixedNodal
import Kuratowski.NodalNodal
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)

omit [Fintype E] in
theorem grants : P.Grants := ⟨P.mixed_nodal,P.nodal_nodal⟩

#print axioms grants
end
end Kuratowski.OnePart.Plan
