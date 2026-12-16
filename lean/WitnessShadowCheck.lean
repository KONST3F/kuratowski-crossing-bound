import WitnessShadow

/-! No excluded four-terminal mixed link pair survives both test lane
orders. All checks use the old graph's labelled room coordinates. -/
namespace Kuratowski.OnePart.Mode
open CoreBridges FiniteWitness Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536
variable {k : Kind}

theorem checked (M : Mode k) (e f : k.Edge) : M.corridorTest e f := by
  cases M <;> fin_cases e <;> fin_cases f <;> decide +kernel

#print axioms checked

end
end Kuratowski.OnePart.Mode
