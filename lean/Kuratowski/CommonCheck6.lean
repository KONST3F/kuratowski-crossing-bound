import Kuratowski.CommonFinite

/-! Kernel verification of the finite common-mark table. Each
slice fixes the anchor carrier and the first target site. -/
namespace Kuratowski.OnePart.Pass.Common
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000

private theorem six_0 : ∀ u : Site .K33, Slice (k:=.K33) (0,0) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_1 : ∀ u : Site .K33, Slice (k:=.K33) (0,1) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_2 : ∀ u : Site .K33, Slice (k:=.K33) (0,2) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_3 : ∀ u : Site .K33, Slice (k:=.K33) (1,0) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_4 : ∀ u : Site .K33, Slice (k:=.K33) (1,1) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_5 : ∀ u : Site .K33, Slice (k:=.K33) (1,2) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_6 : ∀ u : Site .K33, Slice (k:=.K33) (2,0) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_7 : ∀ u : Site .K33, Slice (k:=.K33) (2,1) u := by
  intro u; fin_cases u <;> decide +kernel

private theorem six_8 : ∀ u : Site .K33, Slice (k:=.K33) (2,2) u := by
  intro u; fin_cases u <;> decide +kernel

theorem six (e : Kind.K33.Edge) (u v : Site .K33) : Test e u v := by
  fin_cases e <;> first
    | exact six_0 u v
    | exact six_1 u v
    | exact six_2 u v
    | exact six_3 u v
    | exact six_4 u v
    | exact six_5 u v
    | exact six_6 u v
    | exact six_7 u v
    | exact six_8 u v

#print axioms six

end
end Kuratowski.OnePart.Pass.Common
