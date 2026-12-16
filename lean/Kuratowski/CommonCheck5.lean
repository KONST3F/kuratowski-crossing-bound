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

private theorem five_0 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(0,1),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_1 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(0,2),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_2 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(0,3),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_3 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(0,4),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_4 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(1,2),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_5 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(1,3),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_6 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(1,4),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_7 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(2,3),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_8 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(2,4),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

private theorem five_9 : ∀ u : Site .K5, Slice (k:=.K5) ⟨(3,4),by decide⟩ u := by
  intro u; fin_cases u <;> decide +kernel

theorem five (e : Kind.K5.Edge) (u v : Site .K5) : Test e u v := by
  fin_cases e <;> first
    | exact five_0 u v
    | exact five_1 u v
    | exact five_2 u v
    | exact five_3 u v
    | exact five_4 u v
    | exact five_5 u v
    | exact five_6 u v
    | exact five_7 u v
    | exact five_8 u v
    | exact five_9 u v

#print axioms five

end
end Kuratowski.OnePart.Pass.Common
