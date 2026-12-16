import WitnessRegular

/-! Every regular mixed pair passes the local certificate checker. The
first source is earlier than the second; the order of the first target
then leaves only three possible shuffles. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private theorem five_0 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(0,1),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_1 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(0,2),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_2 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(0,3),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_3 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(0,4),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_4 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(1,2),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_5 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(1,3),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_6 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(1,4),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_7 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(2,3),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_8 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(2,4),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

private theorem five_9 : ∀ f : Kind.K5.Edge, Check (k:=.K5) ⟨(3,4),by decide⟩ f := by
  intro f; fin_cases f <;> decide +kernel

theorem five (e f : Kind.K5.Edge) : Check e f := by
  fin_cases e <;> first
    | exact five_0 f
    | exact five_1 f
    | exact five_2 f
    | exact five_3 f
    | exact five_4 f
    | exact five_5 f
    | exact five_6 f
    | exact five_7 f
    | exact five_8 f
    | exact five_9 f

end
end Kuratowski.OnePart.Pass

