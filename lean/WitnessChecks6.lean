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

private theorem six_0 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (0,0) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_1 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (0,1) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_2 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (0,2) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_3 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (1,0) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_4 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (1,1) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_5 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (1,2) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_6 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (2,0) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_7 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (2,1) f := by
  intro f; fin_cases f <;> decide +kernel

private theorem six_8 : ∀ f : Kind.K33.Edge, Check (k:=.K33) (2,2) f := by
  intro f; fin_cases f <;> decide +kernel

theorem six (e f : Kind.K33.Edge) : Check e f := by
  fin_cases e <;> first
    | exact six_0 f
    | exact six_1 f
    | exact six_2 f
    | exact six_3 f
    | exact six_4 f
    | exact six_5 f
    | exact six_6 f
    | exact six_7 f
    | exact six_8 f

end
end Kuratowski.OnePart.Pass

