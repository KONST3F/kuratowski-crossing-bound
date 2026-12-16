import WitnessResolve

/-! The four-distinct-terminal part of the mixed-pair table. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {k : Kind}

def localAt (e : k.Edge) : Site k → Prop
  | .inr j => e=j
  | .inl b => k.graph.Incident e b

def saves : {k : Kind} → k.Edge → k.Edge → Site k → Prop
  | .K5, e,f,.inl b => Five.inc f b ∨ (meet f e ↔ ¬Five.inc e b)
  | .K5, e,f,.inr j => f=j ∨ Five.safe f j e
  | .K33, e,f,.inl b => Kind.K33.graph.Incident f b ∨ ¬(meet f e ∧ Kind.K33.graph.Incident e b)
  | .K33, _,_,.inr _ => True

def notSameNode : Site k → Site k → Prop
  | .inl x,.inl y => x ≠ y
  | _,_ => True

instance (e : k.Edge) (b : Site k) : Decidable (localAt e b) := by
  cases b <;> simp only [localAt,Graph.Incident] <;> infer_instance
instance (e f : k.Edge) (b : Site k) : Decidable (saves e f b) := by
  cases k <;> cases b <;> simp only [saves,Five.safe,Five.inc,meet,Graph.Incident] <;>
    infer_instance
instance (b d : Site k) : Decidable (notSameNode b d) := by
  cases b <;> cases d <;> simp only [notSameNode] <;> infer_instance

def Regular (e : k.Edge) (b : Site k) (f : k.Edge) (d : Site k) : Prop :=
  notSameNode b d ∧ ¬(e=f ∧ localAt e b ∧ localAt f d) ∧
  (localAt e b → saves e f d) ∧ (localAt f d → saves f e b)
instance (e f : k.Edge) (b d : Site k) : Decidable (Regular e b f d) := by
  unfold Regular; infer_instance

def inc : Compare := fun i j => compare i.val j.val
def mid : Compare := fun i j => compare (four 0 2 1 3 i) (four 0 2 1 3 j)
def far : Compare := fun i j => compare (four 0 3 1 2 i) (four 0 3 1 2 j)

def Check (e f : k.Edge) : Prop := ∀ b d : Site k, Regular e b f d →
    eligible (.inr e) b (.inr f) d inc = true ∧
    (b = .inr f → eligible (.inr e) b (.inr f) d mid = true) ∧
    (b = .inr f ∨ b = d → eligible (.inr e) b (.inr f) d far = true)
instance (e f : k.Edge) : Decidable (Check e f) := by
  cases k <;> unfold Check <;> infer_instance

end
end Kuratowski.OnePart.Pass
