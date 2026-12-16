import WitnessRegular

/-! Common-mark alternatives.  A direct two-path test comes first.
Only if direct payment fails do we consult the fixed support leg. The
four rank patterns encode the two orientations of a foreign interval
and the possible coincidence of that leg's label with the other target. -/
namespace Kuratowski.OnePart.Pass.Common
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable {k : Kind}

def special : {k : Kind} → k.Edge → Site k → Site k → Site k → Prop
  | .K33, e, .inl (.inl i), .inl (.inl j), .inl (.inr l) =>
      i≠j ∧ i≠e.1 ∧ j≠e.1 ∧ l≠e.2
  | .K33, e, .inl (.inr i), .inl (.inr j), .inl (.inl l) =>
      i≠j ∧ i≠e.2 ∧ j≠e.2 ∧ l≠e.1
  | _,_,_,_,_ => False

instance (e : k.Edge) (x u v : Site k) : Decidable (special e x u v) := by
  cases k
  · exact isFalse id
  · rcases x with (a|a)|a <;> rcases u with (b|b)|b <;> rcases v with (c|c)|c <;>
      simp only [special] <;> infer_instance

def cmp (a b c d : ℕ) : Compare := fun i j => compare (four a b c d i) (four a b c d j)
def plus := cmp 1 3 0 2
def minus := cmp 3 1 0 2
def tie := cmp 1 3 0 1
def tieRev := cmp 3 1 0 3
def direct := cmp 0 2 0 1
def directRev := cmp 0 1 0 2

def Substitution (e : k.Edge) (x u v : Site k) : Prop :=
  notSameNode x u → (v=.inr e → x=.inr e) → (x=u → v=x) →
    special e x u v ∨
    ((notSameNode x v → eligible x u (.inr e) v plus = true ∧
         (v≠.inr e → (v=x ∨ v=u) → eligible x u (.inr e) v minus = true)) ∧
     (x=v → eligible x u (.inr e) v tie = true ∧
         (v≠.inr e → v=u → eligible x u (.inr e) v tieRev = true)))

instance (e : k.Edge) (x u v : Site k) : Decidable (Substitution e x u v) := by
  unfold Substitution; infer_instance

def Direct (e : k.Edge) (u v : Site k) : Prop :=
  eligible (.inr e) u (.inr e) v direct = true ∧
    (u=v → v≠.inr e → eligible (.inr e) u (.inr e) v directRev = true)
instance (e : k.Edge) (u v : Site k) : Decidable (Direct e u v) := by
  unfold Direct; infer_instance

def Test (e : k.Edge) (u v : Site k) : Prop :=
  notSameNode u v → (u=.inr e → v=.inr e) →
    Direct e u v ∨ ∀ x : Site k, Substitution e x u v
instance (e : k.Edge) (u v : Site k) : Decidable (Test e u v) := by
  cases k <;> unfold Test <;> infer_instance

def Slice (e : k.Edge) (u : Site k) : Prop := ∀ v : Site k, Test e u v
instance (e : k.Edge) (u : Site k) : Decidable (Slice e u) := by
  cases k <;> unfold Slice <;> infer_instance

end
end Kuratowski.OnePart.Pass.Common
