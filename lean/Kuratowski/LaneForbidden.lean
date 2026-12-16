import Kuratowski.LanePredict

/-! The two prohibited bipartite meetings reduced to literal oriented
itineraries. The second prohibition uses the prescribed gap only when
the arrival and departure actually occupy the same face. -/
namespace Kuratowski.OnePart.Mode
open Classical RouteCatalogue Lanes CorridorOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
attribute [local instance] eqEdge FiniteWitness.vertexDE
variable {k : Kind}

theorem isolated (M : Mode k) :
    ∀ (i : k.Edge) (a b : k.Vertex), M.valid (.inl a) (.inl b) →
      (M.events (.inr i) (.inr i) (.inl a) (.inl b) true (fun _ _ => false)).length % 2 = 0 := by
  cases M <;> simp only [valid] <;> decide +kernel

theorem corner (M : Mode .K33) :
    ∀ (i : Kind.K33.Edge) (a b : Kind.K33.Vertex), Kind.K33.graph.Joins i a b →
      M.valid (.inl a) (.inl b) →
      (M.events (.inr i) (.inl a) (.inl a) (.inl b) true
        (fun _ _ => (M.gapDemand i a).getD false)).length % 2 = 0 ∧
        (M.finish (.inr i) (.inl a) = M.start (.inl a) → M.gapDemand i a ≠ none) := by
  cases M <;> simp only [valid,Graph.Joins] <;> decide +kernel

theorem ports (M : Mode .K33) :
    ∀ (i j : Kind.K33.Edge) (a b : Kind.K33.Vertex), Kind.K33.graph.Joins j a b →
      Kind.K33.graph.Incident i b → ¬Kind.K33.graph.Incident i a →
      (M.events (.inr i) (.inl a) (.inr j) (.inl b) true (fun _ _ => false)).length % 2 = 0 := by
  cases M <;> simp only [Graph.Joins,Graph.Incident] <;> decide +kernel

#print axioms isolated
#print axioms corner
#print axioms ports
end
end Kuratowski.OnePart.Mode
