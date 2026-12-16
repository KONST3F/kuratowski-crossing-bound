import Kuratowski.MarkedDiagram
import Kuratowski.MarkedFiveAll
import Kuratowski.MarkedSixAll

/-! The exact old carriers traversed by each itinerary have enough
retaining variants. The checks are just on the finite prototype, not on
vertices of a subdivision. -/
namespace Kuratowski.OnePart.Mode
open FiniteRoutes
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE

theorem cubeMarks : ∀ i j : Kind.K5.Edge,
    let l := cube.old (.inr i) (.inr j)
    l.length ≤ 2 ∧ l.Nodup ∧ (i=j → l=[]) ∧
      (∀ a∈l, Five.safe i j a) ∧ cube.chords (.inr i) (.inr j) = [] := by
  unfold Five.safe Five.inc meet Graph.Incident
  decide +kernel

theorem cubeHead : ∀ i : Kind.K5.Edge, ∀ b : Fin 5,
    let l := cube.old (.inr i) (.inl b)
    l.length ≤ 1 ∧ (∀ a∈l, Five.safeHead i b a) ∧ cube.chords (.inr i) (.inl b) = [] := by
  unfold Five.safeHead Five.inc meet Graph.Incident
  decide +kernel

theorem cubeNodes : ∀ a b : Fin 5,
    let l := cube.old (.inl a) (.inl b)
    l.length ≤ 1 ∧ (∀ j∈l, ¬Five.inc j b) ∧ cube.chords (.inl a) (.inl b) = [] := by
  unfold Five.inc Graph.Incident
  decide +kernel

theorem sixMarks (M : Mode .K33) : ∀ i j : Kind.K33.Edge,
    let l := M.old (.inr i) (.inr j)
    l.length ≤ 2 ∧ l.Nodup ∧ (i=j → l=[]) := by
  cases M <;> decide +kernel

theorem sixHead (M : Mode .K33) : ∀ i : Kind.K33.Edge, ∀ b : Kind.K33.Vertex,
    let l := M.old (.inr i) (.inl b)
    l.length ≤ 1 ∧ ∀ j∈l, ¬Kind.K33.graph.Incident j b := by
  unfold Graph.Incident
  cases M <;> decide +kernel

theorem sixNodes (M : Mode .K33) : ∀ a b : Kind.K33.Vertex,
    let l := M.old (.inl a) (.inl b)
    l.length ≤ 1 ∧ ∀ j∈l, ¬Kind.K33.graph.Incident j b := by
  unfold Graph.Incident
  cases M <;> decide +kernel

#print axioms cubeMarks
#print axioms cubeHead
#print axioms cubeNodes
#print axioms sixMarks
#print axioms sixHead
#print axioms sixNodes
end Kuratowski.OnePart.Mode
