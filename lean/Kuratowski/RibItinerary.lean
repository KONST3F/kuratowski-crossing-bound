import ResumeGeometryRib

/-! A charge on a non-carrier side has a unique geometric type up to
reversing the path and permuting the two colour classes separately. -/
namespace Kuratowski.OnePart.RibBook
open Six
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

def touches (a : Fin 3) (ij : Node × Node) :=
  ∃ j : Fin 3, a ≠ j ∧ (ij = (left a, left j) ∨ ij = (left j, left a))

theorem mark_side (M : Mode .K33) : ∀ i j : Edge, ∀ b : M.Rib,
    M.ribCode b ∈ M.chords (.inr i) (.inr j) → i.2 ≠ j.2 ∧
      (touches i.1 (M.ribEnds b) ∨ touches j.1 (M.ribEnds b)) := by
  unfold touches
  cases M <;> decide +kernel

theorem node_side (M : Mode .K33) : ∀ i : Edge, ∀ a : Node, ∀ b : M.Rib,
    M.ribCode b ∈ M.chords (.inr i) (.inl a) → touches i.1 (M.ribEnds b) ∧
      ∃ d : Fin 3, i.2 ≠ d ∧ a = right d := by
  unfold touches
  cases M <;> decide +kernel

theorem nodes_clear (M : Mode .K33) : ∀ a b : Node,
    M.valid (.inl a) (.inl b) → M.chords (.inl a) (.inl b) = [] := by
  cases M <;> simp only [Mode.valid] <;> decide +kernel

theorem only_one {k : Kind} (M : Mode k) : ∀ s t : Site k, M.valid s t →
    (M.chords s t).length ≤ 1 := by
  rintro (a|a) (b|b)
  · revert a b; cases M <;> simp only [Mode.valid] <;> decide +kernel
  · cases M <;> simp [Mode.valid]
  · revert a b; cases M <;> simp only [Mode.valid] <;> decide +kernel
  · revert a b; cases M <;> simp only [Mode.valid] <;> decide +kernel

#print axioms mark_side
#print axioms node_side
#print axioms nodes_clear
#print axioms only_one
end Kuratowski.OnePart.RibBook
