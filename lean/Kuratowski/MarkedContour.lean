import Kuratowski.LaneEvents

/-! The contour of a marked start, in the orientation with the
increasing continuation of its own branch first. The remaining
fourteen sectors are listed by rank. All inequalities and the
noncrossing property are checked independently below. -/
namespace Kuratowski.OnePart.Mode
open Classical RouteCatalogue Lanes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind}
attribute [local instance] eqEdge FiniteWitness.vertexDE

def branchId : (k : Kind) → k.Edge → ℕ
 | .K5, ⟨(i,j),_⟩ => [0,4,7,9,10][i.val]?.getD 0 + (j.val-i.val-1)
 | .K33, (i,j) => 3*i.val+j.val

def siteId (k : Kind) : Site k → ℕ
 | .inl v => vertexCode k v
 | .inr i => (match k with | .K5 => 5 | .K33 => 6) + branchId k i

def ribbon : {k : Kind} → Mode k → List (List ℕ)
 | _, .cube =>
    [[14,6,9,11,3,0,13,12,1,8,7,5,10,4,2],
     [14,7,4,2,10,13,0,1,12,5,6,8,3,9,11],
     [14,12,7,4,8,2,1,0,13,10,3,11,6,9,5],
     [14,4,9,12,8,1,2,13,0,6,3,5,10,7,11],
     [12,14,4,7,8,2,3,10,11,0,1,13,6,5,9],
     [7,14,2,4,11,8,6,5,9,1,0,13,3,12,10],
     [4,14,12,9,8,3,2,6,5,13,1,0,10,11,7],
     [9,13,14,8,4,11,10,6,5,2,12,3,0,1,7],
     [7,12,14,2,3,8,9,5,6,13,10,11,1,0,4],
     [12,7,2,14,3,10,9,13,11,5,8,6,1,4,0]]
 | _, .hex =>
    [[14,3,5,8,10,12,0,1,13,4,7,6,2,9,11],
     [14,4,6,2,1,11,13,0,12,5,8,7,3,9,10],
     [14,10,8,5,3,1,13,12,0,9,6,7,11,4,2],
     [5,1,14,11,9,7,4,3,6,0,12,13,2,10,8],
     [7,11,14,1,3,5,8,9,6,12,0,13,10,2,4],
     [6,2,14,12,10,8,5,4,7,1,13,0,3,11,9],
     [11,1,3,14,13,8,10,12,9,2,5,4,0,6,7],
     [10,6,3,1,14,12,9,8,11,5,2,4,7,0,13],
     [3,7,10,12,14,1,4,5,2,8,11,9,6,13,0]]
 | _, .triangle =>
    [[14,4,6,9,12,2,0,13,1,5,7,3,11,10,8],
     [14,9,7,4,1,11,13,0,12,8,6,10,2,3,5],
     [14,11,5,8,1,2,13,12,0,6,7,4,10,9,3],
     [6,4,14,11,9,2,5,7,3,0,13,1,8,10,12],
     [7,9,14,2,4,11,8,6,10,13,0,12,5,3,1],
     [5,8,14,11,3,2,6,7,4,13,12,0,9,10,1],
     [1,4,8,10,14,11,3,2,5,7,9,6,0,13,12],
     [12,9,5,3,14,2,10,11,8,6,4,7,13,0,1],
     [1,8,5,11,14,2,9,10,3,7,6,4,12,13,0]]

variable (M : Mode k)

def radial (i : k.Edge) (s : Site k) : ℕ :=
  ((M.ribbon[branchId k i]?).getD [])[siteId k s]?.getD 0

def azimuth (i : k.Edge) : Site k → Bool
  | .inl _ => true
  | .inr j => M.readUp i == M.readUp j

theorem radial_data : ∀ i : k.Edge, ∀ s : Site k,
    (M.radial i s = 0 ↔ s = .inr i) ∧ M.radial i s < 15 := by
  intro i
  rintro (a|a) <;> revert i a <;> cases M <;> decide +kernel

theorem radial_inj (i : k.Edge) : Function.Injective (M.radial i) := by
  intro a b
  rcases a with a|a <;> rcases b with b|b <;> revert i a b <;> cases M <;> decide +kernel

/-- Boundary comparisons of the two ends of the first thread with
the two ends of the second, both oriented away from their common mark. -/
def corners (x y z w : Bool) (a b : Bool) : Bool :=
  if a then if b then w else z else if b then y else x

def free (i : k.Edge) (s t : Site k) (p q r : Bool) :=
  (M.events (.inr i) s (.inr i) t true (corners (!M.readUp i) p q r)).length % 2 = 0

theorem foreign_order : ∀ i : k.Edge, ∀ s t : Site k,
    0 < M.radial i s → M.radial i s < M.radial i t →
    M.free i s t false false false := by
  intro i
  rintro (a|a) (b|b) <;> revert i a b <;> cases M <;> unfold free <;> decide +kernel

theorem foreign_tie : ∀ i j : k.Edge, i ≠ j →
    M.free i (.inr j) (.inr j) false false (M.readUp i) := by
  cases M <;> unfold free <;> decide +kernel

theorem after_start : ∀ i : k.Edge, ∀ t : Site k, t ≠ .inr i →
    M.free i (.inr i) t false (!M.readUp i) false := by
  intro i
  rintro (a|a) <;> revert i a <;> cases M <;> unfold free <;> decide +kernel

theorem before_start : ∀ i : k.Edge, ∀ s : Site k, s ≠ .inr i →
    M.free i s (.inr i) (!M.readUp i) false false := by
  intro i
  rintro (a|a) <;> revert i a <;> cases M <;> unfold free <;> decide +kernel

theorem local_order : ∀ i : k.Edge, let u := M.readUp i
    M.free i (.inr i) (.inr i) u (!u) u ∧
    M.free i (.inr i) (.inr i) (!u) (!u) (!u) ∧
    M.free i (.inr i) (.inr i) (!u) u u := by
  cases M <;> simp only [free] <;> decide +kernel

#print axioms foreign_order
#print axioms foreign_tie
end Kuratowski.OnePart.Mode
