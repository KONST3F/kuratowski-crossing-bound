import Kuratowski.LaneEvents
/-! A rooted contour at each receiving node.  Rows concatenate
the incoming orders of the individual chambers. Node numbers are
0..5, mark numbers are 10 + the unoriented code of their carrier.
Unused node labels are kept at the end so that the key is globally
injective.  Odd priorities are arrivals, even ones are gaps. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
variable (M : Mode k)

private def contourCode : Site k → ℕ
  | .inl a => vertexCode k a
  | .inr i => sideCode k i + 10

private def contours : {k : Kind} → Mode k → List (List ℕ)
  | _, .cube => [
    [12,29,1,11,3,45,2,30,28,46,4,14,62,13,0],
    [11,0,12,29,3,45,2,62,13,14,28,46,4,30,1],
    [29,1,11,0,12,3,45,46,4,30,28,62,13,14,2],
    [45,2,29,1,11,0,12,4,30,28,46,13,14,62,3],
    [11,0,12,29,1,30,28,46,45,2,3,62,13,14,4]]
  | _, .hex => [
    [30,13,15,5,79,4,62,3,45,2,47,28,1,11,0],
    [30,13,11,0,15,5,79,4,62,3,45,2,47,28,1],
    [47,79,4,62,3,45,28,1,30,13,11,0,15,5,2],
    [13,30,45,2,47,28,1,11,0,15,5,79,4,62,3],
    [13,30,62,3,45,2,47,28,1,11,0,15,5,79,4],
    [79,4,62,3,45,2,47,28,1,30,13,11,0,15,5]]
  | _, .triangle => [
    [11,1,28,45,3,13,62,30,15,5,47,2,79,0,4],
    [13,11,28,45,79,62,30,15,47,0,4,1,2,3,5],
    [45,3,62,30,13,11,1,28,15,5,47,79,0,4,2],
    [13,11,15,47,28,45,62,30,79,0,4,1,2,3,5],
    [30,1,28,45,3,62,13,11,79,5,47,2,15,0,4],
    [47,28,45,13,11,15,79,62,30,0,4,1,2,3,5]]

private def breaks : {k : Kind} → Mode k → List ℕ
  | _, .cube => [0,0,0,0,0]
  | _, .hex => [6,6,2,6,6,0]
  | _, .triangle => [0,6,0,2,0,2]

private def contour (a : k.Vertex) := (M.contours[vertexCode k a]?).getD []

def nodeRank (a : k.Vertex) (s : Site k) : ℕ :=
  2 * (M.contour a).idxOf (contourCode s) + 1

def gap (a : k.Vertex) : ℕ := (M.breaks[vertexCode k a]?).getD 0

def nodeReadUp (_ : k.Vertex) (j : k.Edge) : Bool := !M.readUp j

private theorem contourCode_inj (k : Kind) : Function.Injective (@contourCode k) := by
  rintro (a|a) (b|b) <;> revert a b <;> cases k <;> decide +kernel

private theorem contour_mem : ∀ a (s : Site k), contourCode s ∈ M.contour a := by
  rintro a (s|s) <;> revert a s <;> cases M <;> decide +kernel

theorem nodeRank_injective (a : k.Vertex) : Function.Injective (M.nodeRank a) := by
  intro s t h
  apply contourCode_inj k
  apply (List.idxOf_inj (M.contour_mem a s)).mp
  unfold nodeRank at h
  omega

theorem gap_ne (a : k.Vertex) (s : Site k) : M.gap a ≠ M.nodeRank a s := by
  have he : M.gap a % 2 = 0 := by revert a; cases M <;> decide +kernel
  unfold nodeRank
  omega

theorem gap_rule : ∀ i a b, k.graph.Incident i a → M.gapDemand i a = some b →
    if b then M.nodeRank a (.inr i) < M.gap a else M.gap a < M.nodeRank a (.inr i) := by
  cases M <;> simp only [Graph.Incident] <;> decide +kernel

#print axioms nodeRank_injective
#print axioms gap_ne
#print axioms gap_rule
end Mode

namespace Plan
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

structure Seating.NodeOrder (U : P.Seating) : Prop where
  ranks : ∀ (r s : P.Thread) (a : k.Vertex),
    P.toSite r = .inl a → P.toSite s = .inl a →
    P.M.nodeRank a (P.fromSite r) < P.M.nodeRank a (P.fromSite s) →
    [P.person r true,P.person s true].Sublist U.order
  marks : ∀ (r s : P.Thread) (a : k.Vertex) (i : k.Edge),
    P.toSite r = .inl a → P.toSite s = .inl a →
    P.fromSite r = .inr i → P.fromSite s = .inr i →
    (if P.M.nodeReadUp a i then (P.source r).val < (P.source s).val
      else (P.source s).val < (P.source r).val) →
    [P.person r true,P.person s true].Sublist U.order

end Plan
end
end Kuratowski.OnePart

