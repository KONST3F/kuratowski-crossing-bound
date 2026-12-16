import Kuratowski.MarkedDiagram
import Kuratowski.LaneConnected

/-! Compact spherical prototypes for the three marked layouts. The
centre is a genuine four-valent vertex. In the hexagon, terminal
triangles occupy the virtual positions 1 and 3, and the unused halves
of the split faces receive the two last indices. -/

namespace Kuratowski.OnePart.Mode
open Rotation NativeLanes SpanningExtraction
noncomputable section
variable {k : Kind}

@[instance_reducible] def eqEdge (k : Kind) : DecidableEq k.Edge := by
  cases k <;> unfold Kind.Edge <;> infer_instance
attribute [local instance] eqEdge

def extra : {k : Kind} → Mode k → ℕ
  | _, .cube => 0
  | _, .hex => 2
  | _, .triangle => 3

abbrev Peak (k : Kind) := k.Vertex ⊕ Unit
abbrev Rib (M : Mode k) := Fin M.extra
abbrev Segment (M : Mode k) := k.Edge ⊕ Bool ⊕ M.Rib
abbrev Half (M : Mode k) := Dart (Finset.univ : Finset M.Segment)

def diagonals : (k : Kind) → Bool → k.Edge
  | .K5, false => ⟨(0,2),by decide⟩
  | .K5, true => ⟨(1,3),by decide⟩
  | .K33, false => (0,1)
  | .K33, true => (2,0)

def reversed : {k : Kind} → Mode k → k.Edge → Bool
  | _, .hex, i => decide (i = diagonals .K33 true)
  | _, _, _ => false

variable (M : Mode k)
def startNode (i : k.Edge) : k.Vertex :=
  if M.reversed i then (k.graph.ends i).2 else (k.graph.ends i).1
def endNode (i : k.Edge) : k.Vertex :=
  if M.reversed i then (k.graph.ends i).1 else (k.graph.ends i).2

def crossed (k : Kind) (i : k.Edge) := i = diagonals k false ∨ i = diagonals k true
instance (k : Kind) (i : k.Edge) : Decidable (crossed k i) := by unfold crossed; infer_instance

def ribEnds : {k : Kind} → (M : Mode k) → M.Rib → k.Vertex × k.Vertex
  | _, .cube, i => Fin.elim0 i
  | _, .hex, i => if i.val = 0 then (.inr 0,.inr 1) else (.inl 0,.inl 2)
  | _, .triangle, i => if i.val = 0 then (.inl 0,.inl 1) else
    if i.val = 1 then (.inl 1,.inl 2) else (.inl 2,.inl 0)

def skeleton : Graph (Peak k) M.Segment where
  ends
    | .inl i => (.inl (M.startNode i),if crossed k i then .inr () else .inl (M.endNode i))
    | .inr (.inl b) => (.inr (),.inl (M.endNode (diagonals k b)))
    | .inr (.inr j) => (.inl (M.ribEnds j).1,.inl (M.ribEnds j).2)

def peakCode : Peak k → ℕ := Sum.elim (vertexCode k) (fun _ => 6)

def mainList : (k : Kind) → List k.Edge
  | .K5 => [⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
    ⟨(0,4),by decide⟩,⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(1,4),by decide⟩,
    ⟨(2,3),by decide⟩,⟨(2,4),by decide⟩,⟨(3,4),by decide⟩]
  | .K33 => [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

def nodeList : (k : Kind) → List k.Vertex
  | .K5 => ([0,1,2,3,4] : List (Fin 5))
  | .K33 => [.inl 0,.inr 0,.inl 1,.inr 1,.inl 2,.inr 2]

def peakList (k : Kind) : List (Peak k) := (nodeList k).map Sum.inl ++ [.inr ()]

def segments : List M.Segment :=
  (mainList k).map Sum.inl ++ [.inr (.inl false),.inr (.inl true)] ++
    (List.finRange M.extra).map (fun i => .inr (.inr i))

def readHalf (j : ℕ) : M.Half :=
  (⟨M.segments[j/2]?.getD (.inr (.inl false)),Finset.mem_univ _⟩,decide (j%2 = 1))

def rings : {k : Kind} → Mode k → List (List ℕ)
  | _, .cube => [[0,6,4,2],[1,10,8,12],[9,21,14,16],[5,18,15,23],[7,13,17,19],[],[3,22,20,11]]
  | _, .hex => [[0,2,24,4],[1,7,22,12],[6,10,8],[9,15,19,23],[14,16,25,21],[5,17,11],[3,13,18,20]]
  | _, .triangle => [[0,2,27,4,22],[1,7,21],[6,23,10,24,8],[9,15,19],[12,14,25,16,26],
    [5,17,11],[3,20,18,13]]

def frames : {k : Kind} → Mode k → List (List ℕ)
  | _, .cube => [[3,0,10],[11,8,21],[20,14,23],[22,5,2],[13,1,6],[17,9,12],[19,15,16],[7,4,18]]
  | _, .hex => [[2,13,1],[12,18,23],[19,20,14],[21,3,24],[8,15,16,11],[5,0,7,10],[22,9,6],[25,4,17]]
  | _, .triangle => [[2,20,1],[21,18,9,6],[19,13,14],[0,7,23],[8,15,25],[12,3,27],
    [22,10,5],[24,16,11],[26,4,17]]

def ring (v : Peak k) : List M.Half := (M.rings[peakCode v]?.getD []).map M.readHalf
def plates : FaceBook M.Half := M.frames.map (List.map M.readHalf)
def startBook : FaceBook M.Half := (peakList k).map M.ring

theorem diagonals_ne (k : Kind) : diagonals k false ≠ diagonals k true := by cases k <;> decide
theorem loopless : M.skeleton.Loopless := by unfold Graph.Loopless; cases M <;> decide +kernel
theorem seg_nodup : M.segments.Nodup := by cases M <;> decide +kernel
theorem seg_all : ∀ i, i ∈ M.segments := by cases M <;> decide +kernel
theorem peak_nodup (k : Kind) : (peakList k).Nodup := by cases k <;> decide +kernel
theorem peak_all (k : Kind) : ∀ i, i ∈ peakList k := by cases k <;> decide +kernel
theorem ring_nodup : ∀ v, (M.ring v).Nodup := by cases M <;> decide +kernel
theorem ring_live : ∀ v, M.ring v ≠ [] := by cases M <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem ring_contents : ∀ v d, d ∈ M.ring v ↔ dartVertex M.skeleton d = v := by
  cases M <;> decide +kernel

def spinning : DartRotation M.skeleton Finset.univ where
  word := M.ring
  nodup := M.ring_nodup
  nonempty := M.ring_live
  contents := M.ring_contents

theorem rearrange : M.spinning.initial.Perm M.startBook := by
  apply List.Perm.map
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (peak_nodup k)).mpr
    (fun v => iff_of_true (by simp) (peak_all _ v))

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.spinning
