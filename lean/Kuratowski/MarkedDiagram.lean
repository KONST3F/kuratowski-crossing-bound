import Kuratowski.MarkedRename
import RouteCatalogue

/-! A route on the labelled old chambers is a total function of a
mode and two actual terminal sites. The order of sides in the lists
below agrees with the finite dual, without rescaling vertex labels. -/
namespace Kuratowski.OnePart
open FiniteRoutes RouteCatalogue
variable {k : Kind}

abbrev Site (k : Kind) := k.Vertex ⊕ k.Edge

inductive Mode : Kind → Type
  | cube : Mode .K5
  | hex : Mode .K33
  | triangle : Mode .K33

namespace Mode

def faceCycles : {k : Kind} → Mode k → FaceCycles
  | _, .cube => k5
  | _, .hex => k331
  | _, .triangle => k332

def dual : {k : Kind} → Mode k → Dual
  | _, .cube => g5
  | _, .hex => g331
  | _, .triangle => g332

def vertexCode : (k : Kind) → k.Vertex → ℕ
  | .K5, a => a.val
  | .K33, .inl a => 2 * a.val
  | .K33, .inr a => 2 * a.val + 1

def sideCode (k : Kind) (e : k.Edge) : Side :=
  side (vertexCode k (k.graph.ends e).1) (vertexCode k (k.graph.ends e).2)

def nodeFace : {k : Kind} → Mode k → k.Vertex → Face
  | _, .cube, a => if a.val ≤ 1 then 0 else if a.val ≤ 3 then 2 else 5
  | _, .hex, a => if [0,1,5].contains (vertexCode .K33 a) then 5 else 4
  | _, .triangle, a => if [1,3].contains (vertexCode .K33 a) then 1 else 6

def markFace : {k : Kind} → Mode k → k.Edge → Face
  | _, .cube, e =>
    let c := sideCode .K5 e
    if [side 0 1,side 0 2,side 1 3].contains c then 0 else if c = side 2 3 then 2 else
    if [side 1 2,side 1 4,side 2 4].contains c then 5 else 7
  | _, .hex, e =>
    let c := sideCode .K33 e
    if [side 0 1,side 1 2,side 0 5].contains c then 5 else
    if [side 0 3,side 1 4].contains c then 0 else 4
  | _, .triangle, e =>
    if e.2.val = 2 then (if e.1.val = 2 then 7 else 6) else e.1.val

def start (M : Mode k) : Site k → Face := Sum.elim M.nodeFace M.markFace

/-- Only legitimate nodal departures are used. The mixed-part anchor
is always a mark, and its target may be any terminal. -/
def valid : {k : Kind} → Mode k → Site k → Site k → Prop
  | _, .triangle, .inl a, .inl b => vertexCode .K33 a ∈ [1,2,3,5] ∧ vertexCode .K33 b ∈ [0,2,4]
  | _, _, .inl _, .inr _ => False
  | _, _, _, _ => True

def nodePath : {k : Kind} → Mode k → Face → ℕ → Route
  | _, .cube, 0, x => [0] ++ ([[],[],[1],[3],[4]][x]?.getD [])
  | _, .cube, 2, x => [2] ++ ([[3],[1],[],[],[6]][x]?.getD [])
  | _, .cube, 5, x => [5] ++ ([[4],[],[],[6],[]][x]?.getD [])
  | _, .cube, _, x => [7] ++ ([[],[4],[6],[],[]][x]?.getD [])
  | _, .hex, 0, x => [0] ++ ([[],[],[5],[1],[3],[5]][x]?.getD [])
  | _, .hex, 4, x => [4] ++ ([[5],[5],[],[],[],[]][x]?.getD [])
  | _, .hex, _, x => [5] ++ ([[],[],[],[4],[4],[]][x]?.getD [])
  | _, .triangle, 0, x => [0] ++ ([[],[],[1],[1],[5],[3,6]][x]?.getD [])
  | _, .triangle, 1, x => [1] ++ ([[0],[],[],[],[2],[3,6]][x]?.getD [])
  | _, .triangle, 2, x => [2] ++ ([[5],[1],[1],[],[],[4,7]][x]?.getD [])
  | _, .triangle, 6, x => [6] ++ ([[],[3],[],[3,1],[8],[]][x]?.getD [])
  | _, .triangle, _, x => [7] ++ ([[8],[4,1],[],[4],[],[]][x]?.getD [])

def markPath : {k : Kind} → Mode k → k.Edge → k.Edge → Route
  | _, .cube, i, j =>
      markRoute5 (sideCode .K5 i,cube.markFace i) (sideCode .K5 j,cube.markFace j)
  | _, .hex, i, j =>
      let a := hex.markFace i
      let b := hex.markFace j
      if a=b then [a] else if side a b = side 0 4 then [a,5,b] else [a,b]
  | _, .triangle, i, j =>
      let a := triangle.markFace i
      let b := triangle.markFace j
      match a,b with
      | 0,2 => [0,1,2]
      | 2,0 => [2,1,0]
      | 0,6 => [0,3,6]
      | 6,0 => [6,3,0]
      | 0,7 => [0,1,4,7]
      | 7,0 => [7,4,1,0]
      | 1,6 => [1,3,6]
      | 6,1 => [6,3,1]
      | 1,7 => [1,4,7]
      | 7,1 => [7,4,1]
      | 2,6 => [2,1,3,6]
      | 6,2 => [6,3,1,2]
      | 2,7 => [2,4,7]
      | 7,2 => [7,4,2]
      | _,_ => if a=b then [a] else [a,b]

def route (M : Mode k) (s t : Site k) : Route :=
  match s,t with
  | .inr i, .inr j => M.markPath i j
  | .inl x, .inr j => (M.nodePath (M.markFace j) (vertexCode k x)).reverse
  | _, .inl y => M.nodePath (M.start s) (vertexCode k y)

def carrier : (k : Kind) → Side → Option k.Edge
  | .K5, 1 => some ⟨(0,1),by decide⟩
  | .K5, 2 => some ⟨(0,2),by decide⟩
  | .K5, 3 => some ⟨(0,3),by decide⟩
  | .K5, 4 => some ⟨(0,4),by decide⟩
  | .K5, 18 => some ⟨(1,2),by decide⟩
  | .K5, 19 => some ⟨(1,3),by decide⟩
  | .K5, 20 => some ⟨(1,4),by decide⟩
  | .K5, 35 => some ⟨(2,3),by decide⟩
  | .K5, 36 => some ⟨(2,4),by decide⟩
  | .K5, 52 => some ⟨(3,4),by decide⟩
  | .K33, 1 => some (0,0)
  | .K33, 3 => some (0,1)
  | .K33, 5 => some (0,2)
  | .K33, 18 => some (1,0)
  | .K33, 35 => some (1,1)
  | .K33, 37 => some (1,2)
  | .K33, 20 => some (2,0)
  | .K33, 52 => some (2,1)
  | .K33, 69 => some (2,2)
  | _, _ => none

def label (M : Mode k) (a b : Face) : Side :=
  (((M.dual[a]?.getD []).find? (fun x => x.1 == b)).getD (0,0)).2

def pass (M : Mode k) (a b : Face) : Option k.Edge := carrier k (M.label a b)

def old (M : Mode k) (s t : Site k) : List k.Edge :=
  (routeLabels M.dual (M.route s t)).filterMap (carrier k)

def chords (M : Mode k) (s t : Site k) : List Side :=
  (routeLabels M.dual (M.route s t)).filter fun c => (carrier k c).isNone

theorem old_pass (M : Mode k) (s t : Site k) : M.old s t =
    (pairSteps (M.route s t)).filterMap (fun x => M.pass x.1 x.2) := by
  rw [old,routeLabels,List.filterMap_map]
  rfl

theorem carrier_side (k : Kind) (i : k.Edge) : carrier k (sideCode k i) = some i := by
  revert i
  cases k
  · let : DecidableEq Kind.K5.Edge :=
      inferInstanceAs (DecidableEq {p : Fin 5 × Fin 5 // p.1 < p.2})
    decide
  · let : DecidableEq Kind.K33.Edge := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))
    decide

theorem side_injective (k : Kind) : Function.Injective (sideCode k) := by
  intro i j h
  exact Option.some.inj (by rw [← carrier_side k i,← carrier_side k j,h])

#print axioms carrier_side
#print axioms old_pass
end Mode
end Kuratowski.OnePart
