import Kuratowski.RationalDiagram
import Kuratowski.DartRotation

/-! Exact base K3,3 diagrams for the plain six-face metric, Mode I with
the two reserved chords present, and Mode II with all triangle sides
present (including the removable auxiliary side). -/
namespace Kuratowski.PL.BaseK33

open Kuratowski
open RationalDiagram
open FragmentRecovery.Pieces
noncomputable section

inductive Mode where
  | plain | one | two
  deriving DecidableEq, Repr

def vertices : List QPt :=
  [(-4,2),(0,4),(4,2),(4,-2),(0,-4),(-4,-2),(6,5),(3,7),(-6,7),(-7,1)]

def coords : Mode→List QPt
  | .plain | .one => vertices
  | .two => vertices ++ [(-3,6),(3,6),(6,-2),(3,-5)]

def plainWires : List (List ℕ) :=
  [[0,1],[1,2],[2,3],[3,4],[4,5],[0,5],[0,3],[1,4],[2,6,7,8,9,5]]

def wires : Mode→List (List ℕ)
  | .plain => plainWires
  | .one => plainWires ++ [[1,3],[0,4]]
  | .two => plainWires ++ [[0,10,11,2],[2,12,13,4],[0,4]]

def links : List ℕ→List (ℕ×ℕ)
  | [] | [_] => []
  | a::b::xs => (a,b)::links (b::xs)

def allSegments (mode : Mode) : List (ℕ×ℕ) := (wires mode).flatMap links

def n (mode : Mode) : ℕ := (coords mode).length
def k (mode : Mode) : ℕ := (allSegments mode).length
def p (mode : Mode) : ℕ := (wires mode).length

theorem n_pos (mode : Mode) : 0<n mode := by cases mode <;> decide
theorem k_pos (mode : Mode) : 0<k mode := by cases mode <;> decide

def index (x : ℕ) {j : ℕ} (h : 0<j) : Fin j := ⟨x%j,Nat.mod_lt _ h⟩

def raw (mode : Mode) : Data (n mode) (k mode) 1 where
  coord v := (coords mode)[v.val]!
  source i := index (allSegments mode)[i.val]!.1 (n_pos mode)
  target i := index (allSegments mode)[i.val]!.2 (n_pos mode)
  cross _ := (index 6 (k_pos mode),index 7 (k_pos mode))
  crossAt _ := (0,0)
  param _ := (1/2,1/2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem raw_pairs (mode : Mode) : ∀ i j, i≠j → (raw mode).PairCheck i j := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem raw_vertices (mode : Mode) : ∀ i j, (raw mode).VertexCheck i j := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem raw_checked (mode : Mode) : (raw mode).Checked where
  coords := by cases mode <;> decide +kernel
  ends := by cases mode <;> decide +kernel
  points := fun a b _ => Subsingleton.elim a b
  pairs := raw_pairs mode
  vertices := raw_vertices mode
  cross_param := by cases mode <;> decide +kernel

def original (mode : Mode) : Graph (Fin 6) (Fin (p mode)) where
  ends e := (index ((wires mode)[e.val]!).head! (by decide),
    index ((wires mode)[e.val]!).getLast! (by decide))

def wireLen (mode : Mode) (e : Fin (p mode)) : ℕ := (links ((wires mode)[e.val]!)).length

theorem wireLen_pos (mode : Mode) : ∀ e : Fin (p mode), 0<wireLen mode e := by
  cases mode <;> decide +kernel

def wireVertex (mode : Mode) (e : Fin (p mode)) (i : Fin (wireLen mode e+1)) : Fin (n mode) :=
  index ((wires mode)[e.val]!)[i.val]! (n_pos mode)

def wireStart (mode : Mode) (e : Fin (p mode)) : ℕ :=
  (((wires mode).take e.val).flatMap links).length

def wireEdge (mode : Mode) (e : Fin (p mode)) (i : Fin (wireLen mode e)) : Fin (k mode) :=
  index (wireStart mode e+i.val) (k_pos mode)

theorem wireVertex_inj (mode : Mode) : ∀ e : Fin (p mode), Function.Injective (wireVertex mode e) := by
  cases mode <;> decide +kernel

theorem wireEdge_inj (mode : Mode) : ∀ e : Fin (p mode), Function.Injective (wireEdge mode e) := by
  cases mode <;> decide +kernel

def branch (mode : Mode) : Fin 6 ↪ Fin (n mode) :=
  ⟨fun i => index i.val (n_pos mode),by cases mode <;> decide +kernel⟩

theorem wire_first (mode : Mode) : ∀ e, wireVertex mode e 0=branch mode ((original mode).ends e).1 := by
  cases mode <;> decide +kernel

theorem wire_last (mode : Mode) :
    ∀ e, wireVertex mode e (Fin.last (wireLen mode e))=branch mode ((original mode).ends e).2 := by
  cases mode <;> decide +kernel

def expanded (mode : Mode) : Graph (Fin (n mode)) (Fin (k mode)) :=
  ⟨fun e => ((raw mode).source e,(raw mode).target e)⟩

theorem wire_adjacent (mode : Mode) :
    ∀ e i, (expanded mode).Joins (wireEdge mode e i)
      (wireVertex mode e i.castSucc) (wireVertex mode e i.succ) := by
  unfold Graph.Joins
  cases mode <;> decide +kernel

def path (mode : Mode) (e : Fin (p mode)) :
    (expanded mode).Path (branch mode ((original mode).ends e).1) (branch mode ((original mode).ends e).2) where
  length := wireLen mode e
  positive := wireLen_pos mode e
  vertex := ⟨wireVertex mode e,wireVertex_inj mode e⟩
  edge := ⟨wireEdge mode e,wireEdge_inj mode e⟩
  first := wire_first mode e
  last := wire_last mode e
  adjacent := wire_adjacent mode e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem path_not_branch (mode : Mode) :
    ∀ e v, ¬ (path mode e).Interior (branch mode v) := by
  change ∀ e v, ¬ (∃ i : Fin (wireLen mode e+1),
    i≠0 ∧ i≠Fin.last (wireLen mode e) ∧ wireVertex mode e i=branch mode v)
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem path_internal_disjoint (mode : Mode) :
    ∀ e f, e≠f → ∀ v, (path mode e).Interior v → ¬ (path mode f).Interior v := by
  change ∀ e f, e≠f → ∀ v,
    (∃ i : Fin (wireLen mode e+1), i≠0 ∧ i≠Fin.last (wireLen mode e) ∧ wireVertex mode e i=v) →
    ¬ (∃ i : Fin (wireLen mode f+1), i≠0 ∧ i≠Fin.last (wireLen mode f) ∧ wireVertex mode f i=v)
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem path_edge_disjoint (mode : Mode) :
    ∀ e f, e≠f → Disjoint (path mode e).edges (path mode f).edges := by
  cases mode <;> decide +kernel

def expandedSubdivision (mode : Mode) : Subdivision (original mode) (expanded mode) where
  branch := branch mode
  wire := path mode
  interior_avoids_branch := path_not_branch mode
  internal_disjoint := path_internal_disjoint mode
  edge_disjoint := path_edge_disjoint mode

abbrev all (mode : Mode) : Finset (Fin (p mode)) := Finset.univ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem cover (mode : Mode) : ∀ a : Fin (k mode), ∃ e : Fin (p mode), a∈(path mode e).edges := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem no_self (mode : Mode) :
    ∀ e, ((raw mode).cross 0).1 ∈ (path mode e).edges →
      ((raw mode).cross 0).2 ∉ (path mode e).edges := by
  cases mode <;> decide +kernel

def opened (mode : Mode) :
    (raw_checked mode).fragments.OpenedSubdivision (original mode) (all mode) where
  S := { branch := branch mode
         wire := fun e => path mode e.val
         interior_avoids_branch := fun e => path_not_branch mode e.val
         internal_disjoint := fun e f h => path_internal_disjoint mode e.val f.val (fun he => h (Subtype.ext he))
         edge_disjoint := fun e f h => path_edge_disjoint mode e.val f.val (fun he => h (Subtype.ext he)) }
  cover := fun a => by
    obtain ⟨e,he⟩ := cover mode a
    exact ⟨⟨e,Finset.mem_univ _⟩,he⟩
  no_self_event := fun q e => by
    have H : q=0 := Subsingleton.elim _ _
    subst q
    exact no_self mode e.val

def drawing (mode : Mode) : Drawing (original mode) (all mode) := (opened mode).recover

theorem crossing_count (mode : Mode) : (drawing mode).crossings=1 := rfl
theorem crossing_location (mode : Mode) :
    ((drawing mode).event ⟨0,by rw [crossing_count]; decide⟩).location=(0,0) := by
  change realPoint (0,0)=(0,0)
  norm_num [realPoint]

/-- The vertex 6 is inserted only in the planarized graph. -/
def planeCoords (mode : Mode) : List QPt := (coords mode).take 6 ++ [(0,0)] ++ (coords mode).drop 6

def planeWire (w : List ℕ) : List ℕ :=
  if w=[0,3] then [0,6,3]
  else if w=[1,4] then [1,6,4]
  else w.map (fun x => if x<6 then x else x+1)

def planeWires (mode : Mode) : List (List ℕ) := (wires mode).map planeWire
def planeSegments (mode : Mode) : List (ℕ×ℕ) := (planeWires mode).flatMap links

def pn (mode : Mode) : ℕ := (planeCoords mode).length
def pk (mode : Mode) : ℕ := (planeSegments mode).length

theorem pn_pos (mode : Mode) : 0<pn mode := by cases mode <;> decide
theorem pk_pos (mode : Mode) : 0<pk mode := by cases mode <;> decide

def planeRaw (mode : Mode) : Data (pn mode) (pk mode) 0 where
  coord v := (planeCoords mode)[v.val]!
  source i := index (planeSegments mode)[i.val]!.1 (pn_pos mode)
  target i := index (planeSegments mode)[i.val]!.2 (pn_pos mode)
  cross := Fin.elim0
  crossAt := Fin.elim0
  param := Fin.elim0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem plane_pairs (mode : Mode) : ∀ i j, i≠j → (planeRaw mode).PairCheck i j := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem plane_vertices (mode : Mode) : ∀ i j, (planeRaw mode).VertexCheck i j := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem plane_checked (mode : Mode) : (planeRaw mode).Checked where
  coords := by cases mode <;> decide +kernel
  ends := by cases mode <;> decide +kernel
  points := fun a => Fin.elim0 a
  pairs := plane_pairs mode
  vertices := plane_vertices mode
  cross_param := fun k => Fin.elim0 k

def planeDrawing (mode : Mode) : Drawing (plane_checked mode).fragments.opened Data.Checked.allEdges :=
  (plane_checked mode).segment_drawing

theorem plane_zero (mode : Mode) : (planeDrawing mode).crossings=0 := rfl

theorem crossed_branches (mode : Mode) :
    let k : Fin (drawing mode).crossings := ⟨0,by rw [crossing_count]; decide⟩
    ((drawing mode).event k).first.val = index 6 (by cases mode <;> decide : 0<p mode) ∧
    ((drawing mode).event k).second.val = index 7 (by cases mode <;> decide : 0<p mode) := by
  change ((opened mode).owner ((raw mode).cross 0).1).val = _ ∧
    ((opened mode).owner ((raw mode).cross 0).2).val = _
  constructor
  · have hh : ((raw mode).cross 0).1 ∈ (path mode (index 6 (by cases mode <;> decide : 0<p mode))).edges := by
      cases mode <;> decide +kernel
    exact congrArg Subtype.val ((opened mode).owner_unique _
      ⟨index 6 (by cases mode <;> decide : 0<p mode),Finset.mem_univ _⟩ hh)
  · have hh : ((raw mode).cross 0).2 ∈ (path mode (index 7 (by cases mode <;> decide : 0<p mode))).edges := by
      cases mode <;> decide +kernel
    exact congrArg Subtype.val ((opened mode).owner_unique _
      ⟨index 7 (by cases mode <;> decide : 0<p mode),Finset.mem_univ _⟩ hh)

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.drawing
#print axioms Kuratowski.PL.BaseK33.crossing_count
#print axioms Kuratowski.PL.BaseK33.crossed_branches
#print axioms Kuratowski.PL.BaseK33.planeDrawing
#print axioms Kuratowski.PL.BaseK33.plane_zero

