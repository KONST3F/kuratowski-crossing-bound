import Kuratowski.K33CommonCarrierSupport
import PathSlices

/-! K₅ two-part A/D double whole loss.
P joins p∈ab to q∈ac, Q joins r∈bc to s∈de.
The selected new classes are {r,p,e} and {s,b,c}.
The new p--s chain uses p--a--d--s along disjoint old pieces.
Two checked short expansions certify the whole construction. -/
namespace Kuratowski.K5ADDoubleLoss
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

abbrev Node := Fin 5
abbrev Branch := {e : Fin 5 × Fin 5 // e.1 < e.2}
abbrev Slot := Node ⊕ Fin 4
abbrev Piece := Fin 14 ⊕ Fin 2

def ab : Branch := ⟨(0,1),by decide⟩
def ac : Branch := ⟨(0,2),by decide⟩
def ad : Branch := ⟨(0,3),by decide⟩
def ae : Branch := ⟨(0,4),by decide⟩
def bc : Branch := ⟨(1,2),by decide⟩
def bd : Branch := ⟨(1,3),by decide⟩
def be : Branch := ⟨(1,4),by decide⟩
def cd : Branch := ⟨(2,3),by decide⟩
def ce : Branch := ⟨(2,4),by decide⟩
def de : Branch := ⟨(3,4),by decide⟩

def host (k : Fin 4) : Branch := [ab,ac,bc,de].getD k.val ab
private theorem host_inj : Function.Injective host := by
  change ∀ x y, host x=host y → x=y
  decide +kernel

def low (k : Fin 4) : Fin 14 := ⟨2*k.val, by have h := k.isLt; omega⟩
def high (k : Fin 4) : Fin 14 := ⟨2*k.val+1, by have h := k.isLt; omega⟩

def oldCarrier (j : Fin 14) : Branch :=
  [ab,ab,ac,ac,bc,bc,de,de,ad,ae,bd,be,cd,ce].getD j.val ab

private theorem split_host : ∀ j k, oldCarrier j=host k → j=low k ∨ j=high k := by decide +kernel
private theorem split_pair : ∀ j l : Fin 14, j≠l → oldCarrier j=oldCarrier l →
    ∃ k : Fin 4, (j=low k ∧ l=high k) ∨ (l=low k ∧ j=high k) := by decide +kernel

def oldEnds (j : Fin 14) : Slot × Slot :=
  ([(.inl 0,.inr 0),(.inr 0,.inl 1),(.inl 0,.inr 1),(.inr 1,.inl 2),
    (.inl 1,.inr 2),(.inr 2,.inl 2),(.inl 3,.inr 3),(.inr 3,.inl 4),
    (.inl 0,.inl 3),(.inl 0,.inl 4),(.inl 1,.inl 3),(.inl 1,.inl 4),
    (.inl 2,.inl 3),(.inl 2,.inl 4)] : List (Slot × Slot)).getD j.val (.inl 0,.inl 1)

def cutGraph : Graph Slot Piece :=
  ⟨Sum.elim oldEnds (fun k => if k=0 then (.inr 0,.inr 1) else (.inr 2,.inr 3))⟩

def shortGraph : Graph (Fin 8) (Fin 11) :=
  ⟨fun j => ([(4,0),(4,1),(5,2),(6,1),(6,2),(7,3),(0,7),(3,1),(3,2),(4,5),(6,7)] :
      List (Fin 8×Fin 8)).getD j.val (0,1)⟩

/-- A uniform verifier for explicit short path tables; both subdivisions
below supply every condition by reduction of finite labelled data. -/
structure Table {U L V E : Type} (J : Graph U L) (H : Graph V E) where
  branch : U ↪ V
  n : L → Nat
  vx : ∀ j, Fin (n j+1) → V
  ex : ∀ j, Fin (n j) → E
  pos : ∀ j, 0<n j
  vx_inj : ∀ j, Function.Injective (vx j)
  ex_inj : ∀ j, Function.Injective (ex j)
  first : ∀ j, vx j 0=branch (J.ends j).1
  last : ∀ j, vx j (Fin.last (n j))=branch (J.ends j).2
  adjacent : ∀ j i, H.Joins (ex j i) (vx j i.castSucc) (vx j i.succ)
  avoid : ∀ j b i, i≠0 → i≠Fin.last (n j) → vx j i≠branch b
  inner_disj : ∀ j k, j≠k → ∀ i p,
    i≠0 → i≠Fin.last (n j) → p≠0 → p≠Fin.last (n k) → vx j i≠vx k p
  edges_disj : ∀ j k, j≠k → ∀ i p, ex j i≠ex k p

namespace Table
variable {U L V E : Type} {J : Graph U L} {H : Graph V E} (T : Table J H)

def wire (j : L) : H.Path (T.branch (J.ends j).1) (T.branch (J.ends j).2) where
  length := T.n j
  positive := T.pos j
  vertex := ⟨T.vx j,T.vx_inj j⟩
  edge := ⟨T.ex j,T.ex_inj j⟩
  first := T.first j
  last := T.last j
  adjacent := T.adjacent j

def subdivision : Subdivision J H where
  branch := T.branch
  wire := T.wire
  interior_avoids_branch := by
    rintro j b ⟨i,hi,hL,he⟩
    exact T.avoid j b i hi hL he
  internal_disjoint := by
    rintro j k hjk _ ⟨i,hi,hL,he⟩ ⟨p,hp,hM,hf⟩
    exact T.inner_disj j k hjk i p hi hL hp hM (he.trans hf.symm)
  edge_disjoint := by
    intro j k hjk
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,hi⟩ := ((T.wire j).mem_edges e).mp he
    obtain ⟨p,hp⟩ := ((T.wire k).mem_edges e).mp hf
    exact T.edges_disj j k hjk i p (hi.trans hp.symm)

theorem mem_support [Fintype L] (e : E) :
    e∈T.subdivision.edges ↔ ∃ j i, T.ex j i=e := by
  rw [Subdivision.mem_edges]
  exact ⟨fun ⟨j,h⟩ => ⟨j,((T.wire j).mem_edges e).mp h⟩,
    fun ⟨j,h⟩ => ⟨j,((T.wire j).mem_edges e).mpr h⟩⟩

end Table

def middleBranch (i : Fin 8) : Slot :=
  ([.inl 0,.inl 1,.inl 2,.inl 4,.inr 0,.inr 1,.inr 2,.inr 3] : List Slot).getD i.val (.inl 0)

def middleEdges (j : Fin 11) : List Piece :=
  ([[.inl 0],[.inl 1],[.inl 3],[.inl 4],[.inl 5],[.inl 7],[.inl 8,.inl 6],
    [.inl 11],[.inl 13],[.inr 0],[.inr 1]] : List (List Piece)).getD j.val [.inl 0]

def middleN (j : Fin 11) := (middleEdges j).length

def middleVertices (j : Fin 11) (i : Fin (middleN j+1)) : Slot :=
  if j=6 ∧ i.val=1 then .inl 3
  else middleBranch (if i=0 then (shortGraph.ends j).1 else (shortGraph.ends j).2)

def middleAt (j : Fin 11) (i : Fin (middleN j)) : Piece :=
  (middleEdges j).getD i.val (.inl 0)

private theorem middle_vx_inj : ∀ j, Function.Injective (middleVertices j) := by
  change ∀ j i k, middleVertices j i=middleVertices j k → i=k
  decide +kernel
private theorem middle_ex_inj : ∀ j, Function.Injective (middleAt j) := by
  change ∀ j i k, middleAt j i=middleAt j k → i=k
  decide +kernel

def middleTable : Table shortGraph cutGraph where
  branch := ⟨middleBranch, by change ∀ i j, middleBranch i=middleBranch j → i=j; decide +kernel⟩
  n := middleN
  vx := middleVertices
  ex := middleAt
  pos := by decide +kernel
  vx_inj := middle_vx_inj
  ex_inj := middle_ex_inj
  first := by decide +kernel
  last := by decide +kernel
  adjacent := by
    change ∀ j i, cutGraph.ends (middleAt j i)=(middleVertices j i.castSucc,middleVertices j i.succ)
       ∨ cutGraph.ends (middleAt j i)=(middleVertices j i.succ,middleVertices j i.castSucc)
    decide +kernel
  avoid := by decide +kernel
  inner_disj := by decide +kernel
  edges_disj := by decide +kernel

theorem middle_short : ∀ j, (middleTable.subdivision.wire j).length≤2 := by decide +kernel

abbrev K33Branch := Fin 3 × Fin 3
abbrev K33Node := Fin 3 ⊕ Fin 3

def topLeft (i : Fin 3) : Fin 8 := [6,4,3].getD i.val 6
def topRight (i : Fin 3) : Fin 8 := [7,1,2].getD i.val 7
def topBranch : K33Node → Fin 8 := Sum.elim topLeft topRight

def topEdges (e : K33Branch) : List (Fin 11) :=
  ([[10],[3],[4],[0,6],[1],[9,2],[5],[7],[8]] : List (List (Fin 11))).getD
    (3*e.1.val+e.2.val) [10]

def topN (e : K33Branch) := (topEdges e).length

def topVertices (j : K33Branch) (i : Fin (topN j+1)) : Fin 8 :=
  if i.val=1 ∧ j=(1,0) then 0 else if i.val=1 ∧ j=(1,2) then 5
  else if i=0 then topLeft j.1 else topRight j.2

def topAt (j : K33Branch) (i : Fin (topN j)) : Fin 11 := (topEdges j).getD i.val 10

private theorem top_vx_inj : ∀ j, Function.Injective (topVertices j) := by
  change ∀ j i k, topVertices j i=topVertices j k → i=k
  decide +kernel
private theorem top_ex_inj : ∀ j, Function.Injective (topAt j) := by
  change ∀ j i k, topAt j i=topAt j k → i=k
  decide +kernel

def topTable : Table Kind.K33.graph shortGraph where
  branch := ⟨topBranch, by change ∀ i j, topBranch i=topBranch j → i=j; decide +kernel⟩
  n := topN
  vx := topVertices
  ex := topAt
  pos := by change ∀ j : K33Branch, 0<topN j; decide +kernel
  vx_inj := top_vx_inj
  ex_inj := top_ex_inj
  first := by decide +kernel
  last := by decide +kernel
  adjacent := by
    change ∀ j i, shortGraph.ends (topAt j i)=(topVertices j i.castSucc,topVertices j i.succ)
       ∨ shortGraph.ends (topAt j i)=(topVertices j i.succ,topVertices j i.castSucc)
    decide +kernel
  avoid := by decide +kernel
  inner_disj := by
    change ∀ j k : K33Branch, j≠k → ∀ i p,
      i≠0 → i≠Fin.last (topN j) → p≠0 → p≠Fin.last (topN k) →
      topVertices j i≠topVertices k p
    decide +kernel
  edges_disj := by
    change ∀ j k : K33Branch, j≠k → ∀ i p, topAt j i≠topAt k p
    decide +kernel

theorem top_short : ∀ j, (topTable.subdivision.wire j).length≤2 := by decide +kernel

private theorem use_all_top : ∀ e : Fin 11, ∃ j i, topAt j i=e := by decide +kernel

def removed (j : Fin 14) : Prop := j=2 ∨ j=9 ∨ j=10 ∨ j=12
private theorem old_piece_use : ∀ j : Fin 14,
    (∃ h i, middleAt h i=(Sum.inl j : Piece)) ↔ ¬removed j := by
  unfold removed
  decide +kernel

private theorem exterior_piece_use : ∀ k : Fin 2, ∃ h i, middleAt h i=(Sum.inr k : Piece) := by
  decide +kernel

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
variable {V₀ : Type u} {F₀ : Type v} {G : Graph V₀ F₀}
open TwoPartWitness (OldVertex)
open K33CommonCarrierSupport (Thread)

structure Marking (D : Subdivision Kind.K5.graph G) where
  cut : ∀ k : Fin 4, Fin ((D.wire (host k)).length+1)
  left : ∀ k, 0 < cut k
  right : ∀ k, cut k < Fin.last (D.wire (host k)).length

namespace Marking
variable {D : Subdivision Kind.K5.graph G} (M : Marking D)

def mark (k : Fin 4) : V₀ := (D.wire (host k)).vertex (M.cut k)
theorem mark_interior (k : Fin 4) : (D.wire (host k)).Interior (M.mark k) :=
  ⟨M.cut k,ne_of_gt (M.left k),ne_of_lt (M.right k),rfl⟩

def place : Slot → V₀ := Sum.elim D.branch M.mark

theorem place_inj : Function.Injective M.place := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (D.branch.injective h)
  · exact (D.interior_avoids_branch (host j) i
      (Eq.mp (congrArg (fun z : V₀ => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim
  · exact (D.interior_avoids_branch (host i) j
      (Eq.mp (congrArg (fun z : V₀ => (D.wire (host i)).Interior z) h) (M.mark_interior i))).elim
  · by_cases eq : i=j
    · exact congrArg Sum.inr eq
    · exact (D.internal_disjoint _ _ (fun h => eq (host_inj h)) _ (M.mark_interior i)
        (Eq.mp (congrArg (fun z : V₀ => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim

theorem place_old (j : Slot) : OldVertex D (M.place j) := by
  cases j with
  | inl j => exact TwoPartWitness.branch_old D j
  | inr j => exact ⟨host j,M.cut j,rfl⟩

def initial (k : Fin 4) : G.Path (D.branch (host k).val.1) (M.mark k) :=
  ((D.wire (host k)).slice 0 (M.cut k) (M.left k)).relabelEnds (D.wire (host k)).first rfl

def tail (k : Fin 4) : G.Path (M.mark k) (D.branch (host k).val.2) :=
  ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).relabelEnds
    rfl (D.wire (host k)).last

theorem slices_union (k : Fin 4) :
    (M.initial k).edges ∪ (M.tail k).edges = (D.wire (host k)).edges :=
  ((D.wire (host k)).adjacent_slices_edges_union (M.left k) (M.right k)).trans
    (D.wire (host k)).full_slice_edges

theorem slices_disjoint (k : Fin 4) : Disjoint (M.initial k).edges (M.tail k).edges :=
  (D.wire (host k)).adjacent_slices_edges_disjoint (M.left k) (M.right k)

theorem initial_index (k : Fin 4) (x : V₀) : (M.initial k).Interior x →
    ∃ i, 0 < i.val ∧ i.val < (M.cut k).val ∧ (D.wire (host k)).vertex i=x :=
  ((D.wire (host k)).slice_interior_exact (M.left k) x).mp

theorem tail_index (k : Fin 4) (x : V₀) : (M.tail k).Interior x →
    ∃ i, (M.cut k).val < i.val ∧ i.val < (D.wire (host k)).length ∧ (D.wire (host k)).vertex i=x :=
  ((D.wire (host k)).slice_interior_exact (M.right k) x).mp

theorem initial_int (k : Fin 4) (x : V₀) : (M.initial k).Interior x →
    (D.wire (host k)).Interior x := (D.wire (host k)).slice_interior (M.left k) x

theorem tail_int (k : Fin 4) (x : V₀) : (M.tail k).Interior x →
    (D.wire (host k)).Interior x := (D.wire (host k)).slice_interior (M.right k) x

theorem slice_initial_avoids (k : Fin 4) : ¬ (M.initial k).Interior (M.mark k) := by
  intro h
  obtain ⟨i,_,hi,he⟩ := M.initial_index k _ h
  have eq := congrArg Fin.val ((D.wire (host k)).vertex.injective he)
  omega

theorem slice_tail_avoids (k : Fin 4) : ¬ (M.tail k).Interior (M.mark k) := by
  intro h
  obtain ⟨i,hi,_,he⟩ := M.tail_index k _ h
  have eq := congrArg Fin.val ((D.wire (host k)).vertex.injective he)
  omega

theorem slice_interiors_disjoint (k : Fin 4) (x : V₀) : (M.initial k).Interior x →
    ¬ (M.tail k).Interior x := by
  intro h hh
  obtain ⟨i,_,hi,he⟩ := M.initial_index k x h
  obtain ⟨j,hj,_,hf⟩ := M.tail_index k x hh
  have eq := congrArg Fin.val ((D.wire (host k)).vertex.injective (he.trans hf.symm))
  omega

def oldWire (j : Fin 14) :
    G.Path (M.place (cutGraph.ends (.inl j)).1) (M.place (cutGraph.ends (.inl j)).2) := by
  refine Fin.cases (M.initial 0) ?_ j
  intro j
  refine Fin.cases (M.tail 0) ?_ j
  intro j
  refine Fin.cases (M.initial 1) ?_ j
  intro j
  refine Fin.cases (M.tail 1) ?_ j
  intro j
  refine Fin.cases (M.initial 2) ?_ j
  intro j
  refine Fin.cases (M.tail 2) ?_ j
  intro j
  refine Fin.cases (M.initial 3) ?_ j
  intro j
  refine Fin.cases (M.tail 3) ?_ j
  intro j
  refine Fin.cases (D.wire ad) ?_ j
  intro j
  refine Fin.cases (D.wire ae) ?_ j
  intro j
  refine Fin.cases (D.wire bd) ?_ j
  intro j
  refine Fin.cases (D.wire be) ?_ j
  intro j
  refine Fin.cases (D.wire cd) ?_ j
  intro j
  refine Fin.cases (D.wire ce) ?_ j
  intro j
  exact Fin.elim0 j

theorem oldWire_low_edges (k : Fin 4) : (M.oldWire (low k)).edges=(M.initial k).edges := by
  fin_cases k <;> rfl
theorem oldWire_high_edges (k : Fin 4) : (M.oldWire (high k)).edges=(M.tail k).edges := by
  fin_cases k <;> rfl
theorem oldWire_low_int (k : Fin 4) (x : V₀) :
    (M.oldWire (low k)).Interior x ↔ (M.initial k).Interior x := by fin_cases k <;> rfl
theorem oldWire_high_int (k : Fin 4) (x : V₀) :
    (M.oldWire (high k)).Interior x ↔ (M.tail k).Interior x := by fin_cases k <;> rfl

theorem oldWire_sub (j : Fin 14) : (M.oldWire j).edges ⊆ (D.wire (oldCarrier j)).edges := by
  intro e he
  fin_cases j
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 0)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 0)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 1)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 1)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 2)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 2)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 3)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset F₀ => e ∈ S) (M.slices_union 3)) (Finset.mem_union.mpr (.inr he))
  all_goals exact he

theorem oldWire_int (j : Fin 14) (x : V₀) :
    (M.oldWire j).Interior x → (D.wire (oldCarrier j)).Interior x := by
  fin_cases j
  · exact M.initial_int 0 x
  · exact M.tail_int 0 x
  · exact M.initial_int 1 x
  · exact M.tail_int 1 x
  · exact M.initial_int 2 x
  · exact M.tail_int 2 x
  · exact M.initial_int 3 x
  · exact M.tail_int 3 x
  all_goals exact id

theorem oldWire_avoids (j : Fin 14) (k : Slot) : ¬ (M.oldWire j).Interior (M.place k) := by
  intro h
  cases k with
  | inl k => exact D.interior_avoids_branch (oldCarrier j) k (M.oldWire_int j _ h)
  | inr k =>
    by_cases he : oldCarrier j=host k
    · rcases split_host j k he with rfl|rfl
      · exact M.slice_initial_avoids k ((M.oldWire_low_int k _).mp h)
      · exact M.slice_tail_avoids k ((M.oldWire_high_int k _).mp h)
    · exact D.internal_disjoint _ _ he _ (M.oldWire_int j _ h) (M.mark_interior k)

theorem oldWires_int_apart (j l : Fin 14) (h : j≠l) (x : V₀) : (M.oldWire j).Interior x →
    ¬ (M.oldWire l).Interior x := by
  intro hj hl
  by_cases eq : oldCarrier j=oldCarrier l
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := split_pair j l h eq
    · exact M.slice_interiors_disjoint k x ((M.oldWire_low_int k _).mp hj)
        ((M.oldWire_high_int k _).mp hl)
    · exact M.slice_interiors_disjoint k x ((M.oldWire_low_int k _).mp hl)
        ((M.oldWire_high_int k _).mp hj)
  · exact D.internal_disjoint _ _ eq x (M.oldWire_int j x hj) (M.oldWire_int l x hl)

theorem oldWires_edge_apart (j l : Fin 14) (h : j≠l) : Disjoint (M.oldWire j).edges (M.oldWire l).edges := by
  by_cases eq : oldCarrier j=oldCarrier l
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := split_pair j l h eq
    · rw [M.oldWire_low_edges,M.oldWire_high_edges]
      exact M.slices_disjoint k
    · rw [M.oldWire_low_edges,M.oldWire_high_edges]
      exact (M.slices_disjoint k).symm
  · exact (D.edge_disjoint _ _ eq).mono (M.oldWire_sub j) (M.oldWire_sub l)

theorem oldWire_support (j : Fin 14) : (M.oldWire j).edges ⊆ D.edges := by
  intro e he
  exact (D.mem_edges e).mpr ⟨oldCarrier j,M.oldWire_sub j he⟩

theorem oldWire_inside (j : Fin 14) (x : V₀) :
    (M.oldWire j).Interior x → OldVertex D x := by
  intro he
  obtain ⟨i,_,_,hi⟩ := M.oldWire_int j x he
  exact ⟨oldCarrier j,i,hi⟩

/-- Literal exterior wires before suppression, with disjointness of positions
and edge labels stated independently. -/
structure OutsidePaths where
  path : ∀ k : Fin 2,
    G.Path (M.place (cutGraph.ends (.inr k)).1) (M.place (cutGraph.ends (.inr k)).2)
  outside : ∀ k x, (path k).Interior x → ¬ OldVertex D x
  outsideEdges : ∀ k, Disjoint D.edges (path k).edges
  interiorApart : ∀ i j, i ≠ j → ∀ x, (path i).Interior x → ¬ (path j).Interior x
  edgeApart : ∀ i j, i ≠ j → Disjoint (path i).edges (path j).edges

variable (A : M.OutsidePaths)

def piecePath (j : Piece) :
    G.Path (M.place (cutGraph.ends j).1) (M.place (cutGraph.ends j).2) := by
  cases j with
  | inl j => exact M.oldWire j
  | inr j => exact A.path j

def literalEmbedding : Subdivision cutGraph G where
  branch := ⟨M.place,M.place_inj⟩
  wire := M.piecePath A
  interior_avoids_branch := by
    intro j k h
    cases j with
    | inl j => exact M.oldWire_avoids j k h
    | inr j => exact A.outside j _ h (M.place_old k)
  internal_disjoint := by
    intro j k hjk x hJ hK
    rcases j with j|j <;> rcases k with k|k
    · exact M.oldWires_int_apart j k (fun h => hjk (congrArg Sum.inl h)) x hJ hK
    · exact A.outside k x hK (M.oldWire_inside j x hJ)
    · exact A.outside j x hJ (M.oldWire_inside k x hK)
    · exact A.interiorApart j k (fun h => hjk (congrArg Sum.inr h)) x hJ hK
  edge_disjoint := by
    intro j k hjk
    rcases j with j|j <;> rcases k with k|k
    · exact M.oldWires_edge_apart j k (fun h => hjk (congrArg Sum.inl h))
    · exact (A.outsideEdges k).mono (M.oldWire_support j) (fun _ h => h)
    · exact (A.outsideEdges j).symm.mono (fun _ h => h) (M.oldWire_support k)
    · exact A.edgeApart j k (fun h => hjk (congrArg Sum.inr h))


def primer : Subdivision shortGraph G :=
  (M.literalEmbedding A).composeShort middleTable.subdivision middle_short

def witness : Subdivision Kind.K33.graph G :=
  (M.primer A).composeShort topTable.subdivision top_short

theorem raw_use (e : F₀) :
    e∈(M.witness A).edges ↔
      ∃ (j : Fin 11) (i : Fin (middleN j)), e∈(M.piecePath A (middleAt j i)).edges := by
  change e∈((M.primer A).composeShort topTable.subdivision top_short).edges ↔ _
  rw [Subdivision.composeShort_edge_exact]
  constructor
  · rintro ⟨j,_,hj⟩
    have h : e∈((M.literalEmbedding A).expandedShort (middleTable.subdivision.wire j)
      (middle_short j)).edges := hj
    obtain ⟨p,hp,he⟩ := ((M.literalEmbedding A).expandedShort_mem_edges
      (middleTable.subdivision.wire j) (middle_short j) e).mp h
    obtain ⟨i,hi⟩ := ((middleTable.wire j).mem_edges p).mp hp
    exact ⟨j,i,Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) hi.symm) he⟩
  · rintro ⟨j,i,he⟩
    refine ⟨j,(topTable.mem_support j).mpr (use_all_top j),?_⟩
    exact ((M.literalEmbedding A).expandedShort_mem_edges
      (middleTable.subdivision.wire j) (middle_short j) e).mpr
      ⟨middleAt j i,((middleTable.wire j).mem_edges _).mpr ⟨i,rfl⟩,he⟩

theorem support_exact (e : F₀) :
    e∈(M.witness A).edges ↔
      (∃ j : Fin 14, ¬removed j ∧ e∈(M.oldWire j).edges) ∨ e∈(A.path 0).edges ∨ e∈(A.path 1).edges := by
  rw [M.raw_use A e]
  constructor
  · rintro ⟨j,i,h⟩
    cases he : middleAt j i with
    | inl k =>
      have h' : e∈(M.piecePath A (.inl k)).edges :=
        Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) he) h
      exact .inl ⟨k,(old_piece_use k).mp ⟨j,i,he⟩,h'⟩
    | inr k =>
      have h' : e∈(A.path k).edges :=
        Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) he) h
      fin_cases k
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  · rintro (⟨k,hk,h⟩|h|h)
    · obtain ⟨j,i,hi⟩ := (old_piece_use k).mpr hk
      exact ⟨j,i,Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) hi.symm) h⟩
    · obtain ⟨j,i,hi⟩ := exterior_piece_use 0
      exact ⟨j,i,Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) hi.symm) h⟩
    · obtain ⟨j,i,hi⟩ := exterior_piece_use 1
      exact ⟨j,i,Eq.mp (congrArg (fun p : Piece => e∈(M.piecePath A p).edges) hi.symm) h⟩

theorem exterior_exact :
    (M.witness A).edges\D.edges=(A.path 0).edges∪(A.path 1).edges := by
  ext e
  rw [Finset.mem_sdiff,Finset.mem_union,M.support_exact A e]
  constructor
  · rintro ⟨⟨j,_,hj⟩|h,hno⟩
    · exact (hno (M.oldWire_support j hj)).elim
    · exact h
  · intro h
    refine ⟨.inr h,?_⟩
    rcases h with hp|hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 0) he hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 1) he hp

/-- Literal old pieces omitted by both-level expansion: a--q, ae, bd, cd. -/
def omissions : Finset F₀ :=
  (M.oldWire 2).edges∪((M.oldWire 9).edges∪((M.oldWire 10).edges∪(M.oldWire 12).edges))

theorem mem_omissions (e : F₀) :
    e∈M.omissions ↔ ∃ j : Fin 14, removed j ∧ e∈(M.oldWire j).edges := by
  rw [omissions]
  simp only [Finset.mem_union,removed]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨2,.inl rfl,h⟩
    · exact ⟨9,.inr (.inl rfl),h⟩
    · exact ⟨10,.inr (.inr (.inl rfl)),h⟩
    · exact ⟨12,.inr (.inr (.inr rfl)),h⟩
  · rintro ⟨j,rfl|rfl|rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

private theorem original_cases : ∀ j : Branch,
    (∃ k, host k=j) ∨ ∃ l : Fin 14, 8≤l.val ∧ oldCarrier l=j := by decide +kernel

theorem all_old_pieces (e : F₀) : e∈D.edges ↔ ∃ j : Fin 14, e∈(M.oldWire j).edges := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (D.mem_edges e).mp h
    rcases original_cases j with ⟨k,rfl⟩|⟨i,hi,rfl⟩
    · have h := Finset.mem_union.mp (Eq.mp (congrArg (fun S : Finset F₀ => e∈S)
        (M.slices_union k).symm) hj)
      rcases h with h|h
      · exact ⟨low k,Eq.mp (congrArg (fun S : Finset F₀ => e∈S)
          (M.oldWire_low_edges k).symm) h⟩
      · exact ⟨high k,Eq.mp (congrArg (fun S : Finset F₀ => e∈S)
          (M.oldWire_high_edges k).symm) h⟩
    · refine ⟨i,?_⟩
      fin_cases i <;> first | exact hj | (simp at hi)
  · rintro ⟨j,h⟩
    exact M.oldWire_support j h

theorem kept_exact (e : F₀) :
    (∃ j : Fin 14, ¬removed j ∧ e∈(M.oldWire j).edges) ↔ e∈D.edges\M.omissions := by
  rw [Finset.mem_sdiff,M.mem_omissions]
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨M.oldWire_support j he,?_⟩
    rintro ⟨k,hk,he'⟩
    exact Finset.disjoint_left.mp (M.oldWires_edge_apart j k (fun h => hj (h.symm ▸ hk))) he he'
  · rintro ⟨hd,hno⟩
    obtain ⟨j,hj⟩ := (M.all_old_pieces e).mp hd
    exact ⟨j,fun hh => hno ⟨j,hh,hj⟩,hj⟩

theorem footprint_exact :
    (M.witness A).edges=(D.edges\M.omissions)∪((A.path 0).edges∪(A.path 1).edges) := by
  ext e
  rw [Finset.mem_union,Finset.mem_union,M.support_exact A e,M.kept_exact]


theorem omissions_named : M.omissions=(M.initial 1).edges∪
    ((D.wire ae).edges∪((D.wire bd).edges∪(D.wire cd).edges)) := rfl

end Marking

section PhysicalCharge
open scoped BigOperators
variable {D : Subdivision Kind.K5.graph G} {B : Subdivision Kind.K33.graph G}
variable {a b c d : V₀} {P : Thread G a b} {Q : Thread G c d}
variable {partP partQ : Finset F₀}

/-- A part-tagged physical ticket when the base K₅ and the resulting
K₃,₃ have different prototypes. -/
structure PaidAD (D : Subdivision Kind.K5.graph G) (B : Subdivision Kind.K33.graph G)
    (P : Thread G a b) (Q : Thread G c d) (partP partQ : Finset F₀) : Prop where
  exterior : B.edges\D.edges=P.path.edges∪Q.path.edges
  firstPart : (B.edges\D.edges)∩partP=P.path.edges
  secondPart : (B.edges\D.edges)∩partQ=Q.path.edges
  chargeP : P.charged∈B.edges
  chargeQ : Q.charged∈B.edges
  distinct : P.charged≠Q.charged

theorem PaidAD.decode_first (H : PaidAD D B P Q partP partQ) (e : F₀) :
    e∈(B.edges\D.edges)∩partP ∧ G.Incident e b ↔ e=P.charged := by
  rw [H.firstPart]
  exact ⟨fun h => P.incident_at_target e h.1 h.2,fun h => h.symm ▸
    ⟨P.has_charged,P.charged_at_target⟩⟩

theorem PaidAD.decode_second (H : PaidAD D B P Q partP partQ) (e : F₀) :
    e∈(B.edges\D.edges)∩partQ ∧ G.Incident e d ↔ e=Q.charged := by
  rw [H.secondPart]
  exact ⟨fun h => Q.incident_at_target e h.1 h.2,fun h => h.symm ▸
    ⟨Q.has_charged,Q.charged_at_target⟩⟩

theorem PaidAD.tariff (H : PaidAD D B P Q partP partQ) (w : F₀→ℕ)
    (positive : ∀ e∈B.edges, 1≤w e) : w P.charged*w Q.charged ≤ ∏ e ∈ B.edges, w e := by
  have hh : ({P.charged,Q.charged} : Finset F₀)⊆B.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|hs
    · exact H.chargeP
    · rw [Finset.mem_singleton.mp hs]
      exact H.chargeQ
  calc
    w P.charged*w Q.charged = ∏ e ∈ ({P.charged,Q.charged}:Finset F₀), w e := by
      simp [H.distinct]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hh (fun e he _ => positive e he)

end PhysicalCharge

section Main
variable {D : Subdivision Kind.K5.graph G} (M : Marking D)

/-- The double whole-branch loss obstruction for A followed by D:
P joins ab/ac marks and Q the marks on the two wholly discarded
bc/de branches. The construction bypasses both losses physically. -/
theorem native_ad_double_loss
    (P : Thread G (M.mark 0) (M.mark 1)) (Q : Thread G (M.mark 2) (M.mark 3))
    (partP partQ : Finset F₀)
    (apart : Disjoint partP partQ) (pSide : P.path.edges⊆partP) (qSide : Q.path.edges⊆partQ)
    (pOld : Disjoint D.edges P.path.edges) (qOld : Disjoint D.edges Q.path.edges)
    (pOutside : ∀ x, P.path.Interior x → ¬ OldVertex D x)
    (qOutside : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (pqI : ∀ x, P.path.Interior x → ¬ Q.path.Interior x) :
    ∃ B : Subdivision Kind.K33.graph G, PaidAD D B P Q partP partQ ∧
      B.edges=(D.edges\M.omissions)∪(P.path.edges∪Q.path.edges) := by
  let X (k : Fin 2) : G.Path (M.place (cutGraph.ends (.inr k)).1)
      (M.place (cutGraph.ends (.inr k)).2) := by
    refine Fin.cases P.path ?_ k
    intro k
    refine Fin.cases Q.path ?_ k
    exact fun k => Fin.elim0 k
  let A : M.OutsidePaths :=
    { path := X
      outside := by
        intro k
        fin_cases k
        · exact pOutside
        · exact qOutside
      outsideEdges := by
        intro k
        fin_cases k
        · exact pOld
        · exact qOld
      interiorApart := by
        intro k j ne x
        fin_cases k <;> fin_cases j
        · exact (ne rfl).elim
        · exact pqI x
        · exact fun hq hp => pqI x hp hq
        · exact (ne rfl).elim
      edgeApart := by
        intro k j ne
        fin_cases k <;> fin_cases j
        · exact (ne rfl).elim
        · exact apart.mono pSide qSide
        · exact apart.symm.mono qSide pSide
        · exact (ne rfl).elim }
  let B := M.witness A
  have he : B.edges\D.edges=P.path.edges∪Q.path.edges := M.exterior_exact A
  have hp : (B.edges\D.edges)∩partP=P.path.edges := by
    rw [he]
    ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inl h,pSide h⟩⟩
    rintro ⟨h|h,ha⟩
    · exact h
    · exact (Finset.disjoint_left.mp apart ha (qSide h)).elim
  have hq : (B.edges\D.edges)∩partQ=Q.path.edges := by
    rw [he]
    ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inr h,qSide h⟩⟩
    rintro ⟨h|h,ha⟩
    · exact (Finset.disjoint_left.mp apart (pSide h) ha).elim
    · exact h
  refine ⟨B,⟨he,hp,hq,?_,?_,?_⟩,M.footprint_exact A⟩
  · exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => P.charged∈S) he.symm)
      (Finset.mem_union.mpr (.inl P.has_charged)))).1
  · exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => Q.charged∈S) he.symm)
      (Finset.mem_union.mpr (.inr Q.has_charged)))).1
  · intro h
    exact Finset.disjoint_left.mp apart (pSide P.has_charged)
      (Eq.mp (congrArg (fun e : F₀ => e∈partQ) h.symm) (qSide Q.has_charged))

end Main

#print axioms middleTable
#print axioms topTable
#print axioms Marking.literalEmbedding
#print axioms Marking.support_exact
#print axioms Marking.footprint_exact
#print axioms Marking.omissions_named
#print axioms PaidAD.decode_first
#print axioms PaidAD.decode_second
#print axioms PaidAD.tariff
#print axioms native_ad_double_loss

end
end Kuratowski.K5ADDoubleLoss
