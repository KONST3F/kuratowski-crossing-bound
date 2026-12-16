import PathSlices
import Mathlib.Tactic.FinCases

/-! A four-terminal exceptional replacement on a bipartite base.
The two exterior paths start at distinct nodes on the same side.
Each ends strictly inside the other's branch to the common node
on the opposite side. Both ordinary single-path replacements
would delete the other's target branch. Keeping the suffixes and
exchanging their left attachments resolves this obstruction. -/
namespace Kuratowski.K33CrossedNodeWitness

abbrev Node := Fin 3 ⊕ Fin 3
abbrev Branch := Fin 3 × Fin 3
abbrev Slot := Node ⊕ Fin 2
abbrev Piece := Fin 9 ⊕ Fin 2

def oldCarrier (j : Fin 9) : Branch :=
  ([(1,0),(0,0),(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2)] : List Branch).getD j.val (0,0)

def oldStart (j : Fin 9) : Slot :=
  if j = 0 then .inr 0 else if j = 1 then .inr 1
  else .inl (.inl (oldCarrier j).1)

def compressed : Graph Slot Piece :=
  ⟨Sum.elim (fun j => (oldStart j, .inl (.inr (oldCarrier j).2)))
    (fun j => (.inl (.inl (if j=0 then 0 else 1)), .inr j))⟩

def row (j : Branch) : List Slot :=
  if j = (0,0) then [.inl (.inl 0), .inr 0, .inl (.inr 0)]
  else if j = (1,0) then [.inl (.inl 1), .inr 1, .inl (.inr 0)]
  else [.inl (.inl j.1), .inl (.inr j.2)]

def rowPieces (j : Branch) : List Piece :=
  if j = (0,0) then [.inr 0,.inl 0]
  else if j = (1,0) then [.inr 1,.inl 1]
  else [.inl (Fin.ofNat 9 (if j.1=0 then j.2.val+1 else if j.1=1 then j.2.val+3 else j.2.val+6))]

def len (j : Branch) : Nat := (rowPieces j).length

def rowAt (j : Branch) (i : Fin (len j+1)) : Slot := (row j).getD i.val (.inr 0)
def rowPiece (j : Branch) (i : Fin (len j)) : Piece := (rowPieces j).getD i.val (.inr 0)
def branchEmbedding : Node ↪ Slot := ⟨Sum.inl,Sum.inl_injective⟩

private theorem len_pos : ∀ j, 0 < len j := by decide
private theorem vertex_inj : ∀ j, Function.Injective (rowAt j) := by
  change ∀ j i k, rowAt j i = rowAt j k → i=k
  decide +kernel
private theorem pieces_inj : ∀ j, Function.Injective (rowPiece j) := by
  change ∀ j i k, rowPiece j i = rowPiece j k → i=k
  decide +kernel
private theorem row_first : ∀ j : Branch, rowAt j 0 = branchEmbedding (.inl j.1) := by decide
private theorem row_last : ∀ j : Branch, rowAt j (Fin.last (len j)) = branchEmbedding (.inr j.2) := by decide
private theorem rows_adjacent : ∀ j i,
    compressed.ends (rowPiece j i) = (rowAt j i.castSucc,rowAt j i.succ) := by decide +kernel

def compressedWire (j : Branch) :
    compressed.Path (branchEmbedding (.inl j.1)) (branchEmbedding (.inr j.2)) where
  length := len j
  positive := len_pos j
  vertex := ⟨rowAt j, vertex_inj j⟩
  edge := ⟨rowPiece j, pieces_inj j⟩
  first := row_first j
  last := row_last j
  adjacent := fun i => Or.inl (rows_adjacent j i)

private theorem avoid : ∀ j b i, i ≠ 0 → i ≠ Fin.last (len j) →
    rowAt j i ≠ branchEmbedding b := by decide +kernel
private theorem inner_apart : ∀ j k : Branch, j ≠ k →
    ∀ i h, i ≠ 0 → i ≠ Fin.last (len j) → h ≠ 0 → h ≠ Fin.last (len k) →
    rowAt j i ≠ rowAt k h := by decide +kernel
private theorem piece_apart : ∀ j k : Branch, j ≠ k →
    ∀ i h, rowPiece j i ≠ rowPiece k h := by decide +kernel

/-- Kernel-checked exact finite table, before expanding old branches. -/
def template : Subdivision Kind.K33.graph compressed where
  branch := branchEmbedding
  wire := compressedWire
  interior_avoids_branch := by
    rintro j b ⟨i,hi,hL,he⟩
    exact avoid j b i hi hL he
  internal_disjoint := by
    rintro j k hjk _ ⟨i,hi,hL,he⟩ ⟨h,hh,hM,hf⟩
    exact inner_apart j k hjk i h hi hL hh hM (he.trans hf.symm)
  edge_disjoint := by
    intro j k hjk
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,hi⟩ := ((compressedWire j).mem_edges e).mp he
    obtain ⟨h,hh⟩ := ((compressedWire k).mem_edges e).mp hf
    exact piece_apart j k hjk i h (hi.trans hh.symm)

theorem short : ∀ j, (template.wire j).length ≤ 2 := by decide +kernel

private theorem first_exterior_used : (Sum.inr (0 : Fin 2) : Piece) ∈ template.edges := by
  exact (template.mem_edges _).mpr ⟨(0,0),( (template.wire (0,0)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩

private theorem second_exterior_used : (Sum.inr (1 : Fin 2) : Piece) ∈ template.edges := by
  exact (template.mem_edges _).mpr ⟨(1,0),( (template.wire (1,0)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩

theorem all_pieces : ∀ j : Piece, j ∈ template.edges := by
  classical
  intro j
  cases j with
  | inl j =>
    fin_cases j <;> first
      | exact (template.mem_edges _).mpr ⟨(0,0),((template.wire (0,0)).mem_edges _).mpr ⟨⟨1,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(1,0),((template.wire (1,0)).mem_edges _).mpr ⟨⟨1,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(0,1),((template.wire (0,1)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(0,2),((template.wire (0,2)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(1,1),((template.wire (1,1)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(1,2),((template.wire (1,2)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(2,0),((template.wire (2,0)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(2,1),((template.wire (2,1)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
      | exact (template.mem_edges _).mpr ⟨(2,2),((template.wire (2,2)).mem_edges _).mpr ⟨⟨0,by decide +kernel⟩,rfl⟩⟩
  | inr j =>
    fin_cases j
    · exact first_exterior_used
    · exact second_exterior_used


def host (k : Fin 2) : Branch := (if k=0 then 1 else 0,0)
theorem host_injective : Function.Injective host := by
  change ∀ x y, host x = host y → x=y
  decide +kernel
theorem oldCarrier_injective : Function.Injective oldCarrier := by
  change ∀ x y, oldCarrier x = oldCarrier y → x=y
  decide +kernel
private theorem same_mark_host : ∀ j k, oldCarrier j=host k →
    (j=0 ∧ k=0) ∨ (j=1 ∧ k=1) := by decide +kernel

open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

structure Marking (D : Subdivision Kind.K33.graph G) where
  cut : ∀ k : Fin 2, Fin ((D.wire (host k)).length+1)
  left : ∀ k, 0 < cut k
  right : ∀ k, cut k < Fin.last (D.wire (host k)).length

namespace Marking
variable {D : Subdivision Kind.K33.graph G} (M : Marking D)

def mark (k : Fin 2) : V := (D.wire (host k)).vertex (M.cut k)
theorem mark_interior (k : Fin 2) : (D.wire (host k)).Interior (M.mark k) :=
  ⟨M.cut k, (ne_of_gt (M.left k)), ne_of_lt (M.right k), rfl⟩

def place : Slot → V := Sum.elim D.branch M.mark

theorem place_inj : Function.Injective M.place := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (D.branch.injective h)
  · exact (D.interior_avoids_branch (host j) i
      (Eq.mp (congrArg (fun z : V => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim
  · exact (D.interior_avoids_branch (host i) j
      (Eq.mp (congrArg (fun z : V => (D.wire (host i)).Interior z) h) (M.mark_interior i))).elim
  · by_cases eq : i=j
    · exact congrArg Sum.inr eq
    · exact (D.internal_disjoint _ _ (fun h => eq (host_injective h)) _ (M.mark_interior i)
        (Eq.mp (congrArg (fun z : V => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim

def oldVertex (_M : Marking D) (x : V) : Prop :=
  ∃ j : Branch, ∃ i : Fin ((D.wire j).length+1), (D.wire j).vertex i=x

theorem place_old (j : Slot) : M.oldVertex (M.place j) := by
  cases j with
  | inl j =>
    cases j with
    | inl j => exact ⟨(j,0),0,(D.wire (j,0)).first⟩
    | inr j => exact ⟨(0,j),Fin.last (D.wire (0,j)).length,(D.wire (0,j)).last⟩
  | inr j => exact ⟨host j,M.cut j,rfl⟩

def tail (k : Fin 2) : G.Path (M.mark k) (D.branch (.inr 0)) :=
  ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).relabelEnds
    rfl (D.wire (host k)).last

theorem tail_sub (k : Fin 2) : (M.tail k).edges ⊆ (D.wire (host k)).edges := by
  intro e he
  have h : e ∈ ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).edges := he
  obtain ⟨i,_,_,hi⟩ := ((D.wire (host k)).mem_slice_edges (M.right k) e).mp h
  exact ((D.wire (host k)).mem_edges e).mpr ⟨i,hi⟩

theorem tail_int (k : Fin 2) (x : V) : (M.tail k).Interior x → (D.wire (host k)).Interior x := by
  exact (D.wire (host k)).slice_interior (M.right k) x

theorem tail_avoids_own_mark (k : Fin 2) : ¬ (M.tail k).Interior (M.mark k) := by
  intro h
  have h' : ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).Interior (M.mark k) := h
  obtain ⟨i,hi,_,he⟩ := ((D.wire (host k)).slice_interior_exact (M.right k) _).mp h'
  have eq : i = M.cut k := (D.wire (host k)).vertex.injective he
  exact (Nat.ne_of_gt hi) (congrArg Fin.val eq)

def oldWire (j : Fin 9) :
    G.Path (M.place (compressed.ends (.inl j)).1) (M.place (compressed.ends (.inl j)).2) := by
  refine Fin.cases (M.tail 0) ?_ j
  intro j
  refine Fin.cases (M.tail 1) ?_ j
  intro j
  refine Fin.cases (D.wire (0,1)) ?_ j
  intro j
  refine Fin.cases (D.wire (0,2)) ?_ j
  intro j
  refine Fin.cases (D.wire (1,1)) ?_ j
  intro j
  refine Fin.cases (D.wire (1,2)) ?_ j
  intro j
  refine Fin.cases (D.wire (2,0)) ?_ j
  intro j
  refine Fin.cases (D.wire (2,1)) ?_ j
  intro j
  refine Fin.cases (D.wire (2,2)) ?_ j
  intro j
  exact Fin.elim0 j

theorem oldWire_sub (j : Fin 9) : (M.oldWire j).edges ⊆ (D.wire (oldCarrier j)).edges := by
  fin_cases j
  · exact M.tail_sub 0
  · exact M.tail_sub 1
  all_goals exact fun _ h => h

theorem oldWire_int (j : Fin 9) (x : V) :
    (M.oldWire j).Interior x → (D.wire (oldCarrier j)).Interior x := by
  fin_cases j
  · exact M.tail_int 0 x
  · exact M.tail_int 1 x
  all_goals exact id

theorem oldWire_avoids (j : Fin 9) (k : Slot) : ¬ (M.oldWire j).Interior (M.place k) := by
  intro h
  cases k with
  | inl k => exact D.interior_avoids_branch (oldCarrier j) k (M.oldWire_int j _ h)
  | inr k =>
    by_cases he : oldCarrier j = host k
    · rcases same_mark_host j k he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact M.tail_avoids_own_mark 0 h
      · exact M.tail_avoids_own_mark 1 h
    · exact D.internal_disjoint _ _ he _ (M.oldWire_int j _ h) (M.mark_interior k)

theorem oldWire_support (j : Fin 9) : (M.oldWire j).edges ⊆ D.edges := by
  intro e he
  exact (D.mem_edges e).mpr ⟨oldCarrier j,M.oldWire_sub j he⟩

theorem oldWire_inside (j : Fin 9) (x : V) :
    (M.oldWire j).Interior x → M.oldVertex x := by
  intro he
  obtain ⟨i,_,_,hi⟩ := M.oldWire_int j x he
  exact ⟨oldCarrier j,i,hi⟩

/-- Literal exterior wires before suppression, with disjointness of positions
and edge labels stated independently. -/
structure OutsidePaths where
  path : ∀ k : Fin 2,
    G.Path (M.place (compressed.ends (.inr k)).1) (M.place (compressed.ends (.inr k)).2)
  outside : ∀ k x, (path k).Interior x → ¬ M.oldVertex x
  outsideEdges : ∀ k, Disjoint D.edges (path k).edges
  interiorApart : ∀ i j, i ≠ j → ∀ x, (path i).Interior x → ¬ (path j).Interior x
  edgeApart : ∀ i j, i ≠ j → Disjoint (path i).edges (path j).edges

variable (A : M.OutsidePaths)

def piecePath (j : Piece) :
    G.Path (M.place (compressed.ends j).1) (M.place (compressed.ends j).2) := by
  cases j with
  | inl j => exact M.oldWire j
  | inr j => exact A.path j

def literalEmbedding : Subdivision compressed G where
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
    · exact D.internal_disjoint _ _ (fun h => hjk (congrArg Sum.inl (oldCarrier_injective h))) x
        (M.oldWire_int j x hJ) (M.oldWire_int k x hK)
    · exact A.outside k x hK (M.oldWire_inside j x hJ)
    · exact A.outside j x hJ (M.oldWire_inside k x hK)
    · exact A.interiorApart j k (fun h => hjk (congrArg Sum.inr h)) x hJ hK
  edge_disjoint := by
    intro j k hjk
    rcases j with j|j <;> rcases k with k|k
    · exact (D.edge_disjoint _ _ (fun h => hjk (congrArg Sum.inl (oldCarrier_injective h)))).mono
        (M.oldWire_sub j) (M.oldWire_sub k)
    · exact (A.outsideEdges k).mono (M.oldWire_support j) (fun _ h => h)
    · exact (A.outsideEdges j).symm.mono (fun _ h => h) (M.oldWire_support k)
    · exact A.edgeApart j k (fun h => hjk (congrArg Sum.inr h))

/-- The nonlocal witness is constructed from the supplied core and
actual exterior paths, not assumed as an auxiliary subdivision. -/
def witness : Subdivision Kind.K33.graph G :=
  (M.literalEmbedding A).composeShort template short

theorem complete_support (e : E) :
    e ∈ (M.witness A).edges ↔
      (∃ j : Fin 9, e ∈ (M.oldWire j).edges) ∨
      e ∈ (A.path 0).edges ∨ e ∈ (A.path 1).edges := by
  change e ∈ ((M.literalEmbedding A).composeShort template short).edges ↔ _
  rw [Subdivision.composeShort_edge_exact]
  constructor
  · rintro ⟨j,_,hj⟩
    cases j with
    | inl j => exact Or.inl ⟨j,hj⟩
    | inr j =>
      fin_cases j
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
  · rintro (⟨j,hj⟩|hj|hj)
    · exact ⟨.inl j,all_pieces _,hj⟩
    · exact ⟨.inr 0,first_exterior_used,hj⟩
    · exact ⟨.inr 1,second_exterior_used,hj⟩

theorem exterior_exact :
    (M.witness A).edges \ D.edges = (A.path 0).edges ∪ (A.path 1).edges := by
  ext e
  rw [Finset.mem_sdiff, Finset.mem_union, M.complete_support A e]
  constructor
  · rintro ⟨⟨j,hj⟩|h,hno⟩
    · exact (hno (M.oldWire_support j hj)).elim
    · exact h
  · intro h
    refine ⟨Or.inr h,?_⟩
    rcases h with hp|hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 0) he hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 1) he hp


def initial (k : Fin 2) := (D.wire (host k)).slice 0 (M.cut k) (M.left k)

theorem tail_footprint (k : Fin 2) :
    (M.tail k).edges = (D.wire (host k)).edges \ (M.initial k).edges := by
  let W := D.wire (host k)
  have he : (M.initial k).edges ∪ (M.tail k).edges = W.edges :=
    (W.adjacent_slices_edges_union (M.left k) (M.right k)).trans W.full_slice_edges
  have hd : Disjoint (M.initial k).edges (M.tail k).edges :=
    W.adjacent_slices_edges_disjoint (M.left k) (M.right k)
  ext e
  rw [Finset.mem_sdiff, ← he,Finset.mem_union]
  exact ⟨fun h => ⟨Or.inr h,fun hh => Finset.disjoint_left.mp hd hh h⟩,
    fun ⟨h,hh⟩ => h.resolve_left hh⟩

theorem prefix_sub (k : Fin 2) : (M.initial k).edges ⊆ (D.wire (host k)).edges := by
  intro e he
  obtain ⟨i,_,_,hi⟩ := ((D.wire (host k)).mem_slice_edges (M.left k) e).mp he
  exact ((D.wire (host k)).mem_edges _).mpr ⟨i,hi⟩

private theorem oldCarrier_surj : ∀ t : Branch, ∃ j, oldCarrier j=t := by decide +kernel

/-- Precisely the two open-ended prefixes disappear from the old footprint.
All other original edge labels remain, independent of edge orientation. -/
theorem old_footprint (e : E) :
    (∃ j : Fin 9, e ∈ (M.oldWire j).edges) ↔
      e ∈ D.edges \ ((M.initial 0).edges ∪ (M.initial 1).edges) := by
  rw [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨M.oldWire_support j hj,?_⟩
    rintro (h|h)
    · by_cases eq : oldCarrier j=host 0
      · rcases same_mark_host j 0 eq with ⟨rfl,_⟩|⟨_,bad⟩
        · have hh : e ∈ (M.tail 0).edges := hj
          rw [M.tail_footprint 0] at hh
          exact (Finset.mem_sdiff.mp hh).2 h
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) bad)
      · exact Finset.disjoint_left.mp (D.edge_disjoint _ _ eq)
          (M.oldWire_sub j hj) (M.prefix_sub 0 h)
    · by_cases eq : oldCarrier j=host 1
      · rcases same_mark_host j 1 eq with ⟨_,bad⟩|⟨rfl,_⟩
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) bad.symm)
        · have hh : e ∈ (M.tail 1).edges := hj
          rw [M.tail_footprint 1] at hh
          exact (Finset.mem_sdiff.mp hh).2 h
      · exact Finset.disjoint_left.mp (D.edge_disjoint _ _ eq)
          (M.oldWire_sub j hj) (M.prefix_sub 1 h)
  · rintro ⟨hd,hno⟩
    obtain ⟨w,hw⟩ := (D.mem_edges e).mp hd
    obtain ⟨j,rfl⟩ := oldCarrier_surj w
    refine ⟨j,?_⟩
    fin_cases j
    · change e ∈ (M.tail 0).edges
      rw [M.tail_footprint 0, Finset.mem_sdiff]
      exact ⟨hw,fun h => hno (Or.inl h)⟩
    · change e ∈ (M.tail 1).edges
      rw [M.tail_footprint 1, Finset.mem_sdiff]
      exact ⟨hw,fun h => hno (Or.inr h)⟩
    all_goals exact hw

theorem footprint_exact :
    (M.witness A).edges =
      (D.edges \ ((M.initial 0).edges ∪ (M.initial 1).edges)) ∪
        ((A.path 0).edges ∪ (A.path 1).edges) := by
  ext e
  rw [Finset.mem_union,Finset.mem_union,M.complete_support A e,M.old_footprint e]

theorem branch_preserved : (M.witness A).branch = D.branch := by
  apply Function.Embedding.ext
  intro x
  rfl

/-- Explicit §9.1 residual case: actual paths \(a\to p\in cb\)
and \(c\to q\in ab\) give an actual K₃,₃ witness with exactly
these exterior edges and exactly the prescribed original suffixes. -/
theorem crossed_same_side
    (P : G.Path (D.branch (.inl 0)) (M.mark 0))
    (Q : G.Path (D.branch (.inl 1)) (M.mark 1))
    (pOld : ∀ x, P.Interior x → ¬ M.oldVertex x)
    (qOld : ∀ x, Q.Interior x → ¬ M.oldVertex x)
    (pEdge : Disjoint D.edges P.edges) (qEdge : Disjoint D.edges Q.edges)
    (ptq : ∀ x, P.Interior x → ¬ Q.Interior x) (peqe : Disjoint P.edges Q.edges) :
    ∃ B : Subdivision Kind.K33.graph G,
      B.branch = D.branch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges ∧
      B.edges = (D.edges \ ((M.initial 0).edges ∪ (M.initial 1).edges)) ∪ (P.edges ∪ Q.edges) := by
  let X (k : Fin 2) : G.Path (M.place (compressed.ends (.inr k)).1)
      (M.place (compressed.ends (.inr k)).2) := by
    refine Fin.cases P ?_ k
    intro k
    refine Fin.cases Q ?_ k
    exact fun j => Fin.elim0 j
  let Y : M.OutsidePaths :=
    { path := X
      outside := by
        intro k
        fin_cases k
        · exact pOld
        · exact qOld
      outsideEdges := by
        intro k
        fin_cases k
        · exact pEdge
        · exact qEdge
      interiorApart := by
        intro i j h x
        fin_cases i <;> fin_cases j
        · exact (h rfl).elim
        · exact ptq x
        · exact fun hq hp => ptq x hp hq
        · exact (h rfl).elim
      edgeApart := by
        intro i j h
        fin_cases i <;> fin_cases j
        · exact (h rfl).elim
        · exact peqe
        · exact peqe.symm
        · exact (h rfl).elim }
  exact ⟨M.witness Y,M.branch_preserved Y,M.exterior_exact Y,M.footprint_exact Y⟩

end Marking

#print axioms template
#print axioms short
#print axioms all_pieces
#print axioms Marking.place_inj
#print axioms Marking.oldWire_avoids
#print axioms Marking.literalEmbedding
#print axioms Marking.witness
#print axioms Marking.complete_support
#print axioms Marking.exterior_exact
#print axioms Marking.tail_footprint
#print axioms Marking.old_footprint
#print axioms Marking.footprint_exact
#print axioms Marking.crossed_same_side

end
end Kuratowski.K33CrossedNodeWitness
