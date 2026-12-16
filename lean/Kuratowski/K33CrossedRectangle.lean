import PathSlices
import Mathlib.Tactic.FinCases

/-! Four marks in an alternating rectangle of a subdivided K₃,₃.
The old rectangle has corners a,b,c,d, with a,c in one class.
The two disjoint exterior paths connect marks on opposite
branches, p∈ab to q∈cd and r∈ad to s∈cb. Keep the rectangle
and a--g--c, and suppress the old nodes b,d,g. -/
namespace Kuratowski.K33CrossedRectangle

abbrev Node := Fin 3 ⊕ Fin 3
abbrev Branch := Fin 3 × Fin 3
abbrev Slot := Fin 5 ⊕ Fin 4
abbrev Piece := Fin 10 ⊕ Fin 2

def anchor (i : Fin 5) : Node :=
  ([.inl 0,.inl 1,.inr 0,.inr 1,.inr 2] : List Node).getD i.val (.inl 0)

def host (k : Fin 4) : Branch :=
  ([(0,0),(1,1),(0,1),(1,0)] : List Branch).getD k.val (0,0)

private theorem anchor_inj : Function.Injective anchor := by
  change ∀ x y, anchor x=anchor y → x=y
  decide +kernel

private theorem host_inj : Function.Injective host := by
  change ∀ x y, host x=host y → x=y
  decide +kernel

def low (k : Fin 4) : Fin 10 := ⟨2*k.val, by have h := k.isLt; omega⟩
def high (k : Fin 4) : Fin 10 := ⟨2*k.val+1, by have h := k.isLt; omega⟩

def oldCarrier (j : Fin 10) : Branch :=
  ([(0,0),(0,0),(1,1),(1,1),(0,1),(0,1),(1,0),(1,0),(0,2),(1,2)] : List Branch).getD j.val (0,0)

private theorem carrier_low : ∀ k, oldCarrier (low k)=host k := by decide +kernel
private theorem carrier_high : ∀ k, oldCarrier (high k)=host k := by decide +kernel

private theorem split_host : ∀ j k, oldCarrier j=host k → j=low k ∨ j=high k := by decide +kernel

private theorem split_pair : ∀ j l : Fin 10, j≠l → oldCarrier j=oldCarrier l →
    ∃ k : Fin 4, (j=low k ∧ l=high k) ∨ (l=low k ∧ j=high k) := by decide +kernel

def oldEnds (j : Fin 10) : Slot × Slot :=
  ([(.inl 0,.inr 0),(.inr 0,.inl 2),(.inl 1,.inr 1),(.inr 1,.inl 3),
    (.inl 0,.inr 2),(.inr 2,.inl 3),(.inl 1,.inr 3),(.inr 3,.inl 2),
    (.inl 0,.inl 4),(.inl 1,.inl 4)] : List (Slot × Slot)).getD j.val (.inl 0,.inl 4)

def compressed : Graph Slot Piece :=
  ⟨Sum.elim oldEnds (fun k => if k=0 then (.inr 0,.inr 1) else (.inr 2,.inr 3))⟩

def left (i : Fin 3) : Slot :=
  ([.inl 0,.inr 1,.inr 3] : List Slot).getD i.val (.inl 0)
def right (i : Fin 3) : Slot :=
  ([.inl 1,.inr 0,.inr 2] : List Slot).getD i.val (.inl 1)

def branchFun : Node → Slot := Sum.elim left right

def row (j : Branch) : List Slot :=
  if j=(0,0) then [.inl 0,.inl 4,.inl 1]
  else if j=(1,2) then [.inr 1,.inl 3,.inr 2]
  else if j=(2,1) then [.inr 3,.inl 2,.inr 0]
  else [left j.1,right j.2]

def rowPieces (j : Branch) : List Piece :=
  ([[.inl 8,.inl 9],[.inl 0],[.inl 4],[.inl 2],[.inr 0],[.inl 3,.inl 5],
    [.inl 6],[.inl 7,.inl 1],[.inr 1]] : List (List Piece)).getD (3*j.1.val+j.2.val) [.inl 8]

def len (j : Branch) : Nat := (rowPieces j).length

def rowAt (j : Branch) (i : Fin (len j+1)) : Slot := (row j).getD i.val (.inl 0)
def rowPiece (j : Branch) (i : Fin (len j)) : Piece := (rowPieces j).getD i.val (.inl 0)

private theorem branch_inj : Function.Injective branchFun := by
  change ∀ x y, branchFun x=branchFun y → x=y
  decide +kernel

private theorem len_pos : ∀ j, 0<len j := by decide +kernel
private theorem vertex_inj : ∀ j, Function.Injective (rowAt j) := by
  change ∀ j i h, rowAt j i=rowAt j h → i=h
  decide +kernel
private theorem piece_inj : ∀ j, Function.Injective (rowPiece j) := by
  change ∀ j i h, rowPiece j i=rowPiece j h → i=h
  decide +kernel
private theorem first_row : ∀ j : Branch, rowAt j 0=left j.1 := by decide +kernel
private theorem last_row : ∀ j : Branch, rowAt j (Fin.last (len j))=right j.2 := by decide +kernel
private theorem adjacent_row : ∀ j i,
    compressed.ends (rowPiece j i)=(rowAt j i.castSucc,rowAt j i.succ) ∨
    compressed.ends (rowPiece j i)=(rowAt j i.succ,rowAt j i.castSucc) := by decide +kernel

def compressedWire (j : Branch) : compressed.Path (left j.1) (right j.2) where
  length := len j
  positive := len_pos j
  vertex := ⟨rowAt j,vertex_inj j⟩
  edge := ⟨rowPiece j,piece_inj j⟩
  first := first_row j
  last := last_row j
  adjacent := adjacent_row j

private theorem avoid : ∀ j b i, i≠0 → i≠Fin.last (len j) →
    rowAt j i≠branchFun b := by decide +kernel
private theorem inner_apart : ∀ j k : Branch, j≠k → ∀ i h,
    i≠0 → i≠Fin.last (len j) → h≠0 → h≠Fin.last (len k) →
    rowAt j i≠rowAt k h := by decide +kernel
private theorem piece_apart : ∀ j k : Branch, j≠k →
    ∀ i h, rowPiece j i≠rowPiece k h := by decide +kernel

/-- Nine exact compressed wires after suppressing b,d,g. -/
def template : Subdivision Kind.K33.graph compressed where
  branch := ⟨branchFun,branch_inj⟩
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

theorem short : ∀ j, (template.wire j).length≤2 := by decide +kernel

private theorem each_piece_used : ∀ e : Piece, ∃ j : Branch, ∃ i : Fin (len j), rowPiece j i=e := by
  decide +kernel

theorem all_pieces (e : Piece) : e∈template.edges := by
  obtain ⟨j,i,hi⟩ := each_piece_used e
  exact (template.mem_edges e).mpr ⟨j,((template.wire j).mem_edges e).mpr ⟨i,hi⟩⟩

open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

structure Marking (D : Subdivision Kind.K33.graph G) where
  cut : ∀ k : Fin 4, Fin ((D.wire (host k)).length+1)
  left : ∀ k, 0 < cut k
  right : ∀ k, cut k < Fin.last (D.wire (host k)).length

namespace Marking
variable {D : Subdivision Kind.K33.graph G} (M : Marking D)

def mark (k : Fin 4) : V := (D.wire (host k)).vertex (M.cut k)
theorem mark_interior (k : Fin 4) : (D.wire (host k)).Interior (M.mark k) :=
  ⟨M.cut k,ne_of_gt (M.left k),ne_of_lt (M.right k),rfl⟩

def place : Slot → V := Sum.elim (fun i => D.branch (anchor i)) M.mark

theorem place_inj : Function.Injective M.place := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (anchor_inj (D.branch.injective h))
  · exact (D.interior_avoids_branch (host j) (anchor i)
      (Eq.mp (congrArg (fun z : V => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim
  · exact (D.interior_avoids_branch (host i) (anchor j)
      (Eq.mp (congrArg (fun z : V => (D.wire (host i)).Interior z) h) (M.mark_interior i))).elim
  · by_cases eq : i=j
    · exact congrArg Sum.inr eq
    · exact (D.internal_disjoint _ _ (fun h => eq (host_inj h)) _ (M.mark_interior i)
        (Eq.mp (congrArg (fun z : V => (D.wire (host j)).Interior z) h.symm) (M.mark_interior j))).elim

def oldVertex (_M : Marking D) (x : V) : Prop :=
  ∃ j : Branch, ∃ i : Fin ((D.wire j).length+1), (D.wire j).vertex i=x

theorem place_old (j : Slot) : M.oldVertex (M.place j) := by
  cases j with
  | inl j =>
    generalize he : anchor j = k
    cases k with
    | inl k => exact ⟨(k,0),0,(D.wire (k,0)).first.trans (congrArg D.branch he.symm)⟩
    | inr k => exact ⟨(0,k),Fin.last (D.wire (0,k)).length,(D.wire (0,k)).last.trans
        (congrArg D.branch he.symm)⟩
  | inr j => exact ⟨host j,M.cut j,rfl⟩

def initial (k : Fin 4) : G.Path (D.branch (.inl (host k).1)) (M.mark k) :=
  ((D.wire (host k)).slice 0 (M.cut k) (M.left k)).relabelEnds (D.wire (host k)).first rfl

def tail (k : Fin 4) : G.Path (M.mark k) (D.branch (.inr (host k).2)) :=
  ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).relabelEnds
    rfl (D.wire (host k)).last

theorem slices_union (k : Fin 4) :
    (M.initial k).edges ∪ (M.tail k).edges = (D.wire (host k)).edges :=
  ((D.wire (host k)).adjacent_slices_edges_union (M.left k) (M.right k)).trans
    (D.wire (host k)).full_slice_edges

theorem slices_disjoint (k : Fin 4) : Disjoint (M.initial k).edges (M.tail k).edges :=
  (D.wire (host k)).adjacent_slices_edges_disjoint (M.left k) (M.right k)

theorem initial_index (k : Fin 4) (x : V) : (M.initial k).Interior x →
    ∃ i, 0<i.val ∧ i.val<(M.cut k).val ∧ (D.wire (host k)).vertex i=x :=
  ((D.wire (host k)).slice_interior_exact (M.left k) x).mp

theorem tail_index (k : Fin 4) (x : V) : (M.tail k).Interior x →
    ∃ i, (M.cut k).val<i.val ∧ i.val<(D.wire (host k)).length ∧ (D.wire (host k)).vertex i=x :=
  ((D.wire (host k)).slice_interior_exact (M.right k) x).mp

theorem initial_int (k : Fin 4) (x : V) : (M.initial k).Interior x →
    (D.wire (host k)).Interior x := (D.wire (host k)).slice_interior (M.left k) x

theorem tail_int (k : Fin 4) (x : V) : (M.tail k).Interior x →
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

theorem slice_interiors_disjoint (k : Fin 4) (x : V) : (M.initial k).Interior x →
    ¬ (M.tail k).Interior x := by
  intro h hh
  obtain ⟨i,_,hi,he⟩ := M.initial_index k x h
  obtain ⟨j,hj,_,hf⟩ := M.tail_index k x hh
  have eq := congrArg Fin.val ((D.wire (host k)).vertex.injective (he.trans hf.symm))
  omega

def oldWire (j : Fin 10) :
    G.Path (M.place (compressed.ends (.inl j)).1) (M.place (compressed.ends (.inl j)).2) := by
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
  refine Fin.cases (D.wire (0,2)) ?_ j
  intro j
  refine Fin.cases (D.wire (1,2)) ?_ j
  exact fun j => Fin.elim0 j

theorem oldWire_low_edges (k : Fin 4) : (M.oldWire (low k)).edges=(M.initial k).edges := by
  fin_cases k <;> rfl
theorem oldWire_high_edges (k : Fin 4) : (M.oldWire (high k)).edges=(M.tail k).edges := by
  fin_cases k <;> rfl
theorem oldWire_low_int (k : Fin 4) (x : V) :
    (M.oldWire (low k)).Interior x ↔ (M.initial k).Interior x := by fin_cases k <;> rfl
theorem oldWire_high_int (k : Fin 4) (x : V) :
    (M.oldWire (high k)).Interior x ↔ (M.tail k).Interior x := by fin_cases k <;> rfl

theorem oldWire_sub (j : Fin 10) : (M.oldWire j).edges ⊆ (D.wire (oldCarrier j)).edges := by
  intro e he
  fin_cases j
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 0)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 0)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 1)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 1)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 2)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 2)) (Finset.mem_union.mpr (.inr he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 3)) (Finset.mem_union.mpr (.inl he))
  · exact Eq.mp (congrArg (fun S : Finset E => e ∈ S) (M.slices_union 3)) (Finset.mem_union.mpr (.inr he))
  all_goals exact he

theorem oldWire_int (j : Fin 10) (x : V) :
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

theorem oldWire_avoids (j : Fin 10) (k : Slot) : ¬ (M.oldWire j).Interior (M.place k) := by
  intro h
  cases k with
  | inl k => exact D.interior_avoids_branch (oldCarrier j) (anchor k) (M.oldWire_int j _ h)
  | inr k =>
    by_cases he : oldCarrier j=host k
    · rcases split_host j k he with rfl|rfl
      · exact M.slice_initial_avoids k ((M.oldWire_low_int k _).mp h)
      · exact M.slice_tail_avoids k ((M.oldWire_high_int k _).mp h)
    · exact D.internal_disjoint _ _ he _ (M.oldWire_int j _ h) (M.mark_interior k)

theorem oldWires_int_apart (j l : Fin 10) (h : j≠l) (x : V) : (M.oldWire j).Interior x →
    ¬ (M.oldWire l).Interior x := by
  intro hj hl
  by_cases eq : oldCarrier j=oldCarrier l
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := split_pair j l h eq
    · exact M.slice_interiors_disjoint k x ((M.oldWire_low_int k _).mp hj)
        ((M.oldWire_high_int k _).mp hl)
    · exact M.slice_interiors_disjoint k x ((M.oldWire_low_int k _).mp hl)
        ((M.oldWire_high_int k _).mp hj)
  · exact D.internal_disjoint _ _ eq x (M.oldWire_int j x hj) (M.oldWire_int l x hl)

theorem oldWires_edge_apart (j l : Fin 10) (h : j≠l) : Disjoint (M.oldWire j).edges (M.oldWire l).edges := by
  by_cases eq : oldCarrier j=oldCarrier l
  · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := split_pair j l h eq
    · rw [M.oldWire_low_edges,M.oldWire_high_edges]
      exact M.slices_disjoint k
    · rw [M.oldWire_low_edges,M.oldWire_high_edges]
      exact (M.slices_disjoint k).symm
  · exact (D.edge_disjoint _ _ eq).mono (M.oldWire_sub j) (M.oldWire_sub l)

theorem oldWire_support (j : Fin 10) : (M.oldWire j).edges ⊆ D.edges := by
  intro e he
  exact (D.mem_edges e).mpr ⟨oldCarrier j,M.oldWire_sub j he⟩

theorem oldWire_inside (j : Fin 10) (x : V) :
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

/-- The nonlocal witness is constructed from the supplied core and
actual exterior paths, not assumed as an auxiliary subdivision. -/
def witness : Subdivision Kind.K33.graph G :=
  (M.literalEmbedding A).composeShort template short

theorem raw_support (e : E) :
    e ∈ (M.witness A).edges ↔
      (∃ j : Fin 10, e ∈ (M.oldWire j).edges) ∨ e ∈ (A.path 0).edges ∨ e ∈ (A.path 1).edges := by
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
    · exact ⟨.inr 0,all_pieces _,hj⟩
    · exact ⟨.inr 1,all_pieces _,hj⟩

private theorem pieces_retained : ∀ j, (oldCarrier j).1 ≠ 2 := by decide +kernel
private theorem retained_cases : ∀ j : Branch, j.1 ≠ 2 →
    (∃ k, host k=j) ∨ j=(0,2) ∨ j=(1,2) := by decide +kernel

/-- All six entire old carriers, not just some subpaths, survive. -/
theorem old_footprint (e : E) :
    (∃ j : Fin 10, e ∈ (M.oldWire j).edges) ↔
      ∃ j : Branch, j.1 ≠ 2 ∧ e ∈ (D.wire j).edges := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨oldCarrier j,pieces_retained j,M.oldWire_sub j hj⟩
  · rintro ⟨j,hj,he⟩
    rcases retained_cases j hj with ⟨k,rfl⟩|rfl|rfl
    · have h := Finset.mem_union.mp (Eq.mp
        (congrArg (fun S : Finset E => e ∈ S) (M.slices_union k).symm) he)
      rcases h with h|h
      · refine ⟨low k,?_⟩
        rw [M.oldWire_low_edges]
        exact h
      · refine ⟨high k,?_⟩
        rw [M.oldWire_high_edges]
        exact h
    · exact ⟨8,he⟩
    · exact ⟨9,he⟩

theorem support_exact (e : E) :
    e ∈ (M.witness A).edges ↔
      (∃ j : Branch, j.1 ≠ 2 ∧ e ∈ (D.wire j).edges) ∨
      e ∈ (A.path 0).edges ∨ e ∈ (A.path 1).edges := by
  rw [M.raw_support A e,M.old_footprint e]

theorem exterior_exact :
    (M.witness A).edges \ D.edges = (A.path 0).edges ∪ (A.path 1).edges := by
  ext e
  rw [Finset.mem_sdiff, Finset.mem_union,M.raw_support A e]
  constructor
  · rintro ⟨⟨j,hj⟩|h,hno⟩
    · exact (hno (M.oldWire_support j hj)).elim
    · exact h
  · intro h
    refine ⟨Or.inr h,?_⟩
    rcases h with hp|hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 0) he hp
    · exact fun he => Finset.disjoint_left.mp (A.outsideEdges 1) he hp

/-- Branch classes after suppression are exactly {a,q,s} and {c,p,r}. -/
def newBranch : Node ↪ V := ⟨fun x => M.place (branchFun x),M.place_inj.comp branch_inj⟩

theorem branch_exact : (M.witness A).branch = M.newBranch := rfl

/-- Opposite-carrier rectangle case, with literal physical paths P,Q.
The output is a genuine subdivision on the original graph and its
entire old as well as exterior edge footprints are specified. -/
theorem crossed_rectangle
    (P : G.Path (M.mark 0) (M.mark 1)) (Q : G.Path (M.mark 2) (M.mark 3))
    (pOld : ∀ x, P.Interior x → ¬ M.oldVertex x)
    (qOld : ∀ x, Q.Interior x → ¬ M.oldVertex x)
    (pEdge : Disjoint D.edges P.edges) (qEdge : Disjoint D.edges Q.edges)
    (ptq : ∀ x, P.Interior x → ¬ Q.Interior x) (peqe : Disjoint P.edges Q.edges) :
    ∃ B : Subdivision Kind.K33.graph G,
      B.branch = M.newBranch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges ∧
      ∀ e : E, e ∈ B.edges ↔
        (∃ j : Branch, j.1 ≠ 2 ∧ e ∈ (D.wire j).edges) ∨ e ∈ P.edges ∨ e ∈ Q.edges := by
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
  exact ⟨M.witness Y,M.branch_exact Y,M.exterior_exact Y,M.support_exact Y⟩

end Marking

#print axioms template
#print axioms short
#print axioms all_pieces
#print axioms Marking.place_inj
#print axioms Marking.slices_disjoint
#print axioms Marking.slices_union
#print axioms Marking.oldWires_int_apart
#print axioms Marking.oldWires_edge_apart
#print axioms Marking.literalEmbedding
#print axioms Marking.old_footprint
#print axioms Marking.exterior_exact
#print axioms Marking.branch_exact
#print axioms Marking.crossed_rectangle

end
end Kuratowski.K33CrossedRectangle
