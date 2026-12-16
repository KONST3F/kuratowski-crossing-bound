import Kuratowski.K33CommonCarrierSupport
import PathSlices

/-! K₅ two-head obstruction, with actual edge labels.
The marked paths are p∈ab → c and q∈ac → b. Each ordinary
nonlocal single insertion would erase the other path's carrier.
Rather than use either H witness, exchange the two retained
prefixes: a--q--b and a--p--c. The other eight old branches stay. -/
namespace Kuratowski.K5CrossedHeads

abbrev Node := Fin 5
abbrev Branch := {e : Fin 5 × Fin 5 // e.1 < e.2}
abbrev Slot := Node ⊕ Fin 2
abbrev Piece := Branch ⊕ Fin 2
abbrev OldCore {V E : Type*} (G : Graph V E) := Subdivision Kind.K5.graph G

def ab : Branch := ⟨(0,1),by decide⟩
def ac : Branch := ⟨(0,2),by decide⟩
def host (k : Fin 2) : Branch := if k=0 then ab else ac

private theorem host_inj : Function.Injective host := by
  change ∀ x y, host x=host y → x=y
  decide +kernel

private theorem host_cases : ∀ k : Fin 2, k=0 ∨ k=1 := by decide +kernel

def oldEnds (j : Branch) : Slot × Slot :=
  (.inl j.val.1,if j=ab then .inr 0 else if j=ac then .inr 1 else .inl j.val.2)

def compressed : Graph Slot Piece :=
  ⟨Sum.elim oldEnds (fun k => (.inr k,.inl (if k=0 then 2 else 1)))⟩

def row (j : Branch) : List Slot :=
  if j=ab then [.inl 0,.inr 1,.inl 1]
  else if j=ac then [.inl 0,.inr 0,.inl 2]
  else [.inl j.val.1,.inl j.val.2]

def rowPieces (j : Branch) : List Piece :=
  if j=ab then [.inl ac,.inr 1]
  else if j=ac then [.inl ab,.inr 0]
  else [.inl j]

def len (j : Branch) : Nat := (rowPieces j).length
def vertexAt (j : Branch) (i : Fin (len j+1)) : Slot := (row j).getD i.val (.inl 0)
def pieceAt (j : Branch) (i : Fin (len j)) : Piece := (rowPieces j).getD i.val (.inr 0)
def branchEmbedding : Node ↪ Slot := ⟨Sum.inl,Sum.inl_injective⟩

private theorem len_pos : ∀ j, 0<len j := by decide +kernel
private theorem vertex_inj : ∀ j, Function.Injective (vertexAt j) := by
  change ∀ j a b, vertexAt j a=vertexAt j b → a=b
  decide +kernel
private theorem piece_inj : ∀ j, Function.Injective (pieceAt j) := by
  change ∀ j a b, pieceAt j a=pieceAt j b → a=b
  decide +kernel

private theorem first_row : ∀ j, vertexAt j 0=branchEmbedding j.val.1 := by decide +kernel
private theorem last_row : ∀ j, vertexAt j (Fin.last (len j))=branchEmbedding j.val.2 := by decide +kernel
private theorem adjacent_row : ∀ j i,
    compressed.ends (pieceAt j i)=(vertexAt j i.castSucc,vertexAt j i.succ) := by decide +kernel

private theorem avoids : ∀ j b i, i≠0 → i≠Fin.last (len j) →
    vertexAt j i≠branchEmbedding b := by decide +kernel
private theorem inner_apart : ∀ j k : Branch, j≠k → ∀ i h,
    i≠0 → i≠Fin.last (len j) → h≠0 → h≠Fin.last (len k) →
    vertexAt j i≠vertexAt k h := by decide +kernel
private theorem piece_apart : ∀ j k : Branch, j≠k →
    ∀ i h, pieceAt j i≠pieceAt k h := by decide +kernel

def compressedWire (j : Branch) :
    compressed.Path (branchEmbedding j.val.1) (branchEmbedding j.val.2) where
  length := len j
  positive := len_pos j
  vertex := ⟨vertexAt j,vertex_inj j⟩
  edge := ⟨pieceAt j,piece_inj j⟩
  first := first_row j
  last := last_row j
  adjacent := fun i => .inl (adjacent_row j i)

/-- The finite exceptional case is checked in Lean's kernel: every
old piece and each of the two literal exterior slots is used. -/
def template : Subdivision Kind.K5.graph compressed where
  branch := branchEmbedding
  wire := compressedWire
  interior_avoids_branch := by
    rintro j b ⟨i,hi,hL,he⟩
    exact avoids j b i hi hL he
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

private theorem eventual_use : ∀ e : Piece, ∃ j : Branch, ∃ i : Fin (len j), pieceAt j i=e := by
  decide +kernel

theorem all_pieces (e : Piece) : e∈template.edges := by
  obtain ⟨j,i,hi⟩ := eventual_use e
  exact (template.mem_edges e).mpr ⟨j,((template.wire j).mem_edges e).mpr ⟨i,hi⟩⟩

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
variable {V₀ : Type u} {F₀ : Type v} {G : Graph V₀ F₀}
open TwoPartWitness (OldVertex)
open K33CommonCarrierSupport (Thread Ticket)

structure Marking (D : OldCore G) where
  cut : ∀ k : Fin 2, Fin ((D.wire (host k)).length+1)
  left : ∀ k, 0 < cut k
  right : ∀ k, cut k < Fin.last (D.wire (host k)).length

namespace Marking
variable {D : OldCore G} (M : Marking D)

def mark (k : Fin 2) : V₀ := (D.wire (host k)).vertex (M.cut k)
theorem mark_interior (k : Fin 2) : (D.wire (host k)).Interior (M.mark k) :=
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

def prefixPiece (k : Fin 2) : G.Path (D.branch (host k).val.1) (M.mark k) :=
  ((D.wire (host k)).slice 0 (M.cut k) (M.left k)).relabelEnds (D.wire (host k)).first rfl

def tailPiece (k : Fin 2) : G.Path (M.mark k) (D.branch (host k).val.2) :=
  ((D.wire (host k)).slice (M.cut k) (Fin.last (D.wire (host k)).length) (M.right k)).relabelEnds
    rfl (D.wire (host k)).last

theorem prefix_split (k : Fin 2) :
    (M.prefixPiece k).edges = (D.wire (host k)).edges\(M.tailPiece k).edges := by
  let W := D.wire (host k)
  have he : (M.prefixPiece k).edges∪(M.tailPiece k).edges=W.edges :=
    (W.adjacent_slices_edges_union (M.left k) (M.right k)).trans W.full_slice_edges
  have hd : Disjoint (M.prefixPiece k).edges (M.tailPiece k).edges :=
    W.adjacent_slices_edges_disjoint (M.left k) (M.right k)
  ext e
  rw [Finset.mem_sdiff,←he,Finset.mem_union]
  exact ⟨fun h => ⟨.inl h,fun hh => Finset.disjoint_left.mp hd h hh⟩,
    fun ⟨h,hh⟩ => h.resolve_right hh⟩

theorem tail_sub (k : Fin 2) : (M.tailPiece k).edges⊆(D.wire (host k)).edges :=
  TwoPartWitness.slice_edges_sub _ (M.right k)

theorem prefix_int (k : Fin 2) (x : V₀) :
    (M.prefixPiece k).Interior x → (D.wire (host k)).Interior x :=
  (D.wire (host k)).slice_interior (M.left k) x

theorem prefix_avoids_mark (k : Fin 2) : ¬ (M.prefixPiece k).Interior (M.mark k) := by
  intro h
  obtain ⟨i,_,hi,he⟩ := ((D.wire (host k)).slice_interior_exact (M.left k) _).mp h
  have eq := congrArg Fin.val ((D.wire (host k)).vertex.injective he)
  omega

def oldWire (j : Branch) :
    G.Path (M.place (compressed.ends (.inl j)).1) (M.place (compressed.ends (.inl j)).2) := by
  by_cases ha : j=ab
  · subst j; exact M.prefixPiece 0
  by_cases hc : j=ac
  · subst j; exact M.prefixPiece 1
  exact (D.wire j).relabelEnds rfl (by simp [compressed,oldEnds,place,ha,hc]; rfl)

theorem oldWire_ab : M.oldWire ab=M.prefixPiece 0 := by simp [oldWire]
theorem oldWire_ac : M.oldWire ac=M.prefixPiece 1 := by
  simp [oldWire,show ac≠ab by decide +kernel]

theorem oldWire_other_edges {j : Branch} (ha : j≠ab) (hc : j≠ac) :
    (M.oldWire j).edges=(D.wire j).edges := by simp [oldWire,ha,hc]

theorem oldWire_other_int {j : Branch} (ha : j≠ab) (hc : j≠ac) (x : V₀) :
    (M.oldWire j).Interior x ↔ (D.wire j).Interior x := by simp [oldWire,ha,hc]

theorem oldWire_sub (j : Branch) : (M.oldWire j).edges⊆(D.wire j).edges := by
  by_cases ha : j=ab
  · subst j; rw [M.oldWire_ab,M.prefix_split 0]; exact Finset.sdiff_subset
  by_cases hc : j=ac
  · subst j; rw [M.oldWire_ac,M.prefix_split 1]; exact Finset.sdiff_subset
  rw [M.oldWire_other_edges ha hc]

theorem oldWire_int (j : Branch) (x : V₀) :
    (M.oldWire j).Interior x → (D.wire j).Interior x := by
  by_cases ha : j=ab
  · subst j; rw [M.oldWire_ab]; exact M.prefix_int 0 x
  by_cases hc : j=ac
  · subst j; rw [M.oldWire_ac]; exact M.prefix_int 1 x
  exact (M.oldWire_other_int ha hc x).mp

theorem oldWire_avoids (j : Branch) (k : Slot) : ¬ (M.oldWire j).Interior (M.place k) := by
  intro h
  cases k with
  | inl k => exact D.interior_avoids_branch j k (M.oldWire_int j _ h)
  | inr k =>
    by_cases he : j=host k
    · subst j
      rcases host_cases k with rfl|rfl
      · exact M.prefix_avoids_mark 0 (M.oldWire_ab ▸ h)
      · exact M.prefix_avoids_mark 1 (M.oldWire_ac ▸ h)
    · exact D.internal_disjoint _ _ he _ (M.oldWire_int j _ h) (M.mark_interior k)

theorem oldWire_support (j : Branch) : (M.oldWire j).edges⊆D.edges :=
  fun e h => (D.mem_edges e).mpr ⟨j,M.oldWire_sub j h⟩

theorem oldWire_inside (j : Branch) (x : V₀) :
    (M.oldWire j).Interior x → OldVertex D x := by
  intro h
  obtain ⟨i,_,_,hi⟩ := M.oldWire_int j x h
  exact ⟨j,i,hi⟩


theorem oldWire_avoids_tail (j : Branch) (k : Fin 2) :
    Disjoint (M.oldWire j).edges (M.tailPiece k).edges := by
  by_cases h : j=host k
  · subst j
    rcases host_cases k with rfl|rfl
    · change Disjoint (M.oldWire ab).edges (M.tailPiece 0).edges
      rw [M.oldWire_ab,M.prefix_split 0]
      exact Finset.disjoint_left.mpr (fun _ he hf => (Finset.mem_sdiff.mp he).2 hf)
    · change Disjoint (M.oldWire ac).edges (M.tailPiece 1).edges
      rw [M.oldWire_ac,M.prefix_split 1]
      exact Finset.disjoint_left.mpr (fun _ he hf => (Finset.mem_sdiff.mp he).2 hf)
  · exact (D.edge_disjoint _ _ h).mono (M.oldWire_sub j) (M.tail_sub k)

theorem old_footprint (e : F₀) :
    (∃ j : Branch, e∈(M.oldWire j).edges) ↔
      e∈D.edges\((M.tailPiece 0).edges∪(M.tailPiece 1).edges) := by
  rw [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨M.oldWire_support j hj,fun h => h.elim
      (Finset.disjoint_left.mp (M.oldWire_avoids_tail j 0) hj)
      (Finset.disjoint_left.mp (M.oldWire_avoids_tail j 1) hj)⟩
  · rintro ⟨he,hno⟩
    obtain ⟨j,hj⟩ := (D.mem_edges e).mp he
    refine ⟨j,?_⟩
    by_cases ha : j=ab
    · subst j
      rw [M.oldWire_ab,M.prefix_split 0]
      exact Finset.mem_sdiff.mpr ⟨hj,fun h => hno (.inl h)⟩
    by_cases hc : j=ac
    · subst j
      rw [M.oldWire_ac,M.prefix_split 1]
      exact Finset.mem_sdiff.mpr ⟨hj,fun h => hno (.inr h)⟩
    rw [M.oldWire_other_edges ha hc]
    exact hj

structure Outside where
  path : ∀ i : Fin 2,
    G.Path (M.place (compressed.ends (.inr i)).1) (M.place (compressed.ends (.inr i)).2)
  outside : ∀ i x, (path i).Interior x → ¬ OldVertex D x
  freshEdges : ∀ i, Disjoint D.edges (path i).edges
  separate : ∀ i j, i≠j → ∀ x, (path i).Interior x → ¬ (path j).Interior x
  separateEdges : ∀ i j, i≠j → Disjoint (path i).edges (path j).edges

variable (A : M.Outside)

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
    · exact D.internal_disjoint j k (fun h => hjk (congrArg Sum.inl h)) x
        (M.oldWire_int j x hJ) (M.oldWire_int k x hK)
    · exact A.outside k x hK (M.oldWire_inside j x hJ)
    · exact A.outside j x hJ (M.oldWire_inside k x hK)
    · exact A.separate j k (fun h => hjk (congrArg Sum.inr h)) x hJ hK
  edge_disjoint := by
    intro j k hjk
    rcases j with j|j <;> rcases k with k|k
    · exact (D.edge_disjoint j k (fun h => hjk (congrArg Sum.inl h))).mono
        (M.oldWire_sub j) (M.oldWire_sub k)
    · exact (A.freshEdges k).mono (M.oldWire_support j) (fun _ h => h)
    · exact (A.freshEdges j).symm.mono (fun _ h => h) (M.oldWire_support k)
    · exact A.separateEdges j k (fun h => hjk (congrArg Sum.inr h))

def witness : OldCore G := (M.literalEmbedding A).composeShort template short

theorem raw_support (e : F₀) :
    e∈(M.witness A).edges ↔
      (∃ j : Branch, e∈(M.oldWire j).edges) ∨ e∈(A.path 0).edges ∨ e∈(A.path 1).edges := by
  change e∈((M.literalEmbedding A).composeShort template short).edges ↔ _
  rw [Subdivision.composeShort_edge_exact]
  constructor
  · rintro ⟨j,_,hj⟩
    cases j with
    | inl j => exact .inl ⟨j,hj⟩
    | inr j =>
      rcases host_cases j with rfl|rfl
      · exact .inr (.inl hj)
      · exact .inr (.inr hj)
  · rintro (⟨j,hj⟩|hj|hj)
    · exact ⟨.inl j,all_pieces _,hj⟩
    · exact ⟨.inr 0,all_pieces _,hj⟩
    · exact ⟨.inr 1,all_pieces _,hj⟩

theorem footprint_exact :
    (M.witness A).edges=
      (D.edges\((M.tailPiece 0).edges∪(M.tailPiece 1).edges))∪((A.path 0).edges∪(A.path 1).edges) := by
  ext e
  rw [Finset.mem_union,Finset.mem_union,M.raw_support A e,M.old_footprint e]

theorem exterior_exact :
    (M.witness A).edges\D.edges=(A.path 0).edges∪(A.path 1).edges := by
  ext e
  rw [Finset.mem_sdiff,Finset.mem_union,M.raw_support A e]
  constructor
  · rintro ⟨⟨j,hj⟩|h,hno⟩
    · exact (hno (M.oldWire_support j hj)).elim
    · exact h
  · intro h
    refine ⟨.inr h,?_⟩
    rcases h with hp|hq
    · exact fun he => Finset.disjoint_left.mp (A.freshEdges 0) he hp
    · exact fun he => Finset.disjoint_left.mp (A.freshEdges 1) he hq

theorem branch_exact : (M.witness A).branch=D.branch := rfl

/-- The mutually discarded H/H case. The result remains a K₅
subdivision, using exactly the supplied two exterior threads.
Their literal charged legs are deterministically decoded by the
two disjoint part IDs in the standard Ticket contract. -/
theorem crossed_heads
    (P : Thread G (M.mark 0) (D.branch (2 : Fin 5))) (Q : Thread G (M.mark 1) (D.branch (1 : Fin 5)))
    (partP partQ : Finset F₀)
    (apart : Disjoint partP partQ) (pSide : P.path.edges⊆partP) (qSide : Q.path.edges⊆partQ)
    (pOld : Disjoint D.edges P.path.edges) (qOld : Disjoint D.edges Q.path.edges)
    (pOutside : ∀ x, P.path.Interior x → ¬ OldVertex D x)
    (qOutside : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (pqI : ∀ x, P.path.Interior x → ¬ Q.path.Interior x) :
    ∃ B : OldCore G, Ticket D B P Q partP partQ ∧
      B.edges=(D.edges\((M.tailPiece 0).edges∪(M.tailPiece 1).edges))∪(P.path.edges∪Q.path.edges) := by
  let X (k : Fin 2) : G.Path (M.place (compressed.ends (.inr k)).1)
      (M.place (compressed.ends (.inr k)).2) := by
    refine Fin.cases P.path ?_ k
    intro k
    refine Fin.cases Q.path ?_ k
    exact fun k => Fin.elim0 k
  let A : M.Outside :=
    { path := X
      outside := by
        intro k
        rcases host_cases k with rfl|rfl
        · exact pOutside
        · exact qOutside
      freshEdges := by
        intro k
        rcases host_cases k with rfl|rfl
        · exact pOld
        · exact qOld
      separate := by
        intro k j ne x
        rcases host_cases k with rfl|rfl <;> rcases host_cases j with rfl|rfl
        · exact (ne rfl).elim
        · exact pqI x
        · exact fun hq hp => pqI x hp hq
        · exact (ne rfl).elim
      separateEdges := by
        intro k j ne
        rcases host_cases k with rfl|rfl <;> rcases host_cases j with rfl|rfl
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
  refine ⟨B,⟨M.branch_exact A,he,hp,hq,?_,?_,?_⟩,M.footprint_exact A⟩
  · exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => P.charged∈S) he.symm)
      (Finset.mem_union.mpr (.inl P.has_charged)))).1
  · exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => Q.charged∈S) he.symm)
      (Finset.mem_union.mpr (.inr Q.has_charged)))).1
  · intro h
    exact Finset.disjoint_left.mp apart (pSide P.has_charged)
      (Eq.mp (congrArg (fun e : F₀ => e∈partQ) h.symm) (qSide Q.has_charged))

end Marking

#print axioms template
#print axioms all_pieces
#print axioms Marking.place_inj
#print axioms Marking.literalEmbedding
#print axioms Marking.old_footprint
#print axioms Marking.footprint_exact
#print axioms Marking.exterior_exact
#print axioms Marking.crossed_heads

end
end Kuratowski.K5CrossedHeads
