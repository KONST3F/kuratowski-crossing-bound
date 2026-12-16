import Kuratowski.K33CrossedNodeWitness
import Kuratowski.TwoPartWitness

/-! A same-column nonlocal obstruction with just one node endpoint.
Let p∈cb and y∈ab. The external P runs from a to p, and Q
runs from y to z on cb, in the order c,z,p,b. After deleting old
intervals ay and zp, the new ab follows P,pb and the new cb
follows cz,Q reversed,yb. All other old branches remain. -/
namespace Kuratowski.K33OneNodeResidual

open K33CrossedNodeWitness
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

structure Data {D : Subdivision Kind.K33.graph G} (M : Marking D) where
  z : Fin ((D.wire (host 0)).length+1)
  zPositive : 0 < z
  zBefore : z < M.cut 0
  P : G.Path (D.branch (.inl 0)) (M.mark 0)
  Q : G.Path (M.mark 1) ((D.wire (host 0)).vertex z)
  pOld : ∀ x, P.Interior x → ¬ M.oldVertex x
  qOld : ∀ x, Q.Interior x → ¬ M.oldVertex x
  pEdge : Disjoint D.edges P.edges
  qEdge : Disjoint D.edges Q.edges
  pQInterior : ∀ x, P.Interior x → ¬ Q.Interior x
  pQEdges : Disjoint P.edges Q.edges

namespace Data
variable {D : Subdivision Kind.K33.graph G} {M : Marking D} (A : Data M)

def zVertex : V := (D.wire (host 0)).vertex A.z

def headSegment : G.Path (D.branch (.inl 1)) A.zVertex :=
  ((D.wire (host 0)).slice 0 A.z A.zPositive).relabelEnds (D.wire (host 0)).first rfl

theorem head_edges (e : E) : e∈A.headSegment.edges ↔
    ∃ i : Fin (D.wire (host 0)).length, i.val<A.z.val ∧ (D.wire (host 0)).edge i=e := by
  refine ((D.wire (host 0)).mem_slice_edges A.zPositive e).trans ?_
  simp only [Fin.val_zero,Nat.zero_le,true_and]

theorem head_edges_core : A.headSegment.edges ⊆ D.edges := by
  intro e he
  obtain ⟨i,_,hi⟩ := (A.head_edges e).mp he
  exact (D.mem_edges e).mpr ⟨host 0,((D.wire (host 0)).mem_edges e).mpr ⟨i,hi⟩⟩

theorem head_interior (x : V) :
    A.headSegment.Interior x → (D.wire (host 0)).Interior x :=
  (D.wire (host 0)).slice_interior A.zPositive x

/-- The extra interior from concatenation consists only of
the positive prefix coordinates no later than z. -/
def PrefixTouch (x : V) : Prop :=
  ∃ i : Fin ((D.wire (host 0)).length+1),
    0<i.val ∧ i.val≤A.z.val ∧ (D.wire (host 0)).vertex i=x

theorem touch_is_old (x : V) (h : A.PrefixTouch x) : (D.wire (host 0)).Interior x := by
  obtain ⟨i,hi,hz,he⟩ := h
  have hzlt : A.z.val < (M.cut 0).val := A.zBefore
  have hp : (M.cut 0).val < (D.wire (host 0)).length := M.right 0
  refine ⟨i,fun h => ?_,fun h => ?_,he⟩
  · have eq : i.val=0 := congrArg Fin.val h
    omega
  · have eq : i.val=(D.wire (host 0)).length := congrArg Fin.val h
    omega

theorem touch_of_head (x : V) (h : A.headSegment.Interior x) : A.PrefixTouch x := by
  obtain ⟨i,hi,hz,he⟩ := ((D.wire (host 0)).slice_interior_exact A.zPositive x).mp h
  exact ⟨i,hi,hz.le,he⟩

theorem z_touches : A.PrefixTouch A.zVertex :=
  ⟨A.z,A.zPositive,le_rfl,rfl⟩

theorem touch_avoids_slot (k : Slot) : ¬ A.PrefixTouch (M.place k) := by
  intro h
  cases k with
  | inl k => exact D.interior_avoids_branch (host 0) k (A.touch_is_old _ h)
  | inr k =>
    fin_cases k
    · obtain ⟨i,_,hz,he⟩ := h
      have hi := congrArg Fin.val ((D.wire (host 0)).vertex.injective he)
      change i.val = (M.cut 0).val at hi
      have hh : A.z.val < (M.cut 0).val := A.zBefore
      omega
    · exact D.internal_disjoint (host 0) (host 1) (fun h => by
        have h' := congrArg (fun i : Fin 2 => i.val) (host_injective h)
        change 0=1 at h'
        omega) _
        (A.touch_is_old _ h) (M.mark_interior 1)

theorem touch_avoids_oldWire (j : Fin 9) (x : V) (h : A.PrefixTouch x) :
    ¬ (M.oldWire j).Interior x := by
  intro hh
  by_cases eq : oldCarrier j=host 0
  · have hj : j=0 := oldCarrier_injective eq
    subst j
    obtain ⟨i,_,hi,he⟩ := h
    have hh' : ((D.wire (host 0)).slice (M.cut 0) (Fin.last (D.wire (host 0)).length)
        (M.right 0)).Interior x := hh
    obtain ⟨l,hl,_,he'⟩ := ((D.wire (host 0)).slice_interior_exact (M.right 0) x).mp hh'
    have hidx := congrArg Fin.val ((D.wire (host 0)).vertex.injective (he.trans he'.symm))
    have hz : A.z.val < (M.cut 0).val := A.zBefore
    omega
  · exact D.internal_disjoint (oldCarrier j) (host 0) eq x (M.oldWire_int j x hh)
      (A.touch_is_old x h)

theorem head_avoids_oldWire_edges (j : Fin 9) : Disjoint A.headSegment.edges (M.oldWire j).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,hu⟩ := (A.head_edges e).mp he
  by_cases eq : oldCarrier j=host 0
  · have hJ : j=0 := oldCarrier_injective eq
    subst j
    have he' : e∈((D.wire (host 0)).slice (M.cut 0)
      (Fin.last (D.wire (host 0)).length) (M.right 0)).edges := hf
    obtain ⟨l,hl,_,hv⟩ := ((D.wire (host 0)).mem_slice_edges (M.right 0) e).mp he'
    have hij := congrArg Fin.val ((D.wire (host 0)).edge.injective (hu.trans hv.symm))
    have hz : A.z.val < (M.cut 0).val := A.zBefore
    omega
  · exact Finset.disjoint_left.mp (D.edge_disjoint (oldCarrier j) (host 0) eq)
      (M.oldWire_sub j hf) (((D.wire (host 0)).mem_edges e).mpr ⟨i,hu⟩)

theorem head_only_join : A.headSegment.OnlyJoin A.Q.reverse := by
  refine TwoPartWitness.onlyJoin_of_separate A.headSegment A.Q.reverse ?_ ?_ ?_ ?_
  · intro h
    exact D.interior_avoids_branch (host 1) (.inl 1)
      (Eq.mp (congrArg (fun x : V => (D.wire (host 1)).Interior x) h.symm) (M.mark_interior 1))
  · intro h
    exact A.touch_avoids_slot (.inr 1) (A.touch_of_head _ h)
  · intro h
    exact A.qOld _ ((A.Q.reverse_interior _).mp h) (M.place_old (.inl (.inl 1)))
  · intro x h hq
    have hbase := A.head_interior x h
    obtain ⟨i,_,_,he⟩ := hbase
    exact A.qOld x ((A.Q.reverse_interior _).mp hq) ⟨host 0,i,he⟩

theorem head_quiet : Disjoint A.headSegment.edges A.Q.reverse.edges := by
  rw [A.Q.reverse_edges]
  exact A.qEdge.mono A.head_edges_core (fun _ h => h)

def extendQ : G.Path (D.branch (.inl 1)) (M.mark 1) :=
  A.headSegment.appendDisjoint A.Q.reverse A.head_only_join A.head_quiet

theorem extendQ_edges : A.extendQ.edges=A.headSegment.edges∪A.Q.edges := by
  exact (A.headSegment.appendDisjoint_edges A.Q.reverse A.head_only_join A.head_quiet).trans
    (congrArg (fun S : Finset E => A.headSegment.edges ∪ S) A.Q.reverse_edges)

theorem extendQ_interior (x : V) :
    A.extendQ.Interior x → A.PrefixTouch x ∨ A.Q.Interior x := by
  intro h
  rcases (A.headSegment.appendDisjoint_interior A.Q.reverse A.head_only_join A.head_quiet x).mp h with h|h|h
  · exact .inl (A.touch_of_head x h)
  · exact .inl (Eq.mp (congrArg A.PrefixTouch h.symm) A.z_touches)
  · exact .inr ((A.Q.reverse_interior _).mp h)

theorem extendQ_avoids_slot (j : Slot) : ¬ A.extendQ.Interior (M.place j) := by
  intro h
  rcases A.extendQ_interior _ h with hi|hi
  · exact A.touch_avoids_slot j hi
  · exact A.qOld _ hi (M.place_old j)

theorem extendQ_old_interior_apart (j : Fin 9) (x : V)
    (h : A.extendQ.Interior x) : ¬ (M.oldWire j).Interior x := by
  intro hj
  rcases A.extendQ_interior _ h with hi|hi
  · exact A.touch_avoids_oldWire j x hi hj
  · exact A.qOld x hi (M.oldWire_inside j x hj)

theorem extendQ_old_edges_apart (j : Fin 9) : Disjoint A.extendQ.edges (M.oldWire j).edges := by
  rw [A.extendQ_edges]
  apply Finset.disjoint_left.mpr
  intro e he hf
  rcases Finset.mem_union.mp he with h|h
  · exact Finset.disjoint_left.mp (A.head_avoids_oldWire_edges j) h hf
  · exact Finset.disjoint_left.mp A.qEdge (M.oldWire_support j hf) h

theorem extended_apart_P (x : V) (hp : A.P.Interior x) : ¬ A.extendQ.Interior x := by
  intro h
  rcases A.extendQ_interior x h with hi|hi
  · obtain ⟨i,_,_,he⟩ := A.touch_is_old x hi
    exact A.pOld x hp ⟨host 0,i,he⟩
  · exact A.pQInterior _ hp hi

theorem extended_edges_apart_P : Disjoint A.P.edges A.extendQ.edges := by
  rw [A.extendQ_edges]
  apply Finset.disjoint_left.mpr
  intro e he hr
  rcases Finset.mem_union.mp hr with h|h
  · exact Finset.disjoint_left.mp A.pEdge (A.head_edges_core h) he
  · exact Finset.disjoint_left.mp A.pQEdges he h

def specialPiece (j : Fin 2) :
    G.Path (M.place (compressed.ends (.inr j)).1) (M.place (compressed.ends (.inr j)).2) := by
  refine Fin.cases A.P ?_ j
  intro j
  refine Fin.cases A.extendQ ?_ j
  exact fun j => Fin.elim0 j

def literalPiece (j : Piece) :
    G.Path (M.place (compressed.ends j).1) (M.place (compressed.ends j).2) := by
  cases j with
  | inl j => exact M.oldWire j
  | inr j => exact A.specialPiece j

/-- Reuses the checked nine-row compressed table: the second special piece
is the actual old prefix concatenated with Q, not a purported exterior arc. -/
def literalEmbedding : Subdivision compressed G where
  branch := ⟨M.place,M.place_inj⟩
  wire := A.literalPiece
  interior_avoids_branch := by
    intro j k h
    cases j with
    | inl j => exact M.oldWire_avoids j k h
    | inr j =>
      fin_cases j
      · exact A.pOld _ h (M.place_old k)
      · exact A.extendQ_avoids_slot k h
  internal_disjoint := by
    intro j k hjk x hJ hK
    rcases j with j|j <;> rcases k with k|k
    · exact D.internal_disjoint _ _ (fun h => hjk (congrArg Sum.inl (oldCarrier_injective h))) x
        (M.oldWire_int j x hJ) (M.oldWire_int k x hK)
    · fin_cases k
      · exact A.pOld _ hK (M.oldWire_inside j _ hJ)
      · exact A.extendQ_old_interior_apart j x hK hJ
    · fin_cases j
      · exact A.pOld _ hJ (M.oldWire_inside k _ hK)
      · exact A.extendQ_old_interior_apart k x hJ hK
    · fin_cases j <;> fin_cases k
      · exact hjk rfl
      · exact A.extended_apart_P x hJ hK
      · exact A.extended_apart_P x hK hJ
      · exact hjk rfl
  edge_disjoint := by
    intro j k hjk
    rcases j with j|j <;> rcases k with k|k
    · exact (D.edge_disjoint _ _ (fun h => hjk (congrArg Sum.inl (oldCarrier_injective h)))).mono
        (M.oldWire_sub j) (M.oldWire_sub k)
    · fin_cases k
      · exact A.pEdge.mono (M.oldWire_support j) (fun _ h => h)
      · exact (A.extendQ_old_edges_apart j).symm
    · fin_cases j
      · exact A.pEdge.symm.mono (fun _ h => h) (M.oldWire_support k)
      · exact A.extendQ_old_edges_apart k
    · fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact A.extended_edges_apart_P
      · exact A.extended_edges_apart_P.symm
      · exact (hjk rfl).elim

def witness : Subdivision Kind.K33.graph G := A.literalEmbedding.composeShort template short

theorem branch_exact : A.witness.branch=D.branch := rfl

theorem raw_support (e : E) :
    e ∈ A.witness.edges ↔
      (∃ j : Fin 9, e∈(M.oldWire j).edges) ∨ e∈A.P.edges ∨ e∈A.extendQ.edges := by
  change e ∈ (A.literalEmbedding.composeShort template short).edges ↔ _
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

def removedInterval := (D.wire (host 0)).slice A.z (M.cut 0) A.zBefore

theorem deleted_split : (M.initial 0).edges=A.headSegment.edges∪A.removedInterval.edges :=
  ((D.wire (host 0)).adjacent_slices_edges_union A.zPositive A.zBefore).symm

theorem head_avoids_removed : Disjoint A.headSegment.edges A.removedInterval.edges :=
  (D.wire (host 0)).adjacent_slices_edges_disjoint A.zPositive A.zBefore

theorem head_avoids_other_prefix : Disjoint A.headSegment.edges (M.initial 1).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,hi⟩ := (A.head_edges e).mp he
  have hn : host 0 ≠ host 1 := fun h => by
    have h' := congrArg (fun i : Fin 2 => i.val) (host_injective h)
    change 0=1 at h'
    omega
  exact Finset.disjoint_left.mp (D.edge_disjoint (host 0) (host 1) hn)
    (((D.wire (host 0)).mem_edges e).mpr ⟨i,hi⟩) (M.prefix_sub 1 hf)

/-- Old support loses precisely ay and zp, including intermediate old
labels; the only additional support is the union of the two supplied paths. -/
theorem footprint_exact :
    A.witness.edges =
      ((D.edges \ (M.initial 1).edges) \ A.removedInterval.edges) ∪ (A.P.edges ∪ A.Q.edges) := by
  ext e
  rw [A.raw_support e,M.old_footprint e,A.deleted_split,A.extendQ_edges]
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro (⟨hd,hno⟩|hp|hc|hq)
    · exact .inl ⟨⟨hd,fun h => hno (.inr h)⟩,fun h => hno (.inl (.inr h))⟩
    · exact .inr (.inl hp)
    · exact .inl ⟨⟨A.head_edges_core hc,Finset.disjoint_left.mp A.head_avoids_other_prefix hc⟩,
        Finset.disjoint_left.mp A.head_avoids_removed hc⟩
    · exact .inr (.inr hq)
  · rintro (⟨⟨hd,hy⟩,hs⟩|hp|hq)
    · by_cases hc : e∈A.headSegment.edges
      · exact .inr (.inr (.inl hc))
      · exact .inl ⟨hd,fun h => h.elim (fun h => h.elim hc hs) hy⟩
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr hq))

theorem exterior_exact : A.witness.edges \ D.edges = A.P.edges ∪ A.Q.edges := by
  ext e
  rw [A.footprint_exact]
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨⟨⟨hd,_⟩,_⟩|h,hno⟩
    · exact (hno hd).elim
    · exact h
  · intro h
    refine ⟨.inr h,?_⟩
    rcases h with hp|hq
    · exact fun he => Finset.disjoint_left.mp A.pEdge he hp
    · exact fun he => Finset.disjoint_left.mp A.qEdge he hq

theorem residual_one_node :
    ∃ B : Subdivision Kind.K33.graph G,
      B.branch=D.branch ∧ B.edges \ D.edges=A.P.edges∪A.Q.edges ∧
      B.edges=((D.edges \ (M.initial 1).edges) \ A.removedInterval.edges) ∪ (A.P.edges ∪ A.Q.edges) :=
  ⟨A.witness,A.branch_exact,A.exterior_exact,A.footprint_exact⟩

end Data

#print axioms Data.head_only_join
#print axioms Data.touch_avoids_oldWire
#print axioms Data.extendQ
#print axioms Data.literalEmbedding
#print axioms Data.footprint_exact
#print axioms Data.exterior_exact
#print axioms Data.residual_one_node

end
end Kuratowski.K33OneNodeResidual
