import Kuratowski.TwoPartWitness
import K33Local

/-! Native sequential retention. A first actual witness fixes the exterior
edge trace of P. A second nonempty interval lives on a literal wire of
that first witness; replacing it by Q preserves both paths exactly when
that interval avoids the edge labels of P. Both Kuratowski prototypes are
supported by their existing native local replacement theorems. -/
namespace Kuratowski.SequentialRetention

open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {K : Kind}

open TwoPartWitness (OldVertex)

/-- Parse actual wire and vertex indices in the already constructed
subdivision, rather than a schematic name for a carrier. -/
structure Interval (B : Subdivision K.graph G) where
  wire : K.Edge
  lo : Fin ((B.wire wire).length+1)
  hi : Fin ((B.wire wire).length+1)
  strict : lo < hi

namespace Interval
variable {B : Subdivision K.graph G} (I : Interval B)

def start : V := (B.wire I.wire).vertex I.lo
def stop : V := (B.wire I.wire).vertex I.hi
def footprint : Finset E := ((B.wire I.wire).slice I.lo I.hi I.strict).edges

theorem mem_footprint (e : E) :
    e∈I.footprint ↔
      ∃ i : Fin (B.wire I.wire).length,
        I.lo.val≤i.val ∧ i.val<I.hi.val ∧ (B.wire I.wire).edge i=e :=
  (B.wire I.wire).mem_slice_edges I.strict e

theorem footprint_sub : I.footprint ⊆ (B.wire I.wire).edges :=
  TwoPartWitness.slice_edges_sub _ I.strict

theorem footprint_old : I.footprint ⊆ B.edges := fun e he =>
  (B.mem_edges e).mpr ⟨I.wire,I.footprint_sub he⟩

theorem starts_old : OldVertex B I.start := ⟨I.wire,I.lo,rfl⟩
theorem stops_old : OldVertex B I.stop := ⟨I.wire,I.hi,rfl⟩

/-- A support that lies on another native wire cannot be removed by this
interval, even when parallel old edges have equal endpoints. -/
theorem avoids_other_wire {j : K.Edge} (neq : j≠I.wire) (A : Finset E)
    (h : A⊆(B.wire j).edges) : Disjoint I.footprint A :=
  (B.edge_disjoint _ _ neq.symm).mono I.footprint_sub h

/-- On the same wire it suffices to check literal old edge indices
lie before or after the interval. This also handles a support of
several disjoint retained segments on that wire. -/
theorem avoids_from_positions (A : Finset E)
    (h : ∀ e∈A, ∃ i : Fin (B.wire I.wire).length,
      (i.val < I.lo.val ∨ I.hi.val ≤ i.val) ∧ (B.wire I.wire).edge i=e) :
    Disjoint I.footprint A := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hl,hr,hi⟩ := (I.mem_footprint e).mp he
  obtain ⟨j,hj,hje⟩ := h e hf
  have eq := congrArg Fin.val ((B.wire I.wire).edge.injective (hi.trans hje.symm))
  omega

/-- Dispatch to the checked physical K₅/K₃,₃ local replacements. -/
theorem replace_exact (Q : G.Path I.start I.stop)
    (outside : ∀ x, Q.Interior x → ¬ OldVertex B x)
    (apart : Disjoint B.edges Q.edges) :
    ∃ C : Subdivision K.graph G,
      C.branch=B.branch ∧ C.edges=(B.edges\I.footprint)∪Q.edges := by
  have avo (x : V) (hx : Q.Interior x) (j : K.Edge)
      (i : Fin ((B.wire j).length+1)) : (B.wire j).vertex i≠x :=
    fun h => outside x hx ⟨j,i,h⟩
  cases K
  · obtain ⟨C,hbr,he⟩ := K5Local.replace_local B I.wire I.lo I.hi I.strict Q apart avo
    have hh : K5Local.intervalEdges B I.wire I.lo I.hi=I.footprint :=
      Finset.ext fun e => (K5Local.mem_intervalEdges B I.wire I.lo I.hi e).trans
        (I.mem_footprint e).symm
    exact ⟨C,hbr,he.trans (congrArg (fun S : Finset E => (B.edges\S)∪Q.edges) hh)⟩
  · obtain ⟨C,hbr,he⟩ := K33Local.replace_local B I.wire I.lo I.hi I.strict Q apart avo
    have hh : K33Local.intervalEdges B I.wire I.lo I.hi=I.footprint :=
      Finset.ext fun e => (K33Local.mem_intervalEdges B I.wire I.lo I.hi e).trans
        (I.mem_footprint e).symm
    exact ⟨C,hbr,he.trans (congrArg (fun S : Finset E => (B.edges\S)∪Q.edges) hh)⟩

end Interval

/-- Since native wires are genuine nonempty paths, a vertex used by
the subdivision is exactly a vertex incident with one of its edge labels. -/
theorem vertex_iff_incident (B : Subdivision K.graph G) (x : V) :
    OldVertex B x ↔ ∃ e∈B.edges, G.Incident e x := by
  constructor
  · rintro ⟨j,i,hi⟩
    let W := B.wire j
    by_cases h : i.val<W.length
    · let idx : Fin W.length := ⟨i.val,h⟩
      have hh : W.vertex idx.castSucc=x := hi
      have hinc := (W.adjacent idx).incident_left
      exact ⟨W.edge idx,(B.mem_edges _).mpr ⟨j,(W.mem_edges _).mpr ⟨idx,rfl⟩⟩,
        Eq.mp (congrArg (G.Incident (W.edge idx)) hh) hinc⟩
    · have hL : i.val=W.length := by
        have hh : i.val<W.length+1 := i.isLt
        omega
      let idx : Fin W.length := ⟨W.length-1,by have hh:=W.positive; omega⟩
      have hidx : idx.succ=i := Fin.ext (by
        change W.length-1+1=i.val
        have hp:=W.positive
        omega)
      have hh : W.vertex idx.succ=x := (congrArg W.vertex hidx).trans hi
      have hinc := (W.adjacent idx).incident_right
      exact ⟨W.edge idx,(B.mem_edges _).mpr ⟨j,(W.mem_edges _).mpr ⟨idx,rfl⟩⟩,
        Eq.mp (congrArg (G.Incident (W.edge idx)) hh) hinc⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨j,hj⟩ := (B.mem_edges e).mp he
    exact ⟨j,(B.wire j).incident_vertex hj hx⟩

variable (D B : Subdivision K.graph G) {s t : V} (P : G.Path s t)

/-- Provenance of the first witness follows from its physical edge trace.
No extra assumption about the first witness's hidden routing choices is used. -/
theorem first_vertex_provenance (hB : B.edges\D.edges=P.edges)
    (hs : OldVertex D s) (ht : OldVertex D t) {x : V}
    (hx : OldVertex B x) : OldVertex D x ∨ P.Interior x := by
  obtain ⟨e,he,hinc⟩ := (vertex_iff_incident B x).mp hx
  by_cases hd : e∈D.edges
  · exact .inl ((vertex_iff_incident D x).mpr ⟨e,hd,hinc⟩)
  · have hp : e∈P.edges :=
      Eq.mp (congrArg (fun S : Finset E => e∈S) hB) (Finset.mem_sdiff.mpr ⟨he,hd⟩)
    obtain ⟨i,hi⟩ := P.incident_vertex hp hinc
    rcases P.ends_or_interior i with h|h|h
    · rw [h,P.first] at hi
      exact .inl (Eq.mp (congrArg (OldVertex D) hi) hs)
    · rw [h,P.last] at hi
      exact .inl (Eq.mp (congrArg (OldVertex D) hi) ht)
    · exact .inr (Eq.mp (congrArg P.Interior hi) h)

variable {D B P} (I : Interval B) (Q : G.Path I.start I.stop)

theorem second_avoids_first_vertices
    (first : B.edges\D.edges=P.edges) (hs : OldVertex D s) (ht : OldVertex D t)
    (qOld : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (apart : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∀ x, Q.Interior x → ¬ OldVertex B x := by
  intro x h hx
  rcases first_vertex_provenance D B P first hs ht hx with ho|hp
  · exact qOld x h ho
  · exact apart x hp h

theorem second_avoids_first_edges
    (first : B.edges\D.edges=P.edges)
    (qOld : Disjoint D.edges Q.edges) (apart : Disjoint P.edges Q.edges) :
    Disjoint B.edges Q.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  by_cases hd : e∈D.edges
  · exact Finset.disjoint_left.mp qOld hd hf
  · have hp : e∈P.edges :=
      Eq.mp (congrArg (fun S : Finset E => e∈S) first) (Finset.mem_sdiff.mpr ⟨he,hd⟩)
    exact Finset.disjoint_left.mp apart hp hf

/-- Given exact first and second literal support identities, avoiding
P is both necessary and sufficient for the two-path exterior trace. -/
theorem exact_retention_iff {C : Subdivision K.graph G}
    (first : B.edges\D.edges=P.edges)
    (second : C.edges=(B.edges\I.footprint)∪Q.edges)
    (qOld : Disjoint D.edges Q.edges) (apart : Disjoint P.edges Q.edges) :
    C.edges\D.edges=P.edges∪Q.edges ↔ Disjoint I.footprint P.edges := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro e he hp
    have hc : e∈C.edges\D.edges :=
      Eq.mp (congrArg (fun S : Finset E => e∈S) h.symm) (Finset.mem_union.mpr (.inl hp))
    have hh : e∈(B.edges\I.footprint)∪Q.edges :=
      Eq.mp (congrArg (fun S : Finset E => e∈S) second) (Finset.mem_sdiff.mp hc).1
    rcases Finset.mem_union.mp hh with h|h
    · exact (Finset.mem_sdiff.mp h).2 he
    · exact Finset.disjoint_left.mp apart hp h
  · intro keep
    ext e
    rw [second,Finset.mem_sdiff,Finset.mem_union,Finset.mem_union]
    constructor
    · rintro ⟨h,hn⟩
      rcases h with h|h
      · exact .inl (Eq.mp (congrArg (fun S : Finset E => e∈S) first)
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,hn⟩))
      · exact .inr h
    · rintro (hp|hq)
      · have hh : e∈B.edges\D.edges :=
          Eq.mp (congrArg (fun S : Finset E => e∈S) first.symm) hp
        obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hh
        exact ⟨.inl (Finset.mem_sdiff.mpr ⟨he,fun hf => Finset.disjoint_left.mp keep hf hp⟩),hn⟩
      · exact ⟨.inr hq,fun he => Finset.disjoint_left.mp qOld he hq⟩

/-- Actual second local insertion, preserving all of P as well as an arbitrary
explicit protected bank A of labels outside the removed interval. -/
theorem insert_preserving (first : B.edges\D.edges=P.edges)
    (hs : OldVertex D s) (ht : OldVertex D t)
    (qOld : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (qOldEdges : Disjoint D.edges Q.edges)
    (pqI : ∀ x, P.Interior x → ¬ Q.Interior x)
    (pqE : Disjoint P.edges Q.edges)
    (keep : Disjoint I.footprint P.edges)
    (A : Finset E) (Afirst : A⊆B.edges) (Akeep : Disjoint I.footprint A) :
    ∃ C : Subdivision K.graph G,
      C.branch=B.branch ∧ C.edges=(B.edges\I.footprint)∪Q.edges ∧
        C.edges\D.edges=P.edges∪Q.edges ∧ A⊆C.edges := by
  obtain ⟨C,hb,hC⟩ := I.replace_exact Q
    (second_avoids_first_vertices I Q first hs ht qOld pqI)
    (second_avoids_first_edges I Q first qOldEdges pqE)
  refine ⟨C,hb,hC,(exact_retention_iff I Q first hC qOldEdges pqE).mpr keep,?_⟩
  intro e he
  exact Eq.mp (congrArg (fun S : Finset E => e∈S) hC.symm) (Finset.mem_union.mpr (.inl
    (Finset.mem_sdiff.mpr ⟨Afirst he,fun hf => Finset.disjoint_left.mp Akeep hf he⟩)))


/-- Common application: the marked second interval is on a different native
wire from the retained first path. No abstract non-interference premise
is required once this physical incidence has been certified. -/
theorem insert_on_other_wire (first : B.edges\D.edges=P.edges)
    (hs : OldVertex D s) (ht : OldVertex D t)
    (qOld : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (qOldEdges : Disjoint D.edges Q.edges)
    (pqI : ∀ x, P.Interior x → ¬ Q.Interior x)
    (pqE : Disjoint P.edges Q.edges)
    {j : K.Edge} (other : j≠I.wire) (pLies : P.edges⊆(B.wire j).edges) :
    ∃ C : Subdivision K.graph G,
      C.branch=B.branch ∧ C.edges=(B.edges\I.footprint)∪Q.edges ∧
        C.edges\D.edges=P.edges∪Q.edges := by
  obtain ⟨C,hb,hc,he,_⟩ := insert_preserving I Q first hs ht qOld qOldEdges pqI pqE
    (I.avoids_other_wire other P.edges pLies) ∅ (Finset.empty_subset _) (by simp)
  exact ⟨C,hb,hc,he⟩

/-- Literal exterior support separates the two paths by the disjoint part
edge sets, even if the paths share a terminal vertex. -/
theorem decode_two_parts {C : Subdivision K.graph G}
    (exactTrace : C.edges\D.edges=P.edges∪Q.edges)
    (A B' : Finset E) (split : Disjoint A B') (first : P.edges⊆A) (second : Q.edges⊆B') :
    ((C.edges\D.edges)∩A=P.edges) ∧ ((C.edges\D.edges)∩B'=Q.edges) := by
  rw [exactTrace]
  constructor
  · ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inl h,first h⟩⟩
    rintro ⟨hp|hq,ha⟩
    · exact hp
    · exact (Finset.disjoint_left.mp split ha (second hq)).elim
  · ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inr h,second h⟩⟩
    rintro ⟨hp|hq,hb⟩
    · exact (Finset.disjoint_left.mp split (first hp) hb).elim
    · exact hq

#print axioms Interval.replace_exact
#print axioms Interval.avoids_other_wire
#print axioms Interval.avoids_from_positions
#print axioms vertex_iff_incident
#print axioms first_vertex_provenance
#print axioms second_avoids_first_vertices
#print axioms second_avoids_first_edges
#print axioms exact_retention_iff
#print axioms insert_preserving
#print axioms insert_on_other_wire
#print axioms decode_two_parts

end
end Kuratowski.SequentialRetention
