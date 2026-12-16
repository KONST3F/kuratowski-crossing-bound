import Kuratowski.TwoPolePaths

/-! Lift actual subdivision paths, preserving the original branch set.
No hypothesis about witnesses after replacement is left in `weighted_split`. -/
namespace Kuratowski.TwoPole
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

theorem liftSubdivision (Z : TwoPole G) {k : Kind}
    (D : Subdivision k.graph (G.addVirtual Z.s Z.t))
    (hD : D.edges⊆augmented Z.left) (T : Finset E)
    (hT : T∈choices D.edges (pathSets G Z.right Z.s Z.t)) :
    ∃ B : Subdivision k.graph G, B.branch=D.branch ∧ B.edges=realPart D.edges ∪ T := by
  let old := G.addVirtual Z.s Z.t
  have hwire (j : k.Edge) : (D.wire j).edges⊆augmented Z.left :=
    fun e he => hD ((D.mem_edges e).mpr ⟨j,he⟩)
  have htR : T⊆Z.right := choices_subset hT
  let N (j : k.Edge) : Prop := none∈(D.wire j).edges
  let NP (x : V) : Prop :=
    ∃ Q : G.Path Z.s Z.t, Q.edges=T ∧ Q.Interior x
  have hlocal (j : k.Edge) :
      ∃ R : G.Path (D.branch (k.graph.ends j).1) (D.branch (k.graph.ends j).2),
        R.edges=realPart (D.wire j).edges ∪ (if N j then T else ∅) ∧
        ∀ x : V, R.Interior x → (D.wire j).Interior x ∨ (N j ∧ NP x) := by
    by_cases hj : N j
    · have hJ : none∈D.edges := (D.mem_edges none).mpr ⟨j,hj⟩
      have hh : T∈pathSets G Z.right Z.s Z.t := by simpa [choices,hJ] using hT
      obtain ⟨_,Q,hQ⟩ := (mem_pathSets _ _ _ _ _).mp hh
      obtain ⟨R,hR,hi⟩ := Z.liftPath (D.wire j) Q (hwire j) (hQ.symm ▸ htR)
      exact ⟨R,by simpa only [N,hQ] using hR,fun x hx=> (hi x hx).imp id
        (fun H=> ⟨H.1,Q,hQ,H.2⟩)⟩
    · refine ⟨(D.wire j).dropVirtual hj,?_,fun x hx=>Or.inl (((D.wire j).dropVirtual_interior hj x).mp hx)⟩
      rw [Graph.Path.dropVirtual_edges,ite_eq_right hj,Finset.union_empty]
  let R (j : k.Edge) := (hlocal j).choose
  have RE (j : k.Edge) : (R j).edges=realPart (D.wire j).edges ∪ (if N j then T else ∅) :=
    (hlocal j).choose_spec.1
  have RI (j : k.Edge) : ∀ x, (R j).Interior x → (D.wire j).Interior x ∨ (N j ∧ NP x) :=
    (hlocal j).choose_spec.2
  have branch_in_old_wire (b : k.Vertex) : ∃ j : k.Edge, ∃ i, (D.wire j).vertex i=D.branch b := by
    have hg := D.kuratowski_branch_degree b
    change 3≤old.degreeOn D.edges (D.branch b) at hg
    rw [Graph.degreeOn_eq] at hg
    have hc : 0 < (D.edges.filter fun e => old.Incident e (D.branch b)).card := by omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp hc
    obtain ⟨j,hj⟩ := (D.mem_edges e).mp (Finset.mem_filter.mp he).1
    exact ⟨j,(D.wire j).incident_vertex hj (Finset.mem_filter.mp he).2⟩
  have no_old (x : V) (hn : NP x) (j : k.Edge) (i : Fin ((D.wire j).length+1)) :
      (D.wire j).vertex i≠x := by
    obtain ⟨Q,hQ,hi⟩ := hn
    exact Z.interior_avoids (D.wire j) Q (hwire j) (hQ.symm ▸ htR) x hi i
  have no_both {j l : k.Edge} (hjl : j≠l) : N j → ¬ N l :=
    fun hj hl => Finset.disjoint_left.mp (D.edge_disjoint j l hjl) hj hl
  have narrow (j : k.Edge) {e : E} (h : e∈(R j).edges) :
      e∈realPart (D.wire j).edges ∨ (N j ∧ e∈T) := by
    rw [RE] at h
    by_cases hj : N j <;> simpa [hj] using h
  let B : Subdivision k.graph G :=
    { branch := D.branch
      wire := R
      interior_avoids_branch := by
        intro j b hi
        rcases RI j (D.branch b) hi with h|h
        · exact D.interior_avoids_branch j b h
        · obtain ⟨l,i,he⟩ := branch_in_old_wire b
          exact no_old _ h.2 l i he
      internal_disjoint := by
        intro j l hjl x hj hl
        rcases RI j x hj with h|h <;> rcases RI l x hl with g|g
        · exact D.internal_disjoint j l hjl x h g
        · obtain ⟨i,_,_,he⟩ := h
          exact no_old x g.2 j i he
        · obtain ⟨i,_,_,he⟩ := g
          exact no_old x h.2 l i he
        · exact no_both hjl h.1 g.1
      edge_disjoint := by
        intro j l hjl
        apply Finset.disjoint_left.mpr
        intro e hj hl
        rcases narrow j hj with h|h <;> rcases narrow l hl with g|g
        · exact Finset.disjoint_left.mp (D.edge_disjoint j l hjl)
            ((mem_realPart _ _).mp h) ((mem_realPart _ _).mp g)
        · exact Finset.disjoint_left.mp Z.apart (realPart_subset (hwire j) h) (htR g.2)
        · exact Finset.disjoint_left.mp Z.apart (realPart_subset (hwire l) g) (htR h.2)
        · exact no_both hjl h.1 g.1 }
  refine ⟨B,rfl,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨j,hj⟩ := (B.mem_edges e).mp he
    rcases narrow j hj with h|h
    · exact Finset.mem_union_left _ ((mem_realPart _ _).mpr
        ((D.mem_edges (some e)).mpr ⟨j,(mem_realPart _ _).mp h⟩))
    · exact Finset.mem_union_right _ h.2
  · intro he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨j,hj⟩ := (D.mem_edges _).mp ((mem_realPart _ _).mp h)
      apply (B.mem_edges e).mpr
      refine ⟨j,?_⟩
      change e∈(R j).edges
      rw [RE]
      exact Finset.mem_union_left _ ((mem_realPart _ _).mpr hj)
    · have hv : none∈D.edges := by
        by_contra hn
        have h0 : T=∅ := (choices_empty_iff hT).mpr hn
        simp [h0] at h
      obtain ⟨j,hj⟩ := (D.mem_edges none).mp hv
      apply (B.mem_edges e).mpr
      refine ⟨j,?_⟩
      change e∈(R j).edges
      rw [RE,ite_eq_left (show N j from hj)]
      exact Finset.mem_union_right _ h

theorem validLifts [Fintype E] (Z : TwoPole G) : ValidLifts G Z.left Z.right Z.s Z.t := by
  intro U hU
  obtain ⟨K,hK,hKU⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hKU
  obtain ⟨hsub,k,D,rfl⟩ := (mem_kuratowskiSets _ _ _).mp hK
  obtain ⟨B,_,hB⟩ := Z.liftSubdivision D hsub T hT
  exact ⟨k,B,hB⟩

theorem weighted_split [Fintype E] (Z : TwoPole G) (w : E→ℕ) :
    weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.right w Z.s Z.t)) (augmented Z.left) +
      weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.left w Z.s Z.t)) (augmented Z.right) ≤
      weightedCount G w (Z.left∪Z.right) :=
  Z.weighted_split_le w Z.validLifts Z.reverseSides.validLifts

end
end Kuratowski.TwoPole

