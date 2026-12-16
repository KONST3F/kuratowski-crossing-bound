import K33Tripod
import TripodAttach

/-! Connect the prescribed path and chosen entering leg to the actual
same-class tripod witnesses, with exact off-core trace and decoding. -/
namespace Kuratowski.K33Tripod.Ledger
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

theorem noninitial_not_leaf {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)
    (i j : Fin 3) (k : Fin ((T.arm i).length+1)) (hk : k≠0) :
    (T.arm i).vertex k ≠ leaf j := by
  intro he
  by_cases hh : i=j
  · subst j
    exact hk ((T.arm i).vertex.injective (he.trans (T.arm i).first.symm))
  · have hn := (T.onlyCenter i j hh k 0 (he.trans (T.arm j).first.symm)).2
    exact (Nat.ne_of_lt (T.arm j).positive) (congrArg Fin.val hn)

variable (D : Core (G:=G))

/-- If the prescribed path meets the old core only at its endpoints,
and the third route only at its starting terminal, shortening at first
contact supplies the certified exterior tripod. The actual first
third-route edge is retained. -/
theorem exterior_from_first_contact {a b c d : V} (P : G.Path a b) (Q : G.Path c d)
    (start_not_on : ∀ i, P.vertex i ≠ Q.vertex 0)
    (avoidEnds : ∀ j, Q.vertex j≠a ∧ Q.vertex j≠b)
    (existsContact : ∃ j i, Q.vertex j=P.vertex i)
    (pEdges : Disjoint D.edges P.edges) (qEdges : Disjoint D.edges Q.edges)
    (pInterior : ∀ x, P.Interior x → ∀ k : Kind.K33.Edge,
      ∀ j : Fin ((D.wire k).length+1), (D.wire k).vertex j≠x)
    (qInterior : ∀ i : Fin (Q.length+1), i≠0 → ∀ k : Kind.K33.Edge,
      ∀ j : Fin ((D.wire k).length+1), (D.wire k).vertex j≠Q.vertex i) :
    ∃ (m : Fin (P.length+1)) (R : G.Path c (P.vertex m))
      (T : Tripod G (TripodAttach.leaves a b c) (P.vertex m)),
      Exterior.BetweenCore D T ∧ T.trace=P.edges ∪ R.edges ∧
        Q.edge ⟨0,Q.positive⟩ ∈ R.edges ∧
        (T.between (i := 0) (j := 1) (by decide)).edges=P.edges := by
  obtain ⟨m,j,R,T,_,_,_,hr,he,htrace⟩ :=
    TripodAttach.first_contact_tripod P Q start_not_on avoidEnds existsContact
  have hrSub : R.edges ⊆ Q.edges := by
    intro e hi
    obtain ⟨i,_,hie⟩ := (hr e).mp hi
    exact (Q.mem_edges _).mpr ⟨i,hie⟩
  have hc : Exterior.BetweenCore D T := by
    constructor
    · rw [htrace]
      exact Disjoint.sup_right pEdges (qEdges.mono (fun _ x => x) hrSub)
    · intro i j hj k l hl
      obtain ⟨e,he,hv⟩ := (T.arm i).vertex_has_incident j
      have hh := T.arm_in_trace i he
      rw [htrace] at hh
      rcases Finset.mem_union.mp hh with hh | hh
      · obtain ⟨t,ht⟩ := P.incident_vertex hh hv
        rcases P.ends_or_interior t with ha|hb|hi
        · rw [ha,P.first] at ht
          exact noninitial_not_leaf T i 0 j hj ht.symm
        · rw [hb,P.last] at ht
          exact noninitial_not_leaf T i 1 j hj ht.symm
        · exact pInterior _ (ht ▸ hi) k l hl
      · obtain ⟨t,ht⟩ := Q.incident_vertex (hrSub hh) hv
        by_cases ht0 : t=0
        · rw [ht0,Q.first] at ht
          exact noninitial_not_leaf T i 2 j hj ht.symm
        · exact qInterior t ht0 k l (hl.trans ht.symm)
  let P' : G.Path (TripodAttach.leaves a b c 0) (TripodAttach.leaves a b c 1) :=
    P.relabelEnds rfl rfl
  have hp : P'.edges ⊆ T.trace := by
    rw [htrace]
    exact fun _ hh => Finset.mem_union_left _ hh
  exact ⟨m,R,T,hc,htrace,he,(T.decode_unique (by decide) P' hp).symm⟩

/-- Which old vertices are contacted by the exterior trace depends only
on the trace edge IDs, not its presentation as three arms. -/
theorem old_contact_iff_leaf {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)
    (h : Exterior.BetweenCore D T) (v : Kind.K33.Vertex) :
    (∃ e∈T.trace, G.Incident e (D.branch v)) ↔ ∃ i, leaf i=D.branch v := by
  constructor
  · rintro ⟨e,he,hi⟩
    obtain ⟨i,hi'⟩ := (T.mem_trace e).mp he
    obtain ⟨j,hj⟩ := (T.arm i).incident_vertex hi' hi
    have hj0 : j=0 := by
      by_cases hj0 : j=0
      · exact hj0
      · obtain ⟨k,l,hl⟩ := Exterior.branch_on_wire D v
        exact False.elim (h.2 i j hj0 k l (hl.trans hj.symm))
    exact ⟨i,(T.arm i).first.symm.trans (hj0 ▸ hj)⟩
  · rintro ⟨i,hi⟩
    obtain ⟨e,he,hie⟩ := (T.arm i).initial_incident
    exact ⟨e,T.arm_in_trace i he,hi ▸ hie⟩

/-- Same-class S witnesses with the same final physical support have
the same replacement position and exterior trace. Their requested
paths between any fixed labeled pair of terminals therefore coincide. -/
theorem decode_allNodal {leaf leaf' : Fin 3 → V} {middle middle' : V}
    (T : Tripod G leaf middle) (U : Tripod G leaf' middle')
    (hT : Exterior.BetweenCore D T) (hU : Exterior.BetweenCore D U)
    (lT : ∀ i, leaf i=D.branch (Sum.inl i)) (lU : ∀ i, leaf' i=D.branch (Sum.inl i))
    {p q : Right}
    (eq : (Exterior.allNodalWitness T hT lT p).edges=(Exterior.allNodalWitness U hU lU q).edges)
    {i j : Fin 3} (h : i≠j) :
    p=q ∧ T.trace=U.trace ∧ (T.between h).edges=(U.between h).edges := by
  have ht : T.trace=U.trace := by
    ext e
    rw [← Exterior.allNodal_outside T hT lT p,← Exterior.allNodal_outside U hU lU q,eq]
  have hpq : p=q := by
    by_cases h : p=q
    · exact h
    · obtain ⟨e,he,_⟩ := (D.wire (0,p)).initial_incident
      have hl := (Exterior.allNodal_position_encoding U hU lU q he).mpr h
      rw [← eq] at hl
      exact False.elim ((Exterior.allNodal_position_encoding T hT lT p he).mp hl rfl)
  exact ⟨hpq,ht,T.same_trace_decode U ht h h
    ((lU i).trans (lT i).symm) ((lU j).trans (lT j).symm)⟩

#print axioms exterior_from_first_contact
#print axioms old_contact_iff_leaf
#print axioms decode_allNodal

end
end Kuratowski.K33Tripod.Ledger
