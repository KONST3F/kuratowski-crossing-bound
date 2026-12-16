import Kuratowski.K33CommonMarkTripod

/-! A constructive front door for the nonlocal common-mark tripod
case. The chosen third route is cut at its first meeting with
the actual original thread, retaining its physical first edge;
the three resulting arms are then used by the native K₃,₃ witness. -/
namespace Kuratowski.K33CommonMarkFirstContact

open K33Tripod (Core)
open K33CommonMarkTripod
open K33CommonCarrierSupport (Thread)
open TwoPartWitness (OldVertex)
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V₀ : Type u} {F₀ : Type v} {G : Graph V₀ F₀}

def flipMark (i : Fin 3) : Fin 3 := if i=0 then 0 else if i=1 then 2 else 1

private theorem flipMark_inj : Function.Injective flipMark := by
  change ∀ x y, flipMark x=flipMark y → x=y
  decide +kernel

private theorem flipMark_surj : ∀ x, ∃ y, flipMark y=x := by decide +kernel

variable {D : Core (G:=G)} (L : MarksOnOld D)

def oldLeaf : Fin 3 → V₀ :=
  TripodAttach.leaves (D.branch (.inl 0)) L.tVertex (D.branch (.inl 1))

theorem leaf_map (i : Fin 3) : (oldLeaf L) (flipMark i)=L.leaf i := by
  fin_cases i <;> rfl

variable {z : V₀} (S : Tripod G (oldLeaf L) z)

def reorder : Tripod G L.leaf z where
  arm := fun i => (S.arm (flipMark i)).relabelEnds (leaf_map L i) rfl
  onlyCenter := fun i j h a b hab =>
    S.onlyCenter (flipMark i) (flipMark j) (fun he => h (flipMark_inj he)) a b hab
  separated := fun i j h => S.separated (flipMark i) (flipMark j) (fun he => h (flipMark_inj he))

theorem reorder_trace : (reorder L S).trace=S.trace := by
  ext e
  rw [Tripod.mem_trace,Tripod.mem_trace]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨flipMark i,hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := flipMark_surj j
    exact ⟨i,hj⟩

theorem reorder_exterior (outside : K33Tripod.Exterior.BetweenCore D S) :
    K33Tripod.Exterior.BetweenCore D (reorder L S) := by
  constructor
  · rw [reorder_trace L]
    exact outside.1
  · intro i j hj k l hl
    exact outside.2 (flipMark i) j hj k l hl

/-- The selected support route already begins with its required
literal entrance edge from c. The original thread comes from t
to a. This theorem shortens the support route, constructs the actual
tripod, and retains both original charged edges in the resulting
nonlocal two-part witness. -/
theorem first_contact_common_mark
    (P : Thread G L.tVertex (D.branch (.inl 0)))
    (Q : Thread G L.tVertex L.sVertex)
    {w : V₀} (R : G.Path (D.branch (.inl 1)) w)
    (start_not_on : ∀ i, P.path.reverse.vertex i≠R.vertex 0)
    (avoidEnds : ∀ j, R.vertex j≠D.branch (.inl 0) ∧ R.vertex j≠L.tVertex)
    (meets : ∃ j i, R.vertex j=P.path.reverse.vertex i)
    (pOld : Disjoint D.edges P.path.edges) (rOld : Disjoint D.edges R.edges)
    (qOld : Disjoint D.edges Q.path.edges)
    (pOutside : ∀ x, P.path.Interior x → ¬ OldVertex D x)
    (qOutside : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (rOutside : ∀ i : Fin (R.length+1), i≠0 → ¬ OldVertex D (R.vertex i))
    (qAvoidP : ∀ x, Q.path.Interior x → ∀ i, P.path.reverse.vertex i≠x)
    (qAvoidR : ∀ x, Q.path.Interior x → ∀ i, R.vertex i≠x)
    (partT partQ : Finset F₀) (split : Disjoint partT partQ)
    (pPart : P.path.edges⊆partT) (rPart : R.edges⊆partT) (qPart : Q.path.edges⊆partQ) :
    ∃ (B : Core (G:=G)) (z : V₀) (T : Tripod G L.leaf z),
      PaidTripod L B T Q partT partQ ∧
      entrance T 0=P.charged ∧ entrance T 1=R.edge R.firstIndex ∧
      (T.between (i:=2) (j:=0) (by decide)).edges=P.path.edges := by
  obtain ⟨m,_,R',A,_,_,_,hpref,hFirst,htrace⟩ :=
    TripodAttach.first_contact_tripod P.path.reverse R start_not_on avoidEnds meets
  have rSub : R'.edges⊆R.edges := by
    intro e he
    obtain ⟨i,_,hi⟩ := (hpref e).mp he
    exact (R.mem_edges e).mpr ⟨i,hi⟩
  have htrace' : A.trace=P.path.edges∪R'.edges :=
    htrace.trans (congrArg (fun U : Finset F₀ => U∪R'.edges) P.path.reverse_edges)
  have oldA : K33Tripod.Exterior.BetweenCore D A := by
    constructor
    · rw [htrace']
      apply Finset.disjoint_left.mpr
      intro e he hf
      rcases Finset.mem_union.mp hf with hp|hr
      · exact Finset.disjoint_left.mp pOld he hp
      · exact Finset.disjoint_left.mp rOld he (rSub hr)
    · intro i j hj k l hl
      obtain ⟨e,he,hI⟩ := (A.arm i).vertex_has_incident j
      have hh := A.arm_in_trace i he
      rw [htrace'] at hh
      rcases Finset.mem_union.mp hh with hp|hr
      · obtain ⟨a,ha⟩ := P.path.incident_vertex hp hI
        rcases P.path.ends_or_interior a with h|h|h
        · rw [h,P.path.first] at ha
          exact K33Tripod.Ledger.noninitial_not_leaf A i 1 j hj ha.symm
        · rw [h,P.path.last] at ha
          exact K33Tripod.Ledger.noninitial_not_leaf A i 0 j hj ha.symm
        · exact pOutside _ (Eq.mp (congrArg P.path.Interior ha) h) ⟨k,l,hl⟩
      · obtain ⟨a,ha⟩ := R.incident_vertex (rSub hr) hI
        by_cases h : a=0
        · rw [h,R.first] at ha
          exact K33Tripod.Ledger.noninitial_not_leaf A i 2 j hj ha.symm
        · exact rOutside a h ⟨k,l,hl.trans ha.symm⟩
  let T := reorder L A
  have traceT : T.trace=P.path.edges∪R'.edges := (reorder_trace L A).trans htrace'
  have tSide : T.trace⊆partT := by
    rw [traceT]
    exact Finset.union_subset pPart (fun _ h => rPart (rSub h))
  have qAwayArms (x : V₀) (hq : Q.path.Interior x) (i : Fin 3)
      (j : Fin ((T.arm i).length+1)) : (T.arm i).vertex j≠x := by
    intro h
    obtain ⟨e,he,hin⟩ := (T.arm i).vertex_has_incident j
    have hh := T.arm_in_trace i he
    rw [traceT] at hh
    rcases Finset.mem_union.mp hh with hp|hr
    · have hp' : e∈P.path.reverse.edges :=
        Eq.mp (congrArg (fun U : Finset F₀ => e∈U) P.path.reverse_edges.symm) hp
      obtain ⟨a,ha⟩ := P.path.reverse.incident_vertex hp' hin
      exact qAvoidP x hq a (ha.trans h)
    · obtain ⟨a,ha⟩ := R.incident_vertex (rSub hr) hin
      exact qAvoidR x hq a (ha.trans h)
  obtain ⟨B,hB,_⟩ := common_mark_tripod (Q:=Q) (reorder_exterior L A oldA) split tSide qPart qOld
    qOutside qAwayArms
  have pPres : P.path.edges⊆T.trace := by
    intro e he
    rw [traceT]
    exact Finset.mem_union.mpr (.inl he)
  have hFirst' : R.edge R.firstIndex∈T.trace := by
    rw [traceT]
    exact Finset.mem_union.mpr (.inr hFirst)
  have hR : G.Incident (R.edge R.firstIndex) (D.branch (.inl 1)) :=
    Eq.mp (congrArg (G.Incident (R.edge R.firstIndex)) R.firstIndex_first)
      (R.adjacent R.firstIndex).incident_left
  refine ⟨B,_,T,hB,?_,?_,?_⟩
  · exact (entrance_recovered T 0 P.charged (pPres P.has_charged) P.charged_at_target).symm
  · exact (entrance_recovered T 1 _ hFirst' hR).symm
  · exact (T.decode_unique (i:=2) (j:=0) (by decide) P.path pPres).symm

#print axioms reorder_trace
#print axioms reorder_exterior
#print axioms first_contact_common_mark

end
end Kuratowski.K33CommonMarkFirstContact
