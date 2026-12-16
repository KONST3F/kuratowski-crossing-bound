import Kuratowski.MarkedPayment
import Kuratowski.MarkedOrder
import K33TripodLedger
import ModeIIContacts

/-! Augment a prescribed two-terminal path in one actual component to
a three-terminal tree without ever leaving the very same piece. We
keep both a footprint and its two-terminal decoder. -/
namespace Kuratowski.OnePart.Six
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
  K33Tripod FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : Graph V E} {κ : Kind} {D : Subdivision κ.graph G}
    {x y z : V} {P R F : Finset E}

def Touch (G : Graph V E) (P : Finset E) (x : V) := ∃ e∈P,G.Incident e x

theorem touch_start (p : Link D x y P) : Touch G P x := by
  obtain ⟨Q,rfl,_⟩ := p
  exact Q.initial_incident

theorem touch_link (p : Link D x y P) (hz : OnCore D z) (h : Touch G P z) :
    z=x ∨ z=y := by
  obtain ⟨Q,rfl,_,outer⟩ := p
  obtain ⟨e,he,hi⟩ := h
  obtain ⟨i,rfl⟩ := Q.incident_vertex he hi
  rcases Q.ends_or_interior i with rfl|rfl|hi
  · exact .inl Q.first
  · exact .inr Q.last
  · obtain ⟨j,t,ht⟩ := hz
    exact (outer _ hi j t ht).elim

theorem touch_foot [Fintype V] {C : Component D F} {chord : E → Prop}
    (hu : P ⊆ pieceEdges D F chord (.outside C)) (hz : OnCore D z) (h : Touch G P z) :
    z∈footLabels D F C := by
  obtain ⟨e,he,hi⟩ := h
  have hh := physical_endpoints_omega D F chord C (hu he)
  have he' : InOmega D F C z := by
    rcases hi with h|h
    · exact h ▸ hh.1
    · exact h ▸ hh.2
  exact he'.resolve_left (no_core_in_component D F C hz)

/-- From a chosen foot to an interior point without visiting another
core vertex, including the case in which it is the foot's inner end. -/
private theorem access {C : Component D F} (hG : G.Loopless) (f : Foot D F C)
    (u : Off D) (hu : component D F u = C) (chord : E → Prop) :
    ∃ Q : G.Path f.label.val u.val, Q.edges ⊆ pieceEdges D F chord (.outside C) ∧
        ∀ i, ¬ OnCore D (Q.vertex i) ∨ Q.vertex i=f.label.val := by
  let S := pieceEdges D F chord (.outside C)
  let H := ModeII.restrictGraph (G₀:=G) S
  let good (x : V) := ¬ OnCore D x ∨ x=f.label.val
  let step := Graph.StepGood H good
  have lift {a b : Off D} (h : Relation.EqvGen (OffAdjacent D F) a b) :
      component D F a=C → component D F b=C → Relation.EqvGen step a.val b.val := by
    induction h with
    | rel a b h =>
      intro ha _
      obtain ⟨e,he,hJ⟩ := h
      have hh := (exact_outside_piece D F chord C e).mpr ⟨he,a,hJ.incident_left,ha⟩
      exact .rel _ _ ⟨.inl a.property,.inl b.property,⟨e,hh⟩,hJ⟩
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ IH => exact fun ha hb => .symm _ _ (IH hb ha)
    | trans a b c h _ IH IH' =>
      intro ha hc
      have hb : component D F b=C :=
        (show component D F a=component D F b from Quotient.sound h).symm.trans ha
      exact .trans _ _ _ (IH ha hb) (IH' hb hc)
  have path : Relation.EqvGen step f.label.val u.val := .trans _ f.inner.val _
    (.rel _ _ ⟨.inr rfl,.inl f.inner.property,
      ⟨f.edge.val,Foot.in_piece D F f chord⟩,f.joins.symm⟩)
    (lift (component_sound D F (f.group.trans hu.symm)) f.group hu)
  obtain ⟨P,hP⟩ := (Graph.path_of_eqvgen (ModeII.restrict_loopless S hG) path).resolve_left
    (fun h => u.property (h ▸ f.label.property))
  exact ⟨ModeII.lowerRestricted P,ModeII.lowerRestricted_edges P,hP⟩

def Away {leaf : Fin 3 → V} {middle : V} (D : Subdivision κ.graph G)
    (T : Tripod G leaf middle) : Prop :=
  Disjoint D.edges T.trace ∧
  ∀ i : Fin 3, ∀ j : Fin ((T.arm i).length+1), j≠0 →
    ∀ k : κ.Edge, ∀ l, (D.wire k).vertex l ≠ (T.arm i).vertex j

/-- A three-leaf footprint knows the old attachments and determines the
original link as soon as the pair of its terminals is identified. -/
structure Fork (D : Subdivision κ.graph G) (x y z : V) (P : Finset E) where
  center : V
  tree : Tripod G (TripodAttach.leaves x y z) center
  out : Away D tree
  sub : P ⊆ tree.trace

namespace Fork
variable (U : Fork D x y z P)

theorem touch {v : V} (hv : OnCore D v) (h : Touch G U.tree.trace v) :
    v=x ∨ v=y ∨ v=z := by
  obtain ⟨e,he,hi⟩ := h
  obtain ⟨i,hi'⟩ := (U.tree.mem_trace e).mp he
  obtain ⟨j,hj⟩ := (U.tree.arm i).incident_vertex hi' hi
  by_cases hj0 : j=0
  · rw [hj0,(U.tree.arm i).first] at hj
    fin_cases i
    · exact .inl hj.symm
    · exact .inr (.inl hj.symm)
    · exact .inr (.inr hj.symm)
  obtain ⟨k,l,hl⟩ := hv
  exact (U.out.2 i j hj0 k l (hl.trans hj.symm)).elim

theorem decode (p : Link D x y P) (q : Link D x y R) (sub : R ⊆ U.tree.trace) :
    P=R := by
  obtain ⟨A,hA,_⟩ := p
  obtain ⟨B,hB,_⟩ := q
  exact hA.symm.trans (((U.tree.decode_unique (i:=0) (j:=1) (by decide) A
    (hA.symm ▸ U.sub)).trans
    (U.tree.decode_unique (i:=0) (j:=1) (by decide) B (hB.symm ▸ sub)).symm).trans hB)

theorem not_link (hx : OnCore D x) (hy : OnCore D y) (hz : OnCore D z) (xy : x≠y)
    (xz : x≠z) (yz : y≠z) (u v : V) : ¬ Link D u v U.tree.trace := by
  intro q
  have ht (i : Fin 3) : Touch G U.tree.trace (TripodAttach.leaves x y z i) := by
    obtain ⟨e,he,hi⟩ := (U.tree.arm i).initial_incident
    exact ⟨e,U.tree.arm_in_trace i he,hi⟩
  have a := touch_link q hx (ht 0)
  have b := touch_link q hy (ht 1)
  have c := touch_link q hz (ht 2)
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> contradiction

end Fork
/-- No exclusion of parallel edges or assumption that the first two
legs came from a fixed tree is used. -/
theorem augment [Fintype V] {C : Component D F} {chord : E → Prop}
    (hG : G.Loopless) (p : Link D x y P) (hu : P ⊆ pieceEdges D F chord (.outside C))
    (hx : OnCore D x) (hy : OnCore D y) (hz : z∈footLabels D F C)
    (xz : x≠z) (yz : y≠z) :
    ∃ U : Fork D x y z P,U.tree.trace ⊆ pieceEdges D F chord (.outside C) := by
  obtain ⟨f,rfl⟩ := (mem_footLabels D F C _).mp hz
  obtain ⟨A,rfl,_,outer⟩ := p
  obtain ⟨e,he,_⟩ := A.initial_incident
  obtain ⟨_,u,hu',hc⟩ := (exact_outside_piece D F chord C e).mp (hu he)
  obtain ⟨i,hi⟩ := A.incident_vertex he hu'
  obtain ⟨Q,hq,avoid⟩ := access hG f u hc chord
  have start (j) : A.vertex j ≠ Q.vertex 0 := by
    rw [Q.first]
    intro h
    rcases A.ends_or_interior j with rfl|rfl|hm
    · exact xz (A.first.symm.trans h)
    · exact yz (A.last.symm.trans h)
    · obtain ⟨k,l,hl⟩ := f.label.property
      exact outer _ hm k l (hl.trans h.symm)
  have avoidEnds (j) : Q.vertex j≠x ∧ Q.vertex j≠y := by
    rcases avoid j with hj|hj
    · exact ⟨fun h => hj (h.symm ▸ hx),fun h => hj (h.symm ▸ hy)⟩
    · exact ⟨fun h => xz (h.symm.trans hj),fun h => yz (h.symm.trans hj)⟩
  obtain ⟨m,_,R,T,_,_,_,hr,_,htrace⟩ := TripodAttach.first_contact_tripod A Q start avoidEnds
    ⟨_,i,Q.last.trans hi.symm⟩
  have sub : T.trace ⊆ pieceEdges D F chord (.outside C) := by
    rw [htrace]
    refine Finset.union_subset hu ?_
    intro e he
    obtain ⟨k,_,hk⟩ := (hr e).mp he
    exact hq ((Q.mem_edges _).mpr ⟨k,hk⟩)
  have out : Away D T := by
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro e he hT
      obtain ⟨_,v,hv,_⟩ := (exact_outside_piece D F chord C e).mp (sub hT)
      exact v.property (incident_on_core D he hv)
    intro l j hj k b eq
    obtain ⟨e,he,hv⟩ := (T.arm l).vertex_has_incident j
    have hh := T.arm_in_trace l he
    rw [htrace] at hh
    rcases Finset.mem_union.mp hh with h|h
    · obtain ⟨t,ht⟩ := A.incident_vertex h hv
      rcases A.ends_or_interior t with rfl|rfl|hm
      · exact Ledger.noninitial_not_leaf T l 0 j hj (ht.symm.trans A.first)
      · exact Ledger.noninitial_not_leaf T l 1 j hj (ht.symm.trans A.last)
      · exact outer _ hm k b (eq.trans ht.symm)
    · obtain ⟨n,_,hn⟩ := (hr e).mp h
      obtain ⟨t,ht⟩ := Q.incident_vertex ((Q.mem_edges _).mpr ⟨n,hn⟩) hv
      rcases avoid t with ho|ho
      · exact ho ⟨k,b,eq.trans ht.symm⟩
      · exact Ledger.noninitial_not_leaf T l 2 j hj (ht.symm.trans ho)
  exact ⟨⟨_,T,out,by rw [htrace];exact Finset.subset_union_left⟩,sub⟩

#print axioms augment
#print axioms Fork.decode
#print axioms Fork.not_link
end
end Kuratowski.OnePart.Six
