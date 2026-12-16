import NativeProtectedAllocation
import PhysicalNotch

/-! The requests selected by an actual chamber crossing, independent of
coordinate orders and of the assignment of weights. Only an exposed
physical edge can contribute; two exposed edges cannot share a terminal.
The latter condition is exactly what is needed to invoke the protected
matching at an arbitrary anchor. -/
namespace Kuratowski.CoreBridges.Omega.Requests
open Classical FrameAdapter Trace Protected LabelContraction BinaryCycles PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
variable (TD : TreeData (frame X F C).inside) (anchor : Foot X F C)

def Exposed (e : E) := ∃ i, physicalInc X F C TD anchor i = e

theorem exposed_iff_port (hG : G.Loopless) (e : E) :
    Exposed X F C TD anchor e ↔ ∃ b, (e,b) ∈ physicalPorts X F C TD anchor hG := by
  constructor
  · rintro ⟨i|l,rfl⟩
    · exact ⟨false,(physicalPorts_exact X F C TD anchor hG _ _).mpr
        (.inl ⟨i.val,rfl,i.property⟩)⟩
    · exact ⟨_,(physicalPorts_exact X F C TD anchor hG _ _).mpr
        (.inr ⟨l.val,rfl,l.property,rfl⟩)⟩
  · rintro ⟨b,hb⟩
    rcases (physicalPorts_exact X F C TD anchor hG e b).mp hb with ⟨i,hi,hu⟩|⟨l,hl,hu,_⟩
    · exact ⟨.inl ⟨i,hu⟩,hi⟩
    · exact ⟨.inr ⟨l,hu⟩,hl⟩

def DifferentTerminals (e f : E) :=
  ∀ x : V, OnCore X x → G.Incident e x → ¬G.Incident f x

omit [Fintype V] [LinearOrder V] in
theorem different_symm (e f : E) (h : DifferentTerminals X e f) :
    DifferentTerminals X f e := fun x hx hf he => h x hx he hf

theorem allowed (i j : FC X F C TD anchor)
    (h : DifferentTerminals X (physicalInc X F C TD anchor i) (physicalInc X F C TD anchor j)) :
    Protected.Allowed X F C TD anchor i j := by
  rintro ⟨a,b,ha,hb,_,hEq⟩
  have he : physicalInc X F C TD anchor i = a.edge.val :=
    congrArg (coordinateEmbed X F C) ha
  have hf : physicalInc X F C TD anchor j = b.edge.val :=
    congrArg (coordinateEmbed X F C) hb
  have hy : a.label.val = b.label.val := congrArg (fun u : LabelV X F C => u.val) hEq
  rw [he,hf] at h
  exact h a.label.val a.label.property a.joins.incident_right (hy.symm ▸ b.joins.incident_right)

def PairRequest (r : Finset E) := ∃ e f, r = {e,f} ∧ e≠f ∧
  Exposed X F C TD anchor e ∧ Exposed X F C TD anchor f ∧ DifferentTerminals X e f

abbrev Pair := {r : Finset E // PairRequest X F C TD anchor r}
abbrev Request := Outgoing X F C anchor ⊕ Pair X F C TD anchor

def required : Request X F C TD anchor → Finset E
  | .inl l => {l.val.val.edge.val}
  | .inr r => r.val

theorem pair_not_singleton (r : Pair X F C TD anchor) (z : E) : r.val ≠ {z} := by
  obtain ⟨e,f,he,hn,_⟩ := r.property
  have hcard : r.val.card = 2 := by rw [he]; simp [hn]
  intro h
  rw [h,Finset.card_singleton] at hcard
  contradiction

theorem required_inj : Function.Injective (required X F C TD anchor) := by
  rintro (l|p) (m|q) h
  · have he := Finset.singleton_inj.mp h
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext (foot_id_inj X F C (Subtype.ext he))))
  · exact (pair_not_singleton X F C TD anchor q _ h.symm).elim
  · exact (pair_not_singleton X F C TD anchor p _ h).elim
  · exact congrArg Sum.inr (Subtype.ext h)

section
variable [LinearOrder (FC X F C TD anchor)]

theorem pair_query (r : Pair X F C TD anchor) :
    ∃ q : Protected.Query X F C TD anchor,
      q.support.map (physicalInc X F C TD anchor) = r.val := by
  obtain ⟨e,f,hr,hn,⟨i,rfl⟩,⟨j,rfl⟩,hd⟩ := r.property
  have ht : i ≠ j := fun h => hn (congrArg _ h)
  rcases lt_or_gt_of_ne ht with h|h
  · refine ⟨.inr ⟨(i,j),h,allowed X F C TD anchor i j hd⟩,?_⟩
    rw [hr]
    simp [PortCoordinates.Query.support,PortCoordinates.Query.pos]
  · refine ⟨.inr ⟨(j,i),h,allowed X F C TD anchor j i (different_symm X _ _ hd)⟩,?_⟩
    rw [hr,Finset.pair_comm]
    simp [PortCoordinates.Query.support,PortCoordinates.Query.pos]

def query : Request X F C TD anchor → Protected.Query X F C TD anchor
  | .inl l => outgoingQuery X F C TD anchor l
  | .inr r => (pair_query X F C TD anchor r).choose

theorem query_read (r : Request X F C TD anchor) :
    (query X F C TD anchor r).support.map (physicalInc X F C TD anchor) =
      required X F C TD anchor r := by
  rcases r with l|p
  · exact query_support_exact X F C TD anchor l
  · exact (pair_query X F C TD anchor p).choose_spec

theorem query_inj : Function.Injective (query X F C TD anchor) := by
  intro r p h
  apply required_inj X F C TD anchor
  rw [← query_read,← query_read,h]
end

/-- A weight-free allocation. The fixed path at every outgoing leg is
exactly its original two legs and the unique tree chain, not merely a
path with the same endpoints. -/
structure Allocation (chord : E → Prop) where
  trace : Request X F C TD anchor ↪ Finset E
  contains : ∀ r, required X F C TD anchor r ⊆ trace r
  standard : ∀ l, trace (.inl l) =
    (TD.chain ((frame X F C).foot l.val.val).1 ((frame X F C).foot anchor).1).map (treeMap X F C) ∪
      {anchor.edge.val,l.val.val.edge.val}
  link : ∀ r, ∃ (s t : On X) (P : G.Path s.val t.val), P.edges = trace r ∧
    P.edges ⊆ pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x
  oriented : ∀ l : Outgoing X F C anchor,
    ∃ P : G.Path anchor.label.val l.val.val.label.val, P.edges = trace (.inl l) ∧
      P.edges ⊆ pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x

theorem allocate (chord : E → Prop) (hConn : ConnectedAfterTwo G F) (hG : G.IsSimple) :
    Nonempty (Allocation X F C TD anchor chord) := by
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let : LinearOrder (FC X F C TD anchor) := coordOrder X F C TD anchor
  let : Fintype (Protected.Query X F C TD anchor) := Fintype.ofFinite _
  let : Fintype (TreeData.CleanSets (frame X F C)) := Fintype.ofFinite _
  obtain ⟨g,hg,hfix,_⟩ := protected_matching X F C TD anchor
    (inside_loops_absent X F C hG.1)
    (gram_exact_instance X F C (omega_gram_exact X F C chord hConn hG))
    (fun _ => 1) (fun _ => le_rfl)
  let t : Request X F C TD anchor ↪ Finset E :=
    ⟨physicalSet X F C ∘ g ∘ query X F C TD anchor,
     (physicalSet_injective X F C).comp (g.injective.comp (query_inj X F C TD anchor))⟩
  have fixed_on (l : Outgoing X F C anchor) :
      t (.inl l) = physicalSet X F C (outgoingSet X F C TD anchor l) := by
    let r : reserved X F C TD anchor := ⟨outgoingQuery X F C TD anchor l,l,rfl⟩
    have hc : chosenOutgoing X F C TD anchor r = l :=
      outgoingQuery_inj X F C TD anchor r.property.choose_spec
    change physicalSet X F C (g r.val) = _
    rw [hfix r,Protected.fixed,hc]
  refine ⟨t,fun r => ?_,fun l => ?_,fun r => ?_,fun l => ?_⟩
  · rw [← query_read X F C TD anchor r]
    exact hg _
  · rw [fixed_on]
    exact generator_physical X F C TD anchor l.val
  · let p := g (query X F C TD anchor r)
    obtain ⟨s,t',P,hS,hsub,hI⟩ := clean_set_realize X F C chord p.val p.property
    exact ⟨⟨_,labels_on X F C s.property⟩,⟨_,labels_on X F C t'.property⟩,P,hS,hsub,hI⟩
  · rw [fixed_on]
    exact native_path X F C TD anchor chord l.val l.property

#print axioms exposed_iff_port
#print axioms allocate
end
end Kuratowski.CoreBridges.Omega.Requests
