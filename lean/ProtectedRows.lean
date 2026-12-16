import OmegaTrace
import Kuratowski.FrameFreeCoordinates

/-! The distinguished analytic unit rows are actual original paths,
with both named physical feet and exactly the selected tree support. -/
namespace Kuratowski.CoreBridges.Omega.Protected
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter Trace LabelContraction BinaryCycles

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
local instance : DecidableEq (TraceCoord X F C) :=
  @instDecidableEqSum (InsideE X F C) (Foot X F C) (Classical.decEq _) (Classical.decEq _)

variable (TD : TreeData (frame X F C).inside) (anchor : Foot X F C)

abbrev Leg := {l : Foot X F C // l≠anchor}

abbrev FC := TD.Free anchor
abbrev Ret := TD.returnLeg (frame X F C) anchor
abbrev Allowed := TD.allowed (frame X F C) anchor

def physicalInc : FC X F C TD anchor ↪ E :=
  (TD.inc anchor).trans (coordinateEmbed X F C)

def treeMap : InsideE X F C ↪ E :=
  Function.Embedding.inl.trans (coordinateEmbed X F C)

theorem mem_physical_map (S : Finset (TraceCoord X F C)) (i : TraceCoord X F C) :
    coordinateEmbed X F C i ∈ S.map (coordinateEmbed X F C) ↔ i∈S := by
  constructor
  · intro hm
    obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hm
    exact (coordinateEmbed X F C).injective h ▸ hj
  · intro hm
    exact Finset.mem_map.mpr ⟨i,hm,rfl⟩

omit [LinearOrder V] in
theorem same_label_iff (l : Leg X F C anchor) :
    (((frame X F C).foot l.val).2 = ((frame X F C).foot anchor).2) ↔
      l.val.label.val = anchor.label.val :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

omit [LinearOrder V] in
theorem return_iff (l : Leg X F C anchor) :
    (Sum.inr l : FC X F C TD anchor) ∈ Ret X F C TD anchor ↔
      l.val.label.val = anchor.label.val :=
  same_label_iff X F C anchor l

omit [LinearOrder V] in
theorem tree_nonreturn (e : {e : InsideE X F C // e∉TD.edges}) :
    (Sum.inl e : FC X F C TD anchor) ∉ Ret X F C TD anchor := fun h => h

theorem outgoing_analytic (l : Leg X F C anchor) (h : l.val.label.val≠anchor.label.val) :
    indicator (TD.generator (frame X F C) anchor (.inr l)) ∈ CleanTrace (frame X F C) :=
  TD.generator_clean_of_outgoing (frame X F C) anchor l
    (fun he => h ((same_label_iff X F C anchor l).mp he))

omit [Fintype V] [LinearOrder V] in
theorem indicator_injective {S T : Finset (TraceCoord X F C)}
    (d₀ d₁ : DecidableEq (TraceCoord X F C))
    (h : @indicator _ d₀ S = @indicator _ d₁ T) : S=T := by
  ext e
  have he := congrFun h e
  by_cases hs : e∈S <;> by_cases ht : e∈T <;> simp [indicator,hs,ht] at he ⊢

theorem clean_set_realize (chord : E → Prop) (S : Finset (TraceCoord X F C))
    (h : indicator S∈CleanTrace (frame X F C)) :
    ∃ (s t : LabelV X F C) (P : G.Path s.val t.val),
      P.edges=S.map (coordinateEmbed X F C) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x := by
  obtain ⟨s,t,P,S',he,hP,hF,hI⟩ := cleanTrace_realization X F C chord h
  have hh := indicator_injective X F C _ _ he
  exact ⟨s,t,P,hh.symm ▸ hP,hF,hI⟩

theorem generator_physical (l : Leg X F C anchor) :
    (TD.generator (frame X F C) anchor (.inr l)).map (coordinateEmbed X F C) =
      (TD.chain ((frame X F C).foot l.val).1 ((frame X F C).foot anchor).1).map (treeMap X F C) ∪
        {anchor.edge.val,l.val.edge.val} := by
  unfold TreeData.generator
  rw [Finset.map_union,Finset.map_map,Finset.map_insert,Finset.map_singleton]
  rfl

theorem free_at_generator (l : Leg X F C anchor) (i : FC X F C TD anchor) :
    physicalInc X F C TD anchor i ∈
      (TD.generator (frame X F C) anchor (.inr l)).map (coordinateEmbed X F C) ↔ i=.inr l := by
  change coordinateEmbed X F C (TD.inc anchor i) ∈
       (TD.generator (frame X F C) anchor (.inr l)).map (coordinateEmbed X F C) ↔ _
  rw [mem_physical_map,TD.generator_mem_free]

omit [Fintype V] [LinearOrder V] in
private theorem on_core_visited_is_terminal {s t x : V}
    (P : G.Path s t) (hI : ∀ x, P.Interior x → BelongsTo X F C x)
    (hx : OnCore X x) (hP : ∃ i, P.vertex i=x) : x=s ∨ x=t := by
  obtain ⟨i,hi⟩ := hP
  rcases P.ends_or_interior i with rfl|rfl|hm
  · exact .inl (hi.symm.trans P.first)
  · exact .inr (hi.symm.trans P.last)
  · exact False.elim (no_core_in_component X F C hx (hI x (hi ▸ hm)))

/-- The selected support is exactly the two named feet plus the tree
path between their inner ends, including the case of coincident ends. -/
theorem native_path (chord : E → Prop) (l : Leg X F C anchor)
    (h : l.val.label.val≠anchor.label.val) :
    ∃ P : G.Path anchor.label.val l.val.label.val,
      P.edges=(TD.generator (frame X F C) anchor (.inr l)).map (coordinateEmbed X F C) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x := by
  obtain ⟨s,t,P,hS,hF,hI⟩ := clean_set_realize X F C chord _
    (outgoing_analytic X F C TD anchor l h)
  have he : anchor.edge.val∈P.edges := by rw [hS,generator_physical]; simp
  have hf : l.val.edge.val∈P.edges := by rw [hS,generator_physical]; simp
  have hs := on_core_visited_is_terminal X F C P hI anchor.label.property
    (P.incident_vertex he anchor.joins.incident_right)
  have ht := on_core_visited_is_terminal X F C P hI l.val.label.property
    (P.incident_vertex hf l.val.joins.incident_right)
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · exact (h (ht.trans hs.symm)).elim
  · exact ⟨P.relabelEnds hs.symm ht.symm,hS,hF,hI⟩
  · exact ⟨P.reverse.relabelEnds hs.symm ht.symm,by simpa using hS,
      by simpa using hF,fun x hx=>hI x ((P.reverse_interior x).mp hx)⟩
  · exact (h (ht.trans hs.symm)).elim


def physicalSet (p : TreeData.CleanSets (frame X F C)) : Finset E :=
  p.val.map (coordinateEmbed X F C)

theorem physicalSet_injective : Function.Injective (physicalSet X F C) := by
  intro p q hh
  apply Subtype.ext
  ext i
  rw [← mem_physical_map X F C p.val i,← mem_physical_map X F C q.val i]
  change Finset.map (coordinateEmbed X F C) p.val = Finset.map (coordinateEmbed X F C) q.val at hh
  rw [hh]

abbrev Outgoing := {l : Leg X F C anchor // l.val.label.val≠anchor.label.val}

def outgoingSet (l : Outgoing X F C anchor) : TreeData.CleanSets (frame X F C) :=
  ⟨TD.generator (frame X F C) anchor (.inr l.val),outgoing_analytic X F C TD anchor l.val l.property⟩

theorem outgoing_physical_free (l : Outgoing X F C anchor) (i : FC X F C TD anchor) :
    physicalInc X F C TD anchor i ∈ physicalSet X F C (outgoingSet X F C TD anchor l) ↔ i=.inr l.val :=
  free_at_generator X F C TD anchor l.val i

theorem outgoing_only_its_part (chord : E → Prop) (l : Outgoing X F C anchor) :
    physicalSet X F C (outgoingSet X F C TD anchor l) ⊆ pieceEdges X F chord (.outside C) := by
  obtain ⟨P,hP,hF,_⟩ := native_path X F C TD anchor chord l.val l.property
  change (TD.generator (frame X F C) anchor (.inr l.val)).map (coordinateEmbed X F C) ⊆ _
  exact hP ▸ hF

theorem outgoing_disjoint_parts (chord : E → Prop) {o : PieceId X F} (hn : o≠.outside C)
    (l : Outgoing X F C anchor) :
    Disjoint (physicalSet X F C (outgoingSet X F C TD anchor l)) (pieceEdges X F chord o) :=
  (pairwise_pieceEdges X F chord hn.symm).mono_left (outgoing_only_its_part X F C TD anchor chord l)

theorem outgoing_disjoint_core (chord : E → Prop) (l : Outgoing X F C anchor) :
    Disjoint (physicalSet X F C (outgoingSet X F C TD anchor l)) X.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hX
  obtain ⟨hF,ho⟩ := (mem_piece X F chord (.outside C) e).mp
    (outgoing_only_its_part X F C TD anchor chord l he)
  have hc := (own_core_iff X F chord ⟨e,hF⟩).mpr hX
  have hh : (PieceId.outside C : PieceId X F) = .core := ho.symm.trans hc
  cases hh

section QueryRows
variable [LinearOrder (FC X F C TD anchor)]

abbrev Query := PortCoordinates.Query (Ret X F C TD anchor) (Allowed X F C TD anchor)

def outgoingDiag (l : Outgoing X F C anchor) :
    {i : FC X F C TD anchor // i∉Ret X F C TD anchor} :=
  ⟨.inr l.val,fun h => l.property ((return_iff X F C TD anchor l.val).mp h)⟩

def outgoingQuery (l : Outgoing X F C anchor) : Query X F C TD anchor := .inl (outgoingDiag X F C TD anchor l)

omit [LinearOrder V] in
theorem outgoingQuery_inj : Function.Injective (outgoingQuery X F C TD anchor) := by
  intro l m h
  apply Subtype.ext
  exact Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj h))

theorem query_support_exact (l : Outgoing X F C anchor) :
    (outgoingQuery X F C TD anchor l).support.map (physicalInc X F C TD anchor)={l.val.val.edge.val} := by
  ext e
  rw [Finset.mem_map,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,he⟩
    have hh : i=.inr l.val := by
      simpa [PortCoordinates.Query.support,PortCoordinates.Query.pos,outgoingQuery,outgoingDiag] using hi
    rw [hh] at he
    exact he.symm
  · rintro rfl
    refine ⟨.inr l.val,?_,rfl⟩
    simp [PortCoordinates.Query.support,PortCoordinates.Query.pos,outgoingQuery,outgoingDiag]

private theorem physical_row_single (S : Finset E)
    (d : {i : FC X F C TD anchor // i∉Ret X F C TD anchor})
    (h : ∀ i, physicalInc X F C TD anchor i∈S ↔ i=d.val) :
    PortCoordinates.row (physicalInc X F C TD anchor) S =
      Pi.single (Sum.inl d : Query X F C TD anchor) (1 : ZMod 2) := by
  have H := PortCoordinates.row_single (K := ZMod 2) (allowed := Allowed X F C TD anchor)
    (physicalInc X F C TD anchor) S d h
  funext q
  rw [congrFun H q]
  by_cases hn : q = Sum.inl d <;> simp [hn]

theorem outgoing_row (l : Outgoing X F C anchor) :
    PortCoordinates.row (physicalInc X F C TD anchor)
        (physicalSet X F C (outgoingSet X F C TD anchor l)) =
      Pi.single (outgoingQuery X F C TD anchor l) (1 : ZMod 2) :=
  physical_row_single X F C TD anchor _ (outgoingDiag X F C TD anchor l)
    (outgoing_physical_free X F C TD anchor l)

def reserved : Set (Query X F C TD anchor) := Set.range (outgoingQuery X F C TD anchor)

def chosenOutgoing (q : reserved X F C TD anchor) : Outgoing X F C anchor :=
  q.property.choose

def fixed (q : reserved X F C TD anchor) : TreeData.CleanSets (frame X F C) :=
  outgoingSet X F C TD anchor (chosenOutgoing X F C TD anchor q)

theorem fixed_matches (q : reserved X F C TD anchor) :
    ∃ d : {i : FC X F C TD anchor // i∉Ret X F C TD anchor}, q.val = Sum.inl d ∧
      ∀ i, physicalInc X F C TD anchor i ∈
        physicalSet X F C (fixed X F C TD anchor q) ↔ i=d.val := by
  refine ⟨outgoingDiag X F C TD anchor (chosenOutgoing X F C TD anchor q),
    q.property.choose_spec.symm,?_⟩
  exact outgoing_physical_free X F C TD anchor _

theorem fixed_unit (q : reserved X F C TD anchor) :
    PortCoordinates.row (physicalInc X F C TD anchor)
        (physicalSet X F C (fixed X F C TD anchor q)) = Pi.single q.val (1 : ZMod 2) := by
  obtain ⟨d,hd,h⟩ := fixed_matches X F C TD anchor q
  exact hd.symm ▸ physical_row_single X F C TD anchor _ d h

theorem fixed_need_singleton (q : reserved X F C TD anchor) :
    ∃ e : E, q.val.support.map (physicalInc X F C TD anchor)={e} := by
  refine ⟨(chosenOutgoing X F C TD anchor q).val.val.edge.val,?_⟩
  have hh : outgoingQuery X F C TD anchor (chosenOutgoing X F C TD anchor q)=q.val := q.property.choose_spec
  rw [← hh]
  exact query_support_exact X F C TD anchor _

theorem fixed_native (chord : E → Prop) (q : reserved X F C TD anchor) :
    ∃ P : G.Path anchor.label.val (chosenOutgoing X F C TD anchor q).val.val.label.val,
      P.edges=physicalSet X F C (fixed X F C TD anchor q) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x :=
  native_path X F C TD anchor chord (chosenOutgoing X F C TD anchor q).val
    (chosenOutgoing X F C TD anchor q).property



end QueryRows

end
end Kuratowski.CoreBridges.Omega.Protected

