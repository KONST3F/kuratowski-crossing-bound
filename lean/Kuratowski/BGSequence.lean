import Kuratowski.BGTripodGlue

namespace Kuratowski.UnitRouting.Stage

universe u v p
open Split
variable {V : Type u} {E : Type v}
variable {G : Graph V E} {R U₀ : Finset V} {fixed : Finset E}

def ThreeConnectedOnDeletion {V : Type _} {E : Type _} (G : Graph V E) : Prop :=
  ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b

/-- A relative BG stage. The fixed edges may in particular be the exact
terminal-clique edges; old prototype terminal positions are carried explicitly. -/
structure BGStage (G : Graph V E) (R U₀ : Finset V) (fixed : Finset E) where
  Node : Type p
  Edge : Type p
  nodeFinite : Fintype Node
  edgeFinite : Fintype Edge
  graph : Graph Node Edge
  embed : Subdivision graph G
  simple : graph.IsSimple
  size : 4 ≤ @Fintype.card Node nodeFinite
  connected : ThreeConnectedOnDeletion graph
  terminals : ∀ v∈R, ∃ a : Node, embed.branch a=v
  has_interior : ∃ a : Node, embed.branch a∈U₀
  unit_protected : ∀ e∈fixed, ∃ j : Edge, (embed.wire j).edges = {e}

noncomputable def BGStage.support (A : BGStage.{u,v,p} G R U₀ fixed) : Finset E :=
  @Subdivision.edges _ _ _ _ _ _ A.edgeFinite A.embed

theorem wire_card {G : Graph V E} {a b : V} (P : G.Path a b) :
    P.edges.card=P.length := by simp [Graph.Path.edges]

noncomputable def BGStage.ear (A : BGStage.{u,v,p} G R U₀ fixed)
    {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) : BGStage.{u,v,p} G R U₀ fixed := by
  classical
  letI := A.nodeFinite
  letI := A.edgeFinite
  have hsize : 4 ≤ Fintype.card (PrototypeVertex A.Node S) := by
    rw [Fintype.card_sum]
    exact A.size.trans (Nat.le_add_right _ _)
  let T := earSubdivision I Q
  refine ⟨PrototypeVertex A.Node S,PrototypeEdge S,inferInstance,inferInstance,
    prototype A.graph S K,T,prototype_isSimple K A.simple,hsize,
    prototype_deletion_connectivity K A.simple A.size A.connected,?_,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha⟩ := A.terminals v hv
    exact ⟨.inl a,(ear_keep_old_node I Q a).trans ha⟩
  · obtain ⟨a,ha⟩ := A.has_interior
    exact ⟨.inl a,ha⟩
  · intro e he
    obtain ⟨j,hj⟩ := A.unit_protected e he
    have hlen : (A.embed.wire j).length=1 := by rw [←wire_card,hj]; simp
    have hs : j∉S := unit_wire_not_split A.embed I j hlen
    exact ⟨OldEdge S j hs,(ear_keep_branch I Q j hs).trans hj⟩

noncomputable def BGStage.tripod (A : BGStage.{u,v,p} G R U₀ fixed)
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb) : BGStage.{u,v,p} G R U₀ fixed := by
  classical
  letI := A.nodeFinite
  letI := A.edgeFinite
  have hsize : 4 ≤ Fintype.card (A.Node ⊕ Unit) := by
    rw [Fintype.card_sum]
    exact A.size.trans (Nat.le_add_right _ _)
  let Q := tripodSubdivision A.embed nb T
  refine ⟨A.Node ⊕ Unit,A.Edge ⊕ Fin 3,inferInstance,inferInstance,
    tripodPrototype A.graph nb,Q,tripodPrototype_isSimple A.graph nb A.simple,hsize,
    tripodPrototype_deletion_connectivity A.graph nb A.connected,?_,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha⟩ := A.terminals v hv
    exact ⟨.inl a,ha⟩
  · obtain ⟨a,ha⟩ := A.has_interior
    exact ⟨.inl a,ha⟩
  · intro e he
    obtain ⟨j,hj⟩ := A.unit_protected e he
    exact ⟨.inl j,(tripod_keep_branch A.embed nb T j).trans hj⟩

noncomputable def BGStage.insert (A : BGStage.{u,v,p} G R U₀ fixed) (hG : G.IsSimple)
    (hUnit : ∀ j, (A.embed.wire j).length=1) {a b : A.Node} {e : E}
    (he : e∉A.support) (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
    BGStage.{u,v,p} G R U₀ fixed := by
  classical
  letI := A.nodeFinite
  letI := A.edgeFinite
  have he' : e∉A.embed.edges := he
  have hsafe := omitted_unit_wire_not_parallel A.embed hG hUnit he' hab
  have hne := hsafe.1
  have hfresh := hsafe.2
  let p := oneWire (fun hh => hne (A.embed.branch.injective hh)) hab
  have hI : ∀ v, p.Interior v → ¬subdividedUses A.embed v :=
    fun v hv => False.elim (oneWire_interior_empty _ _ v hv)
  have heD : ∀ j, Disjoint p.edges (A.embed.wire j).edges := by
    intro j
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hh := oneWire_edge _ _ hf
    exact he' ((Subdivision.mem_edges A.embed e).mpr ⟨j,hh ▸ hg⟩)
  let Q := insertOldWire A.embed p hI heD
  refine ⟨A.Node,Option A.Edge,A.nodeFinite,inferInstance,A.graph.addVirtual a b,Q,
    simple_add_fresh_old_edge A.simple hne hfresh,A.size,
    deletion_connectivity_add_old_edge a b A.connected,?_,?_,?_⟩
  · exact A.terminals
  · exact A.has_interior
  · intro f hf
    obtain ⟨j,hj⟩ := A.unit_protected f hf
    exact ⟨some j,(insert_old_keep_branch A.embed p hI heD j).trans hj⟩

theorem BGStage.ear_strict_support (A : BGStage.{u,v,p} G R U₀ fixed)
    {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) : A.support ⊂ (A.ear I K Q).support := by
  classical
  let _ := A.edgeFinite
  exact ear_strict I Q

theorem BGStage.tripod_strict_support (A : BGStage.{u,v,p} G R U₀ fixed)
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb) :
    A.support ⊂ (A.tripod nb T).support := by
  classical
  let _ := A.edgeFinite
  exact tripod_strict A.embed nb T

theorem BGStage.insert_strict_support (A : BGStage.{u,v,p} G R U₀ fixed)
    (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support)
    (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
    A.support ⊂ (A.insert hG hUnit he hab).support := by
  classical
  let _ := A.edgeFinite
  have he' : e∉A.embed.edges := he
  have hne := (omitted_unit_wire_not_parallel A.embed hG hUnit he' hab).1
  let p := oneWire (fun hh => hne (A.embed.branch.injective hh)) hab
  have hI : ∀ v, p.Interior v → ¬subdividedUses A.embed v :=
    fun v hv => False.elim (oneWire_interior_empty _ _ v hv)
  have heD : ∀ j, Disjoint p.edges (A.embed.wire j).edges := by
    intro j
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hh := oneWire_edge _ _ hf
    exact he' ((Subdivision.mem_edges A.embed e).mpr ⟨j,hh ▸ hg⟩)
  exact insert_old_strict A.embed p hI heD

inductive BGStep : BGStage.{u,v,p} G R U₀ fixed →
    BGStage.{u,v,p} G R U₀ fixed → Prop
  | ear (A) {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
      (Q : EarAttach I K) : BGStep A (A.ear I K Q)
  | tripod (A) (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb)
      (attached_interior : ∃ i, A.embed.branch (nb i)∈U₀) : BGStep A (A.tripod nb T)
  | insert (A) (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
      {a b : A.Node} {e : E} (he : e∉A.support)
      (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
      BGStep A (A.insert hG hUnit he hab)

theorem BGStep.strict_support {A B : BGStage.{u,v,p} G R U₀ fixed} (h : BGStep A B) :
    A.support ⊂ B.support := by
  cases h with
  | ear I K Q => exact BGStage.ear_strict_support _ I K Q
  | tripod nb T h => exact BGStage.tripod_strict_support _ nb T
  | insert hG hUnit he hab => exact BGStage.insert_strict_support _ hG hUnit he hab

#print axioms BGStage.ear
#print axioms BGStage.tripod
#print axioms BGStep.strict_support

theorem BGStage.grow [Fintype V] [DecidableEq V] (A : BGStage.{u,v,p} G R U₀ fixed)
    (hG : G.IsSimple) (hc : ThreeConnectedOnDeletion G)
    (cover : ∀ v, v∈R ∨ v∈U₀) (hU : InteriorConnected G U₀)
    (hproper : ∃ e : E, e∉A.support) :
    ∃ B : BGStage.{u,v,p} G R U₀ fixed, BGStep A B := by
  classical
  let _ := A.nodeFinite
  let _ := A.edgeFinite
  by_cases hlong : ∃ j, 1<(A.embed.wire j).length
  · obtain ⟨j,hj⟩ := hlong
    obtain ⟨S,I,K,T,_⟩ := long_wire_extension A.embed j hj A.size hc
    exact ⟨A.ear I K T,.ear A I K T⟩
  have hUnit (j : A.Edge) : (A.embed.wire j).length=1 := by
    have hn : ¬1<(A.embed.wire j).length := fun h => hlong ⟨j,h⟩
    have hp := (A.embed.wire j).positive
    omega
  have hcard : 3≤(oldVertices A.embed).card := by
    have hsub : (Finset.univ : Finset A.Node).map A.embed.branch ⊆ oldVertices A.embed := by
      intro v hv
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
      exact (mem_oldVertices _ _).mpr (Or.inl ⟨a,rfl⟩)
    have h := Finset.card_le_card hsub
    rw [Finset.card_map,Finset.card_univ] at h
    have hn := A.size
    omega
  have hout (v : V) (hv : v∉oldVertices A.embed) : v∈U₀ := by
    rcases cover v with h | h
    · obtain ⟨a,ha⟩ := A.terminals v h
      exact False.elim (hv ((mem_oldVertices _ _).mpr (Or.inl ⟨a,ha⟩)))
    · exact h
  have hold : ∃ a∈oldVertices A.embed, a∈U₀ := by
    obtain ⟨a,ha⟩ := A.has_interior
    exact ⟨_,(mem_oldVertices _ _).mpr (Or.inl ⟨a,rfl⟩),ha⟩
  rcases omitted_edge_or_attached_tripod G A.support hcard (Or.inr hproper) hout hold hU hc with
      ⟨e,he,h₀,h₁⟩ | ⟨x,hx,a,ha,b,hb,c,hc',haU,⟨T⟩⟩
  · obtain ⟨a,ha⟩ := old_is_branch_of_unit A.embed hUnit h₀
    obtain ⟨b,hb⟩ := old_is_branch_of_unit A.embed hUnit h₁
    have h : G.Joins e (A.embed.branch a) (A.embed.branch b) :=
      Or.inl (Prod.ext ha.symm hb.symm)
    exact ⟨A.insert hG hUnit he h,.insert A hG hUnit he h⟩
  · obtain ⟨nb,Q,_,ha',_,_⟩ := actual_tripod_extension A.embed hUnit ha hb hc' T
    exact ⟨A.tripod nb Q,.tripod A nb Q ⟨0,ha'.symm ▸ haU⟩⟩

/-- A finite derivation from the seed, remembering the actual form of every stage. -/
inductive BGRun (A : BGStage.{u,v,p} G R U₀ fixed) :
    BGStage.{u,v,p} G R U₀ fixed → Prop
  | start : BGRun A A
  | next {B C} : BGRun A B → BGStep B C → BGRun A C

theorem BGStage.spanning_edges [Fintype V] [Fintype E] [DecidableEq V]
    (seed : BGStage.{u,v,p} G R U₀ fixed)
    (hG : G.IsSimple) (hc : ThreeConnectedOnDeletion G)
    (cover : ∀ v, v∈R ∨ v∈U₀) (hU : InteriorConnected G U₀) :
    ∃ B, BGRun seed B ∧ B.support=Finset.univ := by
  classical
  let N := Fintype.card E
  let Good n := ∃ B : BGStage.{u,v,p} G R U₀ fixed,
    BGRun seed B ∧ N-B.support.card=n
  have hex : ∃ n, Good n := ⟨N-seed.support.card,seed,.start,rfl⟩
  obtain ⟨B,hB,hmin⟩ := Nat.find_spec hex
  refine ⟨B,hB,?_⟩
  by_contra hb
  have hproper : ∃ e, e∉B.support := by
    by_contra hh
    apply hb
    ext e
    simpa using show e∈B.support from by by_contra hn; exact hh ⟨e,hn⟩
  obtain ⟨C,hBC⟩ := B.grow hG hc cover hU hproper
  have hstrict := Finset.card_lt_card hBC.strict_support
  have hbound : C.support.card≤N := Finset.card_le_univ _
  have hC : Good (N-C.support.card) := ⟨C,.next hB hBC,rfl⟩
  have hh := Nat.find_min' hex hC
  omega

theorem BGStage.used_vertices_of_full_support [Fintype V] [Fintype E] [DecidableEq V]
    (A : BGStage.{u,v,p} G R U₀ fixed) (hc : ThreeConnectedOnDeletion G)
    (hfull : A.support=Finset.univ) : ∀ v : V, subdividedUses A.embed v := by
  classical
  let _ := A.nodeFinite
  let _ := A.edgeFinite
  have hsize : 4≤Fintype.card V := A.size.trans (Fintype.card_le_of_injective _ A.embed.branch.injective)
  intro v
  have hOther : ∃ w : V, w≠v := by
    by_contra h
    have hsub : (Finset.univ : Finset V)⊆{v} := by
      intro w _
      exact Finset.mem_singleton.mpr (by by_contra h'; exact h ⟨w,h'⟩)
    have hh := Finset.card_le_card hsub
    rw [Finset.card_univ,Finset.card_singleton] at hh
    omega
  obtain ⟨w,hw⟩ := hOther
  rcases hc ∅ (by simp) v w (by simp) (by simp) with h | ⟨P,_⟩
  · exact False.elim (hw h.1.symm)
  obtain ⟨e,_,hInc⟩ := P.initial_incident
  have he : e∈A.embed.edges := by
    change e∈A.support
    rw [hfull]
    exact Finset.mem_univ e
  exact incident_to_support_is_used A.embed he hInc

theorem BGStage.spanning [Fintype V] [Fintype E] [DecidableEq V]
    (seed : BGStage.{u,v,p} G R U₀ fixed)
    (hG : G.IsSimple) (hc : ThreeConnectedOnDeletion G)
    (cover : ∀ v, v∈R ∨ v∈U₀) (hU : InteriorConnected G U₀) :
    ∃ B, BGRun seed B ∧ B.support=Finset.univ ∧ ∀ v, subdividedUses B.embed v := by
  obtain ⟨B,hB,hfull⟩ := seed.spanning_edges hG hc cover hU
  exact ⟨B,hB,hfull,B.used_vertices_of_full_support hc hfull⟩

#print axioms BGStage.grow
#print axioms BGStage.spanning

end Kuratowski.UnitRouting.Stage
