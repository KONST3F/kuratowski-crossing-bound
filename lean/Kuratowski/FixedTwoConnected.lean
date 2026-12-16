import Kuratowski.FootProjection

namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {s t : V}

def addVirtualPath (P : G.Path s t) (x y : V) : (G.addVirtual x y).Path s t where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := P.edge.trans ⟨some,Option.some_injective _⟩
  first := P.first
  last := P.last
  adjacent := fun i => P.adjacent i

@[simp] theorem addVirtualPath_noVirtual (P : G.Path s t) (x y : V) :
    none∉(P.addVirtualPath x y).edges := by
  intro hm
  obtain ⟨i,hi⟩ := ((P.addVirtualPath x y).mem_edges none).mp hm
  change some (P.edge i)=none at hi
  contradiction

@[simp] theorem addVirtualPath_edge (P : G.Path s t) (x y : V) (e : E) :
    some e∈(P.addVirtualPath x y).edges ↔ e∈P.edges := by
  simp only [mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,Option.some.inj hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg some hi⟩

end
end Kuratowski.Graph.Path

namespace Kuratowski.Graph.OpenEar
open scoped Classical
open BinaryCycles
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

theorem loopless_addVirtual (hG : G.Loopless) {a b : V} (hab : a≠b) :
    (G.addVirtual a b).Loopless := by
  intro e
  cases e with
  | none => exact hab
  | some e => exact hG e

theorem vertexConnection_addVirtual (h : VertexConnection G) (a b : V) :
    VertexConnection (G.addVirtual a b) := by
  constructor
  · intro x y hxy
    obtain ⟨P⟩ := h.hasPath x y hxy
    exact ⟨P.addVirtualPath a b⟩
  · intro c x y hxy hxc hyc
    obtain ⟨P,hP⟩ := h.avoiding c x y hxy hxc hyc
    exact ⟨P.addVirtualPath a b,hP⟩

/-- In a two-connected finite graph, any two distinct vertices have a simple
path through a fixed native non-bridge edge, witnessed here by one alternate
path between the two ends of the edge. -/
theorem through_edge_between [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (hG : G.Loopless) (hV : VertexConnection G) (f : E)
    (Q : G.Path (G.ends f).1 (G.ends f).2) (hfQ : f∉Q.edges)
    (a b : V) (hab : a≠b) : ∃ P : G.Path a b, f∈P.edges := by
  let H := G.addVirtual a b
  let v : Option E := none
  let r : Option E := some f
  obtain ⟨P⟩ := hV.hasPath a b hab
  have Hspan := cycles_of_vertexConnection (G:=H) v (loopless_addVirtual hG hab)
    (vertexConnection_addVirtual hV a b) (P.addVirtualPath a b) (P.addVirtualPath_noVirtual a b)
  let Qt := Q.addVirtualPath a b
  have hfQt : r∉Qt.edges :=
    fun h => hfQ ((Q.addVirtualPath_edge a b f).mp h)
  let z : Option E → F₂ := indicator (insert r Qt.edges)
  have hz : z∈cycle H := cycle_close (e:=r) Qt hfQt
  have hzval : z r=1 := by simp [z,indicator]
  let L : (Option E → F₂) →ₗ[F₂] F₂ := LinearMap.proj r
  by_contra hn
  have hzero : fixedEdgeCycles H v ≤ LinearMap.ker L := by
    unfold fixedEdgeCycles
    apply Submodule.span_le.mpr
    rintro _ ⟨P₀,hP₀,rfl⟩
    have hrP : r∉P₀.edges := by
      intro hr
      have hh : f∈(P₀.dropVirtual hP₀).edges := by
        rw [Path.dropVirtual_edges,Kuratowski.mem_realPart]
        exact hr
      exact hn ⟨P₀.dropVirtual hP₀,hh⟩
    have hrV : r≠v := by simp [r,v]
    change indicator (insert v P₀.edges) r=0
    simp [indicator,hrV,hrP]
  have h := hzero (Hspan.symm ▸ hz)
  change z r=0 at h
  exact one_ne_zero (hzval.symm.trans h)

end
end Kuratowski.Graph.OpenEar

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

def nativeLeg (i : F) : (full D).Path (.inr (D.foot i).2) (.inl (D.foot i).1) :=
  (anchorLeg D i).toPath (by simp)

theorem nativeLeg_one (i : F) : (nativeLeg D i).length=1 := rfl

theorem nativeLeg_edges (i : F) :
    (nativeLeg D i).edges = {(.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))} := by
  unfold nativeLeg
  rw [Graph.Ramp.path_edges]
  exact Graph.Ramp.one_support _ _ _

private theorem visits_short {V Z : Type*} {G : Graph V Z} {s t : V} (P : G.Path s t)
    (h : P.length=1) {x : V} (hx : P.Visits x) : x=s ∨ x=t := by
  rcases P.visits_cases hx with hh|hh|⟨j,hj₀,hj₁,_⟩
  · exact Or.inl hh
  · exact Or.inr hh
  · have hj := j.isLt
    have hh₀ : j.val≠0 := fun h => hj₀ (Fin.ext h)
    have hh₁ : j.val≠P.length := fun h => hj₁ (Fin.ext h)
    omega

private theorem not_interior_short {V Z : Type*} {G : Graph V Z} {s t : V} (P : G.Path s t)
    (h : P.length=1) {x : V} (hx : P.Interior x) : False := by
  rcases visits_short P h (P.visits_of_interior hx) with he|he
  · exact P.interior_ne_start hx he
  · exact P.interior_ne_end hx he

theorem externalize_inside_path (i j : F) (hn : (D.foot i).2 ≠ (D.foot j).2)
    (P : D.inside.Path (D.foot i).1 (D.foot j).1) :
    ∃ Q : (full D).Path (.inr (D.foot i).2) (.inr (D.foot j).2),
      (∀ x,Q.Interior x → ∃ u,x=.inl u) ∧
      Q.edges = ({(.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))} ∪
        P.edges.map Function.Embedding.inl) ∪ {(.inr (.inl j) : FullEdge (C:=C) (E:=E) (F:=F))} := by
  let A := nativeLeg D i
  let B := insideFullPath D P
  let C₀ := (nativeLeg D j).reverse
  have bInside (x : U ⊕ C) (h : B.Visits x) : ∃ u, x=.inl u := by
    obtain ⟨k,hk⟩ := h
    exact ⟨P.vertex k,hk.symm⟩
  have aclean : ∀ x, A.Visits x → B.Visits x → x=.inl (D.foot i).1 := by
    intro x ha hb
    rcases visits_short A (nativeLeg_one D i) ha with rfl|rfl
    · obtain ⟨u,hu⟩ := bInside _ hb
      contradiction
    · rfl
  let S := A.appendDisjoint B (Graph.Path.onlyJoin_of_common _ _ aclean)
    (Graph.Path.disjoint_edges_of_common _ _ _ aclean)
  have cclean : ∀ x, S.Visits x → C₀.Visits x → x=.inl (D.foot j).1 := by
    intro x hs hc
    rcases visits_short (nativeLeg D j) (nativeLeg_one D j)
        (((nativeLeg D j).reverse_visits x).mp hc) with rfl|rfl
    · rcases Graph.Path.append_visits _ _ _ _ hs with h|h
      · rcases visits_short A (nativeLeg_one D i) h with h|h
        · exact (hn (Sum.inr.inj h.symm)).elim
        · contradiction
      · obtain ⟨u,hu⟩ := bInside _ h
        contradiction
    · rfl
  let Q := S.appendDisjoint C₀ (Graph.Path.onlyJoin_of_common _ _ cclean)
    (Graph.Path.disjoint_edges_of_common _ _ _ cclean)
  refine ⟨Q,?_,?_⟩
  · intro x hx
    rcases (Graph.Path.appendDisjoint_interior _ _ _ _ _).mp hx with h|h|h
    · rcases (Graph.Path.appendDisjoint_interior _ _ _ _ _).mp h with h|h|h
      · exact (not_interior_short A (nativeLeg_one D i) h).elim
      · exact ⟨_,h⟩
      · exact bInside _ (B.visits_of_interior h)
    · exact ⟨_,h⟩
    · exact (not_interior_short C₀ (nativeLeg_one D j) h).elim
  · unfold Q
    rw [Graph.Path.appendDisjoint_edges]
    unfold S
    rw [Graph.Path.appendDisjoint_edges]
    simp [A,B,C₀,nativeLeg_edges]

/-- Every distinct-label pair of feet at distinct vertices can be routed through a
fixed non-bridge internal edge in a two-connected interior. -/
theorem c3_1_foot_two_connected [DecidableEq U] [de : DecidableEq E] [Fintype U] [Fintype E]
    (hG : D.inside.Loopless) (hc : Graph.OpenEar.VertexConnection D.inside)
    (f : E) (x : U) (hx₁ : x≠(D.inside.ends f).1) (hx₂ : x≠(D.inside.ends f).2)
    (i j : F) (hij : bothDifferent (fun l => (D.foot l).2) (fun l => (D.foot l).1) i j) :
    ∃ z∈InternalTrace D f, footCoordinates z = atom i + atom j := by
  obtain ⟨P,hP⟩ := Graph.OpenEar.root_alternate_of_third f hG hc x hx₁ hx₂
  obtain ⟨R,hR⟩ := Graph.OpenEar.through_edge_between hG hc f P hP
    (D.foot i).1 (D.foot j).1 hij.2
  have hd : de = Classical.decEq E := Subsingleton.elim _ _
  subst de
  obtain ⟨Q,hQ,hEq⟩ := externalize_inside_path D i j hij.1 R
  have hf : (.inl f : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f,hR,rfl⟩))
  have hi : (.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hj : (.inr (.inl j) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact ⟨_,⟨_,_,Q,hQ,hf,rfl⟩,external_foot_projection D i j Q hQ hi hj⟩

theorem neighbors_distinct_endpoint [Fintype C] (conn : FullConnection D)
    (hC : 3 ≤ Fintype.card C) (i : F) (u : U) (hu : u≠(D.foot i).1) :
    ∃ j : F, bothDifferent (fun l => (D.foot l).2) (fun l => (D.foot l).1) i j := by
  let X : Finset (U ⊕ C) := {.inl (D.foot i).1,.inr (D.foot i).2}
  have hX : X.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  have huX : (.inl u : U ⊕ C)∉X := by simp [X,hu]
  obtain ⟨j,Q,hQ,_,hFoot⟩ := clean_exit_after_deleting D conn hC X hX u huX
  have hc : (D.foot j).2≠(D.foot i).2 := by
    intro he
    have hh := hQ (Fin.last Q.length)
    rw [Q.last,he] at hh
    exact hh (by simp [X])
  have hv : (D.foot j).1≠(D.foot i).1 := by
    intro he
    have hi : (full D).Incident (.inr (.inl j)) (.inl (D.foot j).1) := Or.inl rfl
    obtain ⟨k,hk⟩ := Q.incident_vertex hFoot hi
    have hh := hQ k
    rw [hk,he] at hh
    exact hh (by simp [X])
  exact ⟨j,Ne.symm hc,Ne.symm hv⟩

theorem c3_1_two_connected [DecidableEq U] [DecidableEq E] [Fintype U] [Fintype C]
    [Fintype E] [Fintype F] (hG : D.inside.IsSimple) (conn : FullConnection D)
    (hC : 3 ≤ Fintype.card C) (f : E) (hV : Graph.OpenEar.VertexConnection D.inside)
    (x : U) (hx₁ : x≠(D.inside.ends f).1) (hx₂ : x≠(D.inside.ends f).2) :
    Submodule.span F₂ (InternalTrace D f) = cycle (merged D) := by
  obtain ⟨c,_⟩ := some_surviving_label (U:=U) hC ∅ (by simp)
  obtain ⟨base,_,_⟩ := three_labels_used D conn hC x c c
  apply c3_1_span_of_projection D f base id
  · intro l
    by_cases h : (D.inside.ends f).1 = (D.foot l).1
    · exact neighbors_distinct_endpoint D conn hC l (D.inside.ends f).2
        (fun hh => hG.1 f (h.trans hh.symm))
    · exact neighbors_distinct_endpoint D conn hC l (D.inside.ends f).1 h
  · exact three_labels_used D conn hC x
  · exact c3_1_foot_two_connected D hG.1 hV f x hx₁ hx₂
  · exact c3_1_inside_cycles D hG conn hC f hV x hx₁ hx₂

end
end Kuratowski.LabelContraction
#print axioms Kuratowski.Graph.OpenEar.through_edge_between
#print axioms Kuratowski.LabelContraction.externalize_inside_path
#print axioms Kuratowski.LabelContraction.c3_1_foot_two_connected
#print axioms Kuratowski.LabelContraction.c3_1_two_connected

