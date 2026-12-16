import CoreBridges
import NativePathReach

/-! A native Kuratowski base may use available direct physical edges for
every prototype carrier, simultaneously. Branch nodes and all unchanged
carrier paths keep their literal identities. -/
namespace Kuratowski.CoreBridges.Shortcut

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}

private theorem prototype_injective (j l : k.Edge)
    (h : k.graph.Joins j (k.graph.ends l).1 (k.graph.ends l).2) : j=l := by
  cases k
  · rcases j with ⟨⟨a,b⟩,hab⟩
    rcases l with ⟨⟨c,d⟩,hcd⟩
    rcases h with h|h
    · exact Subtype.ext h
    · change (a,b)=(d,c) at h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      subst a b
      exact False.elim (lt_asymm hab hcd)
  · rcases j with ⟨a,b⟩
    rcases l with ⟨c,d⟩
    rcases h with h|h
    · change (Sum.inl a,Sum.inr b)=((Sum.inl c : Fin 3 ⊕ Fin 3),(Sum.inr d : Fin 3 ⊕ Fin 3)) at h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · have h' := congrArg Prod.fst h
      cases h'

private theorem joined_pair {A : Type*} {B : Type*} {J : Graph A B} {e : B}
    {a b c d : A} (h : J.Joins e a b) (h' : J.Joins e c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact .inl (Prod.mk.inj (h.symm.trans h'))
  · exact .inr (Prod.mk.inj (h.symm.trans h'))
  · exact .inr (Prod.mk.inj (h.symm.trans h')).symm
  · exact .inl (Prod.mk.inj (h.symm.trans h')).symm

variable (X : Subdivision k.graph G) (F : Finset E)

abbrev left (j : k.Edge) : V := X.branch (k.graph.ends j).1
abbrev right (j : k.Edge) : V := X.branch (k.graph.ends j).2

def Available (j : k.Edge) : Prop := ∃ e∈F, G.Joins e (left X j) (right X j)

def Normal (Y : Subdivision k.graph G) (F : Finset E) : Prop :=
  ∀ j : k.Edge, ∀ e∈F, G.Joins e (left Y j) (right Y j) → e∈(Y.wire j).edges

private theorem eq_of_same_native_pair {e : E} (j l : k.Edge)
    (h : G.Joins e (left X j) (right X j)) (h' : G.Joins e (left X l) (right X l)) : j=l := by
  apply prototype_injective
  rcases joined_pair h h' with h|h
  · exact .inl (Prod.ext (X.branch.injective h.1) (X.branch.injective h.2))
  · exact .inr (Prod.ext (X.branch.injective h.1) (X.branch.injective h.2))

private theorem original_owner_of_direct {e : E} (j l : k.Edge)
    (he : e ∈ (X.wire l).edges) (hJ : G.Joins e (left X j) (right X j)) : j=l := by
  obtain ⟨i,hi⟩ := (X.wire l).incident_vertex he hJ.incident_left
  obtain ⟨p,hp⟩ := (X.wire l).incident_vertex he hJ.incident_right
  have ha := branch_vertex_at_endpoint X l (k.graph.ends j).1 i hi
  have hb := branch_vertex_at_endpoint X l (k.graph.ends j).2 p hp
  have hn : (k.graph.ends j).1 ≠ (k.graph.ends j).2 :=
    fun h => (X.wire j).endpoints_ne (congrArg X.branch h)
  apply prototype_injective
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact .inl (Prod.ext ha hb)
  · exact .inr (Prod.ext ha hb)
  · exact (hn (ha.trans hb.symm)).elim

private theorem one_edges {a b : V} {e : E} (hn : a≠b) (h : G.Joins e a b) :
    (Graph.onePath hn h).edges={e} := by
  ext f
  rw [Graph.Path.mem_edges,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩
    rfl
  · rintro rfl
    exact ⟨(show Fin (Graph.onePath hn h).length from (0 : Fin 1)),rfl⟩

private theorem one_has_no_interior {a b : V} {e : E} (hn : a≠b) (h : G.Joins e a b)
    (x : V) : ¬ (Graph.onePath hn h).Interior x := by
  rintro ⟨i,h₁,h₂,_⟩
  change Fin 2 at i
  have hh : i=0 ∨ i=1 := (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i
  rcases hh with w|w
  · exact h₁ w
  · exact h₂ w

private theorem same_ends_unique (hG : G.IsSimple) {e f : E} {a b : V}
    (h : G.Joins e a b) (h' : G.Joins f a b) : e=f := by
  apply hG.2
  rcases h' with h'|h'
  · rw [h']
    exact h
  · rw [h']
    exact h.symm

def wire (j : k.Edge) : G.Path (left X j) (right X j) :=
  if h : Available X F j then Graph.onePath (X.wire j).endpoints_ne h.choose_spec.2
  else X.wire j

theorem wire_of_absent {j : k.Edge} (h : ¬ Available X F j) :
    wire X F j = X.wire j := by rw [wire,dite_eq_right h]

private theorem onePath_agrees {a b : V} (hn : a≠b) {e f : E}
    (h : G.Joins e a b) (h' : G.Joins f a b) (he : e=f) :
    Graph.onePath hn h = Graph.onePath hn h' := by
  subst f
  rfl

theorem wire_of_available (hG : G.IsSimple) {j : k.Edge} {e : E}
    (he : e∈F) (hJ : G.Joins e (left X j) (right X j)) :
    wire X F j = Graph.onePath (X.wire j).endpoints_ne hJ := by
  let h : Available X F j := ⟨e,he,hJ⟩
  rw [wire,dite_eq_left h]
  exact onePath_agrees _ _ _ (same_ends_unique hG h.choose_spec.2 hJ)

theorem wire_exact {j : k.Edge} {e : E} (hG : G.IsSimple) (he : e∈F)
    (hJ : G.Joins e (left X j) (right X j)) : (wire X F j).edges={e} := by
  rw [wire_of_available X F hG he hJ,one_edges]

theorem wire_restrict {j : k.Edge} {x : V} (h : (wire X F j).Interior x) :
    (X.wire j).Interior x := by
  by_cases ha : Available X F j
  · rw [wire,dite_eq_left ha] at h
    exact (one_has_no_interior _ _ _ h).elim
  · rwa [wire_of_absent X F ha] at h

theorem wire_subset {j : k.Edge} (hF : X.edges ⊆ F) : (wire X F j).edges⊆F := by
  by_cases h : Available X F j
  · rw [wire,dite_eq_left h,one_edges]
    intro e he
    rw [Finset.mem_singleton] at he
    exact he.symm ▸ h.choose_spec.1
  · rw [wire_of_absent X F h]
    exact fun e he => hF ((X.mem_edges e).mpr ⟨j,he⟩)

theorem wire_disjoint (j l : k.Edge) (hn : j≠l) :
    Disjoint (wire X F j).edges (wire X F l).edges := by
  refine Finset.disjoint_left.mpr ?_
  intro e hj hl
  by_cases h : Available X F j <;> by_cases h' : Available X F l
  · rw [wire,dite_eq_left h,one_edges,Finset.mem_singleton] at hj
    rw [wire,dite_eq_left h',one_edges,Finset.mem_singleton] at hl
    have H := h.choose_spec.2
    have H' := h'.choose_spec.2
    rw [← hj] at H
    rw [← hl] at H'
    exact hn (eq_of_same_native_pair X j l H H')
  · rw [wire,dite_eq_left h,one_edges,Finset.mem_singleton] at hj
    rw [wire_of_absent X F h'] at hl
    exact hn (original_owner_of_direct X j l (hj ▸ hl) h.choose_spec.2)
  · rw [wire_of_absent X F h] at hj
    rw [wire,dite_eq_left h',one_edges,Finset.mem_singleton] at hl
    exact hn (original_owner_of_direct X l j (hl ▸ hj) h'.choose_spec.2).symm
  · rw [wire_of_absent X F h] at hj
    rw [wire_of_absent X F h'] at hl
    exact Finset.disjoint_left.mp (X.edge_disjoint j l hn) hj hl

def normalized : Subdivision k.graph G where
  branch := X.branch
  wire := wire X F
  interior_avoids_branch := fun j b hx => X.interior_avoids_branch j b (wire_restrict X F hx)
  internal_disjoint := fun j l hj x hx h'x =>
    X.internal_disjoint j l hj x (wire_restrict X F hx) (wire_restrict X F h'x)
  edge_disjoint := wire_disjoint X F

@[simp] theorem normalized_branch (b : k.Vertex) : (normalized X F).branch b = X.branch b := rfl
@[simp] theorem normalized_wire (j : k.Edge) : (normalized X F).wire j = wire X F j := rfl

theorem normalized_subset (hF : X.edges ⊆ F) : (normalized X F).edges⊆F := by
  intro e he
  obtain ⟨j,hj⟩ := ((normalized X F).mem_edges e).mp he
  exact wire_subset X F hF hj

theorem normalized_normal (hG : G.IsSimple) : Normal (normalized X F) F := by
  intro j e he hJ
  rw [normalized_wire,wire_exact X F hG he hJ]
  exact Finset.mem_singleton_self e

theorem normalized_on_subset {x : V} (h : OnCore (normalized X F) x) : OnCore X x := by
  rw [on_iff_branch_or_mark] at h ⊢
  rcases h with h|⟨j,h⟩
  · exact .inl h
  · exact .inr ⟨j,wire_restrict X F h⟩



theorem normalized_wire_exact {j : k.Edge} {e : E} (hG : G.IsSimple) (he : e∈F)
    (hJ : G.Joins e (left X j) (right X j)) :
    ((normalized X F).wire j).edges={e} := wire_exact X F hG he hJ

theorem normalized_wire_unchanged {j : k.Edge} (h : ¬ Available X F j) :
    (normalized X F).wire j = X.wire j := wire_of_absent X F h

/-- Exact support of the new base, with particular original edge IDs
in both the retained and replacement clauses. -/
theorem mem_normalized_iff (hG : G.IsSimple) (e : E) :
    e∈(normalized X F).edges ↔
      (∃ j : k.Edge, ¬Available X F j ∧ e∈(X.wire j).edges) ∨
      (∃ j : k.Edge, e∈F ∧ G.Joins e (left X j) (right X j)) := by
  constructor
  · intro he
    obtain ⟨j,hj⟩ := ((normalized X F).mem_edges e).mp he
    by_cases h : Available X F j
    · obtain ⟨f,hf,hJ⟩ := h
      rw [normalized_wire_exact X F hG hf hJ,Finset.mem_singleton] at hj
      exact .inr ⟨j,hj.symm ▸ hf,hj.symm ▸ hJ⟩
    · rw [normalized_wire_unchanged X F h] at hj
      exact .inl ⟨j,h,hj⟩
  · rintro (⟨j,hj,he⟩|⟨j,he,hJ⟩)
    · apply ((normalized X F).mem_edges e).mpr
      exact ⟨j,by rwa [normalized_wire_unchanged X F hj]⟩
    · exact ((normalized X F).mem_edges e).mpr ⟨j,normalized_normal X F hG j e he hJ⟩

/-- "Nodal" records both endpoints as actual old branch nodes. -/
def Nodal (Y : Subdivision k.graph G) (e : E) : Prop :=
  ∃ a b : k.Vertex, G.Joins e (Y.branch a) (Y.branch b)

theorem normalized_nodal_iff (e : E) : Nodal (normalized X F) e ↔ Nodal X e := Iff.rfl

theorem normalized_trueChord_iff (Y : Subdivision Kind.K33.graph G) (e : E) :
    TrueChord (normalized Y F) e ↔ TrueChord Y e := Iff.rfl

private theorem nodes_distinct (hG : G.IsSimple) (Y : Subdivision k.graph G)
    {e : E} {a b : k.Vertex} (h : G.Joins e (Y.branch a) (Y.branch b)) : a≠b := by
  rintro rfl
  rcases h with h|h <;> exact hG.1 e (by rw [h])

theorem normal_K5_nodes_old (Y : Subdivision Kind.K5.graph G) (hG : G.IsSimple)
    (hN : Normal Y F) {e : E} (he : e∈F) (hn : Nodal Y e) :
    e∈Y.edges := by
  obtain ⟨a,b,h⟩ := hn
  have hn := nodes_distinct hG Y h
  change Fin 5 at a b
  have hne : (a : Fin 5) ≠ (b : Fin 5) := hn
  rcases lt_or_gt_of_ne hne with hl|hr
  · let j : Kind.K5.Edge := ⟨(a,b),hl⟩
    exact (Y.mem_edges e).mpr ⟨j,hN j e he h⟩
  · let j : Kind.K5.Edge := ⟨(b,a),hr⟩
    exact (Y.mem_edges e).mpr ⟨j,hN j e he h.symm⟩

theorem normal_K33_nodal_new (Y : Subdivision Kind.K33.graph G) (hG : G.IsSimple)
    (hN : Normal Y F) {e : E} (he : e∈F) (hn : Nodal Y e) :
    e∉Y.edges ↔ TrueChord Y e := by
  refine ⟨fun hno => ?_,trueChord_not_old Y⟩
  obtain ⟨a,b,h⟩ := hn
  have hne := nodes_distinct hG Y h
  change Fin 3 ⊕ Fin 3 at a b
  rcases a with a|a <;> rcases b with b|b
  · exact ⟨a,b,fun g => hne (congrArg Sum.inl g),Or.inl h⟩
  · exact (hno ((Y.mem_edges e).mpr ⟨(a,b),hN (a,b) e he h⟩)).elim
  · exact (hno ((Y.mem_edges e).mpr ⟨(b,a),hN (b,a) e he h.symm⟩)).elim
  · exact ⟨a,b,fun g => hne (congrArg Sum.inr g),Or.inr h⟩

theorem normalized_K5_nodes_old (Y : Subdivision Kind.K5.graph G) (hG : G.IsSimple)
    {e : E} (he : e∈F) (hn : Nodal Y e) : e∈(normalized Y F).edges :=
  normal_K5_nodes_old F (normalized Y F) hG (normalized_normal Y F hG) he hn

theorem normalized_K33_nodal_new (Y : Subdivision Kind.K33.graph G) (hG : G.IsSimple)
    {e : E} (he : e∈F) (hn : Nodal Y e) :
    e∉(normalized Y F).edges ↔ TrueChord (normalized Y F) e :=
  normal_K33_nodal_new F (normalized Y F) hG (normalized_normal Y F hG) he hn

private theorem nodal_of_ends {Y : Subdivision k.graph G} {e : E}
    (h₁ : BranchOf Y (G.ends e).1) (h₂ : BranchOf Y (G.ends e).2) : Nodal Y e := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  exact ⟨a,b,.inl (Prod.ext ha.symm hb.symm)⟩

theorem baseExtra_has_mark (Y : Subdivision k.graph G) (chord : E → Prop)
    (exclude : ∀ e∈F, Nodal Y e → e∈Y.edges ∨ chord e)
    {e : E} (he : e ∈ pieceEdges Y F chord (.baseExtra e)) :
    MarkOf Y (G.ends e).1 ∨ MarkOf Y (G.ends e).2 := by
  obtain ⟨hF,ho⟩ := (mem_piece Y F chord (.baseExtra e) e).mp he
  obtain ⟨_,hno,h₁,h₂,hnc⟩ := (own_baseExtra_iff Y F chord ⟨e,hF⟩ e).mp ho
  rw [on_iff_branch_or_mark] at h₁ h₂
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
  · exact False.elim ((exclude e hF (nodal_of_ends ha hb)).elim hno hnc)
  · exact .inr hb
  · exact .inl ha
  · exact .inl ha

theorem normalized_K5_baseExtra_has_mark (Y : Subdivision Kind.K5.graph G)
    (hG : G.IsSimple) {e : E}
    (he : e ∈ pieceEdges (normalized Y F) F (fun _ => False) (.baseExtra e)) :
    MarkOf (normalized Y F) (G.ends e).1 ∨ MarkOf (normalized Y F) (G.ends e).2 :=
  baseExtra_has_mark F _ _ (fun _e he hn => .inl (normalized_K5_nodes_old F Y hG he hn)) he

theorem normalized_K33_baseExtra_has_mark (Y : Subdivision Kind.K33.graph G)
    (hG : G.IsSimple) {e : E}
    (he : e ∈ pieceEdges (normalized Y F) F (TrueChord (normalized Y F)) (.baseExtra e)) :
    MarkOf (normalized Y F) (G.ends e).1 ∨ MarkOf (normalized Y F) (G.ends e).2 :=
  baseExtra_has_mark F _ _ (fun e he hn =>
    if h : e ∈ (normalized Y F).edges then .inl h
    else .inr ((normalized_K33_nodal_new F Y hG he hn).mp h)) he

theorem normalized_K33_chord_piece_exact (Y : Subdivision Kind.K33.graph G) (hG : G.IsSimple)
    {e : E} (he : e∈F) (hn : Nodal Y e) (hno : e∉(normalized Y F).edges) :
    pieceEdges (normalized Y F) F (TrueChord (normalized Y F)) (.chord e)={e} :=
  trueChord_singleton F (normalized Y F) e he ((normalized_K33_nodal_new F Y hG he hn).mp hno)






end
end Kuratowski.CoreBridges.Shortcut

