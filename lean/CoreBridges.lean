import ShortExpand
import Kuratowski.Degrees
import Mathlib.Logic.Relation

/-! Exact decomposition of a finite edge set around a genuine
Kuratowski subdivision. Components live strictly off the base; each
foot retains its own physical edge identity and its actual base label. -/
namespace Kuratowski.CoreBridges
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}

def OnCore (X : Subdivision k.graph G) (x : V) : Prop :=
  ∃ e : k.Edge, ∃ i : Fin ((X.wire e).length+1), (X.wire e).vertex i=x

def BranchOf (X : Subdivision k.graph G) (x : V) : Prop :=
  ∃ b : k.Vertex, X.branch b=x

def MarkOf (X : Subdivision k.graph G) (x : V) : Prop :=
  ∃ e : k.Edge, (X.wire e).Interior x

abbrev On (X : Subdivision k.graph G) := {x : V // OnCore X x}
abbrev Off (X : Subdivision k.graph G) := {x : V // ¬ OnCore X x}

theorem branch_on (X : Subdivision k.graph G) (b : k.Vertex) : OnCore X (X.branch b) := by
  have hd := X.kuratowski_branch_degree b
  rw [Graph.degreeOn_eq] at hd
  have hc : 0 < (X.edges.filter fun e => G.Incident e (X.branch b)).card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hc
  obtain ⟨j,hj⟩ := (X.mem_edges e).mp (Finset.mem_filter.mp he).1
  exact ⟨j,(X.wire j).incident_vertex hj (Finset.mem_filter.mp he).2⟩

theorem on_iff_branch_or_mark (X : Subdivision k.graph G) (x : V) :
    OnCore X x ↔ BranchOf X x ∨ MarkOf X x := by
  constructor
  · rintro ⟨e,j,hj⟩
    rcases (X.wire e).ends_or_interior j with he|he|he
    · rw [he,(X.wire e).first] at hj
      exact .inl ⟨_,hj⟩
    · rw [he,(X.wire e).last] at hj
      exact .inl ⟨_,hj⟩
    · exact .inr ⟨e,hj ▸ he⟩
  · rintro (⟨b,rfl⟩|⟨e,j,_,_,hj⟩)
    · exact branch_on X b
    · exact ⟨e,j,hj⟩

theorem branch_not_mark (X : Subdivision k.graph G) {x : V}
    (hb : BranchOf X x) : ¬MarkOf X x := by
  rintro ⟨e,h⟩
  obtain ⟨b,rfl⟩ := hb
  exact X.interior_avoids_branch e b h

theorem mark_unique_carrier (X : Subdivision k.graph G) {e f : k.Edge} {x : V}
    (he : (X.wire e).Interior x) (hf : (X.wire f).Interior x) : e=f := by
  by_contra hn
  exact X.internal_disjoint e f hn x he hf

theorem incident_on_core (X : Subdivision k.graph G) {e : E} {x : V}
    (he : e ∈ X.edges) (hi : G.Incident e x) : OnCore X x := by
  obtain ⟨j,hj⟩ := (X.mem_edges e).mp he
  exact ⟨j,(X.wire j).incident_vertex hj hi⟩

theorem endpoints_on_core (X : Subdivision k.graph G) {e : E} (he : e∈X.edges) :
    OnCore X (G.ends e).1 ∧ OnCore X (G.ends e).2 :=
  ⟨incident_on_core X he (.inl rfl),incident_on_core X he (.inr rfl)⟩

variable (X : Subdivision k.graph G) (F : Finset E)

def OffAdjacent (u v : Off X) : Prop := ∃ e∈F, G.Joins e u.val v.val

def offSetoid : Setoid (Off X) where
  r := Relation.EqvGen (OffAdjacent X F)
  iseqv := ⟨Relation.EqvGen.refl,Relation.EqvGen.symm _ _,Relation.EqvGen.trans _ _ _⟩

abbrev Component := Quotient (offSetoid X F)

def component (x : Off X) : Component X F := Quotient.mk _ x

theorem component_adjacent (x y : Off X) (h : OffAdjacent X F x y) :
    component X F x = component X F y :=
  Quotient.sound (Relation.EqvGen.rel x y h)

theorem component_sound {x y : Off X} (h : component X F x = component X F y) :
    Relation.EqvGen (OffAdjacent X F) x y := Quotient.exact h

/-- An outside component gets all internal edges plus all incident
edges to the base. Extra edges with both ends on the base retain their
own identities, and true chords get a separate token. -/
inductive PieceId
  | core
  | outside (b : Component X F)
  | baseExtra (e : E)
  | chord (e : E)

local instance : DecidableEq (PieceId X F) := Classical.decEq _

def owner (chord : E → Prop) (e : F) : PieceId X F :=
  if e.val∈X.edges then .core
  else if h₁ : OnCore X (G.ends e.val).1 then
    if h₂ : OnCore X (G.ends e.val).2 then
      if chord e.val then .chord e.val else .baseExtra e.val
    else .outside (component X F ⟨(G.ends e.val).2,h₂⟩)
  else .outside (component X F ⟨(G.ends e.val).1,h₁⟩)

theorem own_core_iff (chord : E → Prop) (e : F) :
    owner X F chord e=.core ↔ e.val∈X.edges := by
  unfold owner
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · split
    · split
      · split <;> simp [*]
      · simp [*]
    · simp [*]

theorem own_chord_iff (chord : E → Prop) (e : F) (e' : E) :
    owner X F chord e=.chord e' ↔ e.val=e' ∧ e.val∉X.edges ∧
      OnCore X (G.ends e.val).1 ∧ OnCore X (G.ends e.val).2 ∧ chord e.val := by
  unfold owner
  split
  · simp [*]
  · split
    · split
      · split <;> simp [*]
      · simp [*]
    · simp [*]

theorem own_baseExtra_iff (chord : E → Prop) (e : F) (e' : E) :
    owner X F chord e=.baseExtra e' ↔ e.val=e' ∧ e.val∉X.edges ∧
      OnCore X (G.ends e.val).1 ∧ OnCore X (G.ends e.val).2 ∧ ¬ chord e.val := by
  unfold owner
  split
  · simp [*]
  · split
    · split
      · split <;> simp [*]
      · simp [*]
    · simp [*]

theorem owns_outside_incident (chord : E → Prop) (e : F) (u : Off X)
    (hi : G.Incident e.val u.val) : owner X F chord e=.outside (component X F u) := by
  have hno : e.val∉X.edges := fun he => u.property (incident_on_core X he hi)
  unfold owner
  rw [ite_eq_right hno]
  split
  · rename_i h₁
    have hu : u.val=(G.ends e.val).2 := hi.resolve_left (fun h => u.property (h ▸ h₁)) |>.symm
    have h₂ : ¬OnCore X (G.ends e.val).2 := fun h => u.property (hu.symm ▸ h)
    rw [dite_eq_right h₂]
    exact congrArg (fun w : Off X => PieceId.outside (component X F w)) (Subtype.ext hu.symm)
  · rename_i h₁
    rcases hi with h|h
    · exact congrArg (fun w : Off X => PieceId.outside (component X F w)) (Subtype.ext h)
    · have hJ : OffAdjacent X F ⟨(G.ends e.val).1,h₁⟩ u :=
        ⟨e.val,e.property,.inl (Prod.ext rfl h)⟩
      exact congrArg PieceId.outside (component_adjacent X F _ _ hJ)

theorem own_outside_iff (chord : E → Prop) (e : F) (C : Component X F) :
    owner X F chord e = .outside C ↔
      ∃ u : Off X, G.Incident e.val u.val ∧ component X F u=C := by
  constructor
  · intro h
    unfold owner at h
    split at h
    · contradiction
    · split at h
      · split at h
        · split at h <;> contradiction
        · rename_i h₂
          exact ⟨⟨(G.ends e.val).2,h₂⟩,.inr rfl,PieceId.outside.inj h⟩
      · rename_i h₁
        exact ⟨⟨(G.ends e.val).1,h₁⟩,.inl rfl,PieceId.outside.inj h⟩
  · rintro ⟨u,hu,rfl⟩
    exact owns_outside_incident X F chord e u hu

def pieces (chord : E → Prop) : Finset (PieceId X F) :=
  F.attach.image (owner X F chord)

def pieceEdges (chord : E → Prop) (o : PieceId X F) : Finset E :=
  ((F.attach.filter fun e => owner X F chord e=o).map
    (⟨Subtype.val,Subtype.val_injective⟩ : F ↪ E))

theorem mem_piece (chord : E → Prop) (o : PieceId X F) (e : E) :
    e∈pieceEdges X F chord o ↔ ∃ he : e∈F, owner X F chord ⟨e,he⟩=o := by
  unfold pieceEdges
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨e,he⟩,hp,rfl⟩
    exact ⟨he,(Finset.mem_filter.mp hp).2⟩
  · rintro ⟨he,hr⟩
    exact ⟨⟨e,he⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach F _,hr⟩,rfl⟩

theorem pairwise_pieceEdges (chord : E → Prop) {o p : PieceId X F} (h : o≠p) :
    Disjoint (pieceEdges X F chord o) (pieceEdges X F chord p) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨ha,hoa⟩ := (mem_piece X F chord o e).mp he
  obtain ⟨_,hob⟩ := (mem_piece X F chord p e).mp hf
  exact h (hoa.symm.trans hob)

theorem exact_partition (chord : E → Prop) :
    F=(pieces X F chord).biUnion (pieceEdges X F chord) := by
  ext e
  constructor
  · intro he
    let o := owner X F chord ⟨e,he⟩
    exact Finset.mem_biUnion.mpr ⟨o,Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_attach F _,rfl⟩,
      (mem_piece X F chord o e).mpr ⟨he,rfl⟩⟩
  · intro he
    obtain ⟨o,_,ho⟩ := Finset.mem_biUnion.mp he
    exact ((mem_piece X F chord o e).mp ho).choose

theorem exact_core_piece (chord : E → Prop) (hX : X.edges⊆F) :
    pieceEdges X F chord .core=X.edges := by
  ext e
  rw [mem_piece]
  constructor
  · rintro ⟨he,ho⟩
    exact (own_core_iff X F chord ⟨e,he⟩).mp ho
  · intro he
    exact ⟨hX he,(own_core_iff X F chord ⟨e,hX he⟩).mpr he⟩

theorem exact_outside_piece (chord : E → Prop) (C : Component X F) (e : E) :
    e ∈ pieceEdges X F chord (.outside C) ↔
      e∈F ∧ ∃ x : Off X, G.Incident e x.val ∧ component X F x=C := by
  rw [mem_piece]
  constructor
  · rintro ⟨he,ho⟩
    exact ⟨he,(own_outside_iff X F chord ⟨e,he⟩ C).mp ho⟩
  · rintro ⟨he,ho⟩
    exact ⟨he,(own_outside_iff X F chord ⟨e,he⟩ C).mpr ho⟩


/-- A foot is a physical edge, its actual off-core end, and the actual
core label. Distinct edges are not merged when their labels coincide. -/
structure Foot (C : Component X F) where
  edge : F
  inner : Off X
  label : On X
  group : component X F inner = C
  joins : G.Joins edge.val inner.val label.val

theorem Foot.in_piece {C : Component X F} (f : Foot X F C) (chord : E → Prop) :
    f.edge.val∈pieceEdges X F chord (.outside C) := by
  exact (exact_outside_piece X F chord C f.edge.val).mpr
    ⟨f.edge.property,f.inner,f.joins.incident_left,f.group⟩

theorem Foot.endpoints_unique {C D : Component X F} (f : Foot X F C) (g : Foot X F D)
    (he : f.edge.val=g.edge.val) : f.inner=g.inner ∧ f.label=g.label := by
  have hf := f.joins
  rw [he] at hf
  rcases hf with h|h <;> rcases g.joins with h'|h'
  · exact ⟨Subtype.ext (congrArg Prod.fst (h.symm.trans h')),
      Subtype.ext (congrArg Prod.snd (h.symm.trans h'))⟩
  · have hh : f.inner.val=g.label.val := congrArg Prod.fst (h.symm.trans h')
    exact False.elim (f.inner.property (Eq.mpr (congrArg (OnCore X) hh) g.label.property))
  · have hh : f.inner.val=g.label.val := congrArg Prod.snd (h.symm.trans h')
    exact False.elim (f.inner.property (Eq.mpr (congrArg (OnCore X) hh) g.label.property))
  · exact ⟨Subtype.ext (congrArg Prod.snd (h.symm.trans h')),
      Subtype.ext (congrArg Prod.fst (h.symm.trans h'))⟩

theorem Foot.group_unique {C D : Component X F} (f : Foot X F C) (g : Foot X F D)
    (he : f.edge.val=g.edge.val) : C=D := by
  rw [← f.group,← g.group,(Foot.endpoints_unique X F f g he).1]

theorem outside_edge_kind (chord : E → Prop) {C : Component X F} {e : E}
    (he : e ∈ pieceEdges X F chord (.outside C)) :
    (∃ x y : Off X, component X F x=C ∧ component X F y=C ∧ G.Joins e x.val y.val) ∨
    ∃ f : Foot X F C, f.edge.val=e := by
  obtain ⟨hF,u,hu,hC⟩ := (exact_outside_piece X F chord C e).mp he
  rcases hu with hu|hu
  · by_cases h : OnCore X (G.ends e).2
    · exact .inr ⟨⟨⟨e,hF⟩,u,⟨(G.ends e).2,h⟩,hC,.inl (Prod.ext hu rfl)⟩,rfl⟩
    · let v : Off X := ⟨(G.ends e).2,h⟩
      have h' : G.Joins e u.val v.val := .inl (Prod.ext hu rfl)
      have hh := component_adjacent X F u v ⟨e,hF,h'⟩
      exact .inl ⟨u,v,hC,hh.symm.trans hC,h'⟩
  · by_cases h : OnCore X (G.ends e).1
    · exact .inr ⟨⟨⟨e,hF⟩,u,⟨(G.ends e).1,h⟩,hC,.inr (Prod.ext rfl hu)⟩,rfl⟩
    · let v : Off X := ⟨(G.ends e).1,h⟩
      have h' : G.Joins e u.val v.val := .inr (Prod.ext rfl hu)
      have hh := component_adjacent X F u v ⟨e,hF,h'⟩
      exact .inl ⟨u,v,hC,hh.symm.trans hC,h'⟩

theorem branch_vertex_at_endpoint (X : Subdivision k.graph G) (j : k.Edge)
    (b : k.Vertex) (i : Fin ((X.wire j).length+1))
    (h : (X.wire j).vertex i=X.branch b) :
    b=(k.graph.ends j).1 ∨ b=(k.graph.ends j).2 := by
  rcases (X.wire j).ends_or_interior i with rfl|rfl|hi
  · exact .inl (X.branch.injective (h.symm.trans (X.wire j).first))
  · exact .inr (X.branch.injective (h.symm.trans (X.wire j).last))
  · exact False.elim (X.interior_avoids_branch j b (h ▸ hi))

/-- A genuine triangle chord in a K3,3 base is an actual edge between
two distinct old nodes in the same class. No auxiliary side qualifies. -/
def TrueChord (X : Subdivision Kind.K33.graph G) (e : E) : Prop :=
  ∃ x y : Fin 3, x≠y ∧
    (G.Joins e (X.branch (Sum.inl x)) (X.branch (Sum.inl y)) ∨
     G.Joins e (X.branch (Sum.inr x)) (X.branch (Sum.inr y)))

theorem trueChord_endpoints (X : Subdivision Kind.K33.graph G) {e : E} (h : TrueChord X e) :
    OnCore X (G.ends e).1 ∧ OnCore X (G.ends e).2 := by
  obtain ⟨x,y,_,h⟩ := h
  rcases h with (h|h)|(h|h) <;> rw [h] <;> exact ⟨branch_on X _,branch_on X _⟩

theorem trueChord_not_old (X : Subdivision Kind.K33.graph G) {e : E} (h : TrueChord X e) :
    e∉X.edges := by
  intro he
  obtain ⟨j,hj⟩ := (X.mem_edges e).mp he
  obtain ⟨x,y,hxy,h⟩ := h
  rcases h with h | h <;>
    obtain ⟨i,hi⟩ := (X.wire j).incident_vertex hj h.incident_left <;>
    obtain ⟨l,hl⟩ := (X.wire j).incident_vertex hj h.incident_right
  · have u := branch_vertex_at_endpoint X j (Sum.inl x) i hi
    have v := branch_vertex_at_endpoint X j (Sum.inl y) l hl
    change Sum.inl x = Sum.inl j.1 ∨ Sum.inl x = Sum.inr j.2 at u
    change Sum.inl y = Sum.inl j.1 ∨ Sum.inl y = Sum.inr j.2 at v
    exact hxy ((Sum.inl.inj (u.resolve_right (by simp))).trans
      (Sum.inl.inj (v.resolve_right (by simp))).symm)
  · have u := branch_vertex_at_endpoint X j (Sum.inr x) i hi
    have v := branch_vertex_at_endpoint X j (Sum.inr y) l hl
    change Sum.inr x = Sum.inl j.1 ∨ Sum.inr x = Sum.inr j.2 at u
    change Sum.inr y = Sum.inl j.1 ∨ Sum.inr y = Sum.inr j.2 at v
    exact hxy ((Sum.inr.inj (u.resolve_left (by simp))).trans
      (Sum.inr.inj (v.resolve_left (by simp))).symm)

theorem trueChord_singleton (X : Subdivision Kind.K33.graph G) (e : E)
    (he : e∈F) (h : TrueChord X e) :
    pieceEdges X F (TrueChord X) (.chord e)={e} := by
  ext f
  rw [Finset.mem_singleton,mem_piece]
  constructor
  · rintro ⟨hf,ho⟩
    exact ((own_chord_iff X F (TrueChord X) ⟨f,hf⟩ e).mp ho).1
  · intro hm
    subst f
    obtain ⟨h₁,h₂⟩ := trueChord_endpoints X h
    exact ⟨he,(own_chord_iff X F (TrueChord X) ⟨e,he⟩ e).mpr
      ⟨rfl,trueChord_not_old X h,h₁,h₂,h⟩⟩

#print axioms Foot.endpoints_unique
#print axioms outside_edge_kind
#print axioms trueChord_singleton

section FeetBudget
variable [Fintype V]

def footLabels (C : Component X F) : Finset V :=
  Finset.univ.filter (fun v => ∃ f : Foot X F C, f.label.val=v)

theorem mem_footLabels (C : Component X F) (v : V) :
    v ∈ footLabels X F C ↔ ∃ f : Foot X F C, f.label.val=v := by
  simp [footLabels]

def DeletedAdj (G : Graph V E) (F : Finset E) (S : Finset V) (a b : V) : Prop :=
  a∉S ∧ b∉S ∧ ∃ e∈F, G.Joins e a b

def ConnectedAfterTwo (G : Graph V E) (F : Finset E) : Prop :=
  ∀ S : Finset V, S.card≤2 → ∀ u v : V, u∉S → v∉S →
    Relation.EqvGen (DeletedAdj G F S) u v

def BelongsTo (C : Component X F) (u : V) : Prop :=
  ∃ h : ¬ OnCore X u, component X F ⟨u,h⟩=C

omit [Fintype V] in
theorem no_core_in_component (C : Component X F) {u : V} (hu : OnCore X u) :
    ¬ BelongsTo X F C u := fun h => h.choose hu

theorem component_stays_after_foot_delete (C : Component X F) {u v : V}
    (h : DeletedAdj G F (footLabels X F C) u v) (hu : BelongsTo X F C u) :
    BelongsTo X F C v := by
  obtain ⟨hu,hC⟩ := hu
  obtain ⟨_,hv,e,he,hJ⟩ := h
  by_cases hv' : OnCore X v
  · exact False.elim (hv ((mem_footLabels X F C v).mpr ⟨
      ⟨⟨e,he⟩,⟨u,hu⟩,⟨v,hv'⟩,hC,hJ⟩,rfl⟩))
  · exact ⟨hv', (component_adjacent X F ⟨u,hu⟩ ⟨v,hv'⟩ ⟨e,he,hJ⟩).symm.trans hC⟩

theorem deleted_reach_preserves_component (C : Component X F) {u v : V}
    (h : Relation.EqvGen (DeletedAdj G F (footLabels X F C)) u v) :
    BelongsTo X F C u ↔ BelongsTo X F C v := by
  induction h with
  | rel u v h =>
    obtain ⟨hu,hv,e,he,hJ⟩ := h
    exact ⟨component_stays_after_foot_delete X F C ⟨hu,hv,e,he,hJ⟩,
      component_stays_after_foot_delete X F C ⟨hv,hu,e,he,hJ.symm⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The feet of any actual off-core component of a graph connected after
deleting at most two vertices contain at least three distinct labels. -/
theorem three_labels (C : Component X F) (hG : ConnectedAfterTwo G F) :
    3 ≤ (footLabels X F C).card := by
  by_contra hn
  have hc : (footLabels X F C).card≤2 := by omega
  have findBranch : ∃ b : k.Vertex, X.branch b∉footLabels X F C := by
    by_contra hn'
    have hsub : ((Finset.univ : Finset k.Vertex).map X.branch) ⊆ footLabels X F C := by
      intro v hv
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hv
      by_cases hb : X.branch b∈footLabels X F C
      · exact hb
      · exact False.elim (hn' ⟨b,hb⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map,Finset.card_univ] at hcard
    have := Kind.vertex_card k
    omega
  obtain ⟨b,hb⟩ := findBranch
  obtain ⟨u,hu⟩ := Quotient.exists_rep C
  have hu' : u.val∉footLabels X F C := by
    intro he
    obtain ⟨f,hf⟩ := (mem_footLabels X F C u.val).mp he
    exact u.property (hf ▸ f.label.property)
  have link := hG (footLabels X F C) hc u.val (X.branch b) hu' hb
  have hbel : BelongsTo X F C u.val := ⟨u.property,hu⟩
  exact no_core_in_component X F C (branch_on X b)
    ((deleted_reach_preserves_component X F C link).mp hbel)

#print axioms three_labels
end FeetBudget

#print axioms exact_partition
#print axioms pairwise_pieceEdges
#print axioms exact_outside_piece
end
end Kuratowski.CoreBridges
