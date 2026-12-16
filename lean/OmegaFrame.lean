import CoreBridges
import NativePathReach

/-! Connectivity of the actual exterior component after its true foot
labels are joined by auxiliary clique edges. The clique is an entirely
separate adjacency option and never appears in any physical edge set. -/
namespace Kuratowski.CoreBridges.Omega
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] (X : Subdivision k.graph G) (F : Finset E)
variable (chord : E → Prop) (C : Component X F)

def InOmega (x : V) : Prop := BelongsTo X F C x ∨ x∈footLabels X F C

theorem labels_on {x : V} (hx : x∈footLabels X F C) : OnCore X x := by
  obtain ⟨f,hf⟩ := (mem_footLabels X F C x).mp hx
  exact hf ▸ f.label.property

/-- An active real edge meeting an interior component vertex stays in
that very exterior part. Its other end is either internal or a real
foot label, which is not an arbitrarily chosen clique vertex. -/
theorem real_step_stays {u v : V} {e : E}
    (hu : BelongsTo X F C u) (he : e∈F) (hJ : G.Joins e u v) :
    InOmega X F C v ∧ e∈pieceEdges X F chord (.outside C) := by
  obtain ⟨hU,hcomp⟩ := hu
  let su : Off X := ⟨u,hU⟩
  have hp := (exact_outside_piece X F chord C e).mpr
    ⟨he,su,hJ.incident_left,hcomp⟩
  refine ⟨?_,hp⟩
  by_cases hv : OnCore X v
  · exact .inr ((mem_footLabels X F C v).mpr ⟨⟨⟨e,he⟩,su,⟨v,hv⟩,hcomp,hJ⟩,rfl⟩)
  · exact .inl ⟨hv,(component_adjacent X F su ⟨v,hv⟩ ⟨e,he,hJ⟩).symm.trans hcomp⟩

theorem physical_endpoints_omega {e : E} (he : e∈pieceEdges X F chord (.outside C)) :
    InOmega X F C (G.ends e).1 ∧ InOmega X F C (G.ends e).2 := by
  obtain ⟨hE,u,hU,hC⟩ := (exact_outside_piece X F chord C e).mp he
  have hBel : BelongsTo X F C u.val := ⟨u.property,hC⟩
  rcases hU with he₁|he₂
  · refine ⟨.inl (he₁ ▸ hBel),?_⟩
    exact (real_step_stays X F chord C hBel hE (.inl (Prod.ext he₁ rfl))).1
  · refine ⟨?_,.inl (he₂ ▸ hBel)⟩
    exact (real_step_stays X F chord C hBel hE (.inr (Prod.ext rfl he₂))).1

theorem physical_no_two_labels {e : E} (he : e∈pieceEdges X F chord (.outside C)) :
    ¬ ((G.ends e).1∈footLabels X F C ∧ (G.ends e).2∈footLabels X F C) := by
  intro ⟨h₁,h₂⟩
  obtain ⟨_,u,hu,_⟩ := (exact_outside_piece X F chord C e).mp he
  rcases hu with hu|hu
  · exact u.property (hu ▸ labels_on X F C h₁)
  · exact u.property (hu ▸ labels_on X F C h₂)

def AugmentedStep (S : Finset V) (a b : V) : Prop :=
  InOmega X F C a ∧ InOmega X F C b ∧ a∉S ∧ b∉S ∧
    ((∃ e∈pieceEdges X F chord (.outside C), G.Joins e a b) ∨
      (a∈footLabels X F C ∧ b∈footLabels X F C ∧ a≠b))

abbrev AugmentedReach (S : Finset V) (a b : V) :=
  Relation.EqvGen (AugmentedStep X F chord C S) a b

def AugmentedConnectedAfterTwo : Prop :=
  ∀ S : Finset V, S.card≤2 → ∀ u v : V,
    InOmega X F C u → InOmega X F C v → u∉S → v∉S → AugmentedReach X F chord C S u v

private theorem clique_reach {S : Finset V} {u v : V}
    (hu : u∈footLabels X F C) (hv : v∈footLabels X F C) (hau : u∉S) (hav : v∉S) :
    AugmentedReach X F chord C S u v := by
  by_cases hh : u=v
  · subst v
    exact .refl _
  · exact .rel _ _ ⟨.inr hu,.inr hv,hau,hav,.inr ⟨hu,hv,hh⟩⟩

theorem augmented_connected_after_two (hG : ConnectedAfterTwo G F) :
    AugmentedConnectedAfterTwo X F chord C := by
  intro S hs u v hu hv hsu hsv
  have hlabel : ∃ t : V, t∈footLabels X F C ∧ t∉S := by
    by_contra hn
    have hh : footLabels X F C ⊆ S := by
      intro t ht
      by_cases h : t∈S
      · exact h
      · exact False.elim (hn ⟨t,ht,h⟩)
    have hcard := Finset.card_le_card hh
    have ht := three_labels X F C hG
    omega
  obtain ⟨t,ht,hst⟩ := hlabel
  have toSeed {x : V} (hx : InOmega X F C x) (hxs : x∉S) :
      AugmentedReach X F chord C S x t := by
    rcases hx with hx | hx
    · let Blocked (y : V) := BelongsTo X F C y ∧ ¬ AugmentedReach X F chord C S y t
      have step {a b : V} (h : DeletedAdj G F S a b) (ha : Blocked a) :
          Blocked b := by
        obtain ⟨hna,hnb,e,he,hJ⟩ := h
        have ⟨hb,hE⟩ := real_step_stays X F chord C ha.1 he hJ
        have hab : AugmentedReach X F chord C S a b :=
          .rel _ _ ⟨.inl ha.1,hb,hna,hnb,.inl ⟨e,hE,hJ⟩⟩
        have hno : ¬ AugmentedReach X F chord C S b t :=
          fun ht => ha.2 (.trans _ _ _ hab ht)
        rcases hb with hb | hb
        · exact ⟨hb,hno⟩
        · exact False.elim (hno (clique_reach X F chord C hb ht hnb hst))
      have preserved {a b : V} (h : Relation.EqvGen (DeletedAdj G F S) a b) :
          Blocked a ↔ Blocked b := by
        induction h with
        | rel a b h =>
          obtain ⟨ha,hb,e,he,hJ⟩ := h
          exact ⟨step ⟨ha,hb,e,he,hJ⟩,step ⟨hb,ha,e,he,hJ.symm⟩⟩
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      by_contra hn
      have hb := (preserved (hG S hs x t hxs hst)).mp ⟨hx,hn⟩
      exact hb.2 (.refl _)
    · exact clique_reach X F chord C hx ht hxs hst
  exact .trans _ _ _ (toSeed hu hsu) (.symm _ _ (toSeed hv hsv))


namespace FrameAdapter

open LabelContraction

variable [LinearOrder V]

abbrev InsideV := {u : Off X // component X F u=C}
abbrev LabelV := {u : V // u∈footLabels X F C}
abbrev InsideE := {e : F //
  BelongsTo X F C (G.ends e.val).1 ∧ BelongsTo X F C (G.ends e.val).2}

def insideVertex (x : V) (h : BelongsTo X F C x) : InsideV X F C :=
  ⟨⟨x,h.choose⟩,h.choose_spec⟩

def frame : Frame (InsideV X F C) (LabelV X F C) (InsideE X F C) (Foot X F C) where
  inside :=
    ⟨fun e => (insideVertex X F C (G.ends e.val.val).1 e.property.1,
               insideVertex X F C (G.ends e.val.val).2 e.property.2)⟩
  foot := fun f => (⟨f.inner,f.group⟩, ⟨f.label.val,(mem_footLabels X F C _).mpr ⟨f,rfl⟩⟩)

abbrev FV := InsideV X F C ⊕ LabelV X F C
abbrev FE := LabelContraction.FullEdge (C:=LabelV X F C) (E:=InsideE X F C) (F:=Foot X F C)

def value : FV X F C → V
  | .inl i => i.val.val
  | .inr j => j.val

omit [LinearOrder V] in
theorem value_inOmega (u : FV X F C) : InOmega X F C (value X F C u) := by
  cases u with
  | inl i => exact .inl ⟨i.val.property,i.property⟩
  | inr j => exact .inr j.property

omit [LinearOrder V] in
theorem exists_value {x : V} (hx : InOmega X F C x) : ∃ u : FV X F C, value X F C u=x := by
  rcases hx with hx | hx
  · exact ⟨Sum.inl (insideVertex X F C x hx),rfl⟩
  · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩

omit [LinearOrder V] in
theorem value_inj : Function.Injective (value X F C) := by
  intro u v h
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    | inr j => exact False.elim (i.val.property (Eq.mpr (congrArg (OnCore X) h)
        (labels_on X F C j.property)))
  | inr i =>
    cases v with
    | inl j => exact False.elim (j.val.property (Eq.mp (congrArg (OnCore X) h)
        (labels_on X F C i.property)))
    | inr j => exact congrArg Sum.inr (Subtype.ext h)

def physical : FE X F C → Option E
  | .inl i => some i.val.val
  | .inr (.inl l) => some l.edge.val
  | .inr (.inr _) => none

omit [Fintype V] [LinearOrder V] in
theorem foot_id_inj : Function.Injective (fun f : Foot X F C => f.edge) := by
  intro f g h
  obtain ⟨hi,hj⟩ := Foot.endpoints_unique X F f g (congrArg Subtype.val h)
  cases f
  cases g
  cases h
  cases hi
  cases hj
  rfl

@[instance_reducible] noncomputable def feetFintype : Fintype (Foot X F C) :=
  Fintype.ofInjective (fun f : Foot X F C => f.edge) (foot_id_inj X F C)

theorem real_map_joins {i : FE X F C} {e : E}
    (h : physical X F C i=some e) :
    G.Joins e (value X F C ((full (frame X F C)).ends i).1)
      (value X F C ((full (frame X F C)).ends i).2) := by
  cases i with
  | inl t =>
    have eq : t.val.val=e := Option.some.inj h
    exact .inl ((congrArg G.ends eq).symm)
  | inr t =>
    cases t with
    | inl f =>
      have eq : f.edge.val=e := Option.some.inj h
      exact eq ▸ f.joins
    | inr p => contradiction

theorem real_id_on_piece (chord : E → Prop) {i : FE X F C} {e : E}
    (h : physical X F C i=some e) : e∈pieceEdges X F chord (.outside C) := by
  cases i with
  | inl t =>
    have h' : t.val.val=e := Option.some.inj h
    have hu := t.property.1
    obtain ⟨hu,hc⟩ := hu
    exact h' ▸ (exact_outside_piece X F chord C t.val.val).mpr
      ⟨t.val.property,⟨(G.ends t.val.val).1,hu⟩,.inl rfl,hc⟩
  | inr t =>
    cases t with
    | inl f =>
      have h' : f.edge.val=e := Option.some.inj h
      exact h' ▸ f.in_piece X F chord
    | inr p => contradiction

theorem real_id_rep {e : E} (chord : E → Prop)
    (he : e∈pieceEdges X F chord (.outside C)) : ∃ i : FE X F C, physical X F C i=some e := by
  obtain ⟨hF,_⟩ := (exact_outside_piece X F chord C e).mp he
  rcases outside_edge_kind X F chord he with ⟨x,y,hx,hy,hJ⟩|⟨f,rfl⟩
  · have hm₁ : BelongsTo X F C x.val := ⟨x.property,hx⟩
    have hm₂ : BelongsTo X F C y.val := ⟨y.property,hy⟩
    have hm : BelongsTo X F C (G.ends e).1 ∧ BelongsTo X F C (G.ends e).2 := by
      rcases hJ with h|h <;> rw [h]
      · exact ⟨hm₁,hm₂⟩
      · exact ⟨hm₂,hm₁⟩
    exact ⟨.inl ⟨⟨e,hF⟩,hm⟩,rfl⟩
  · exact ⟨.inr (.inl f),rfl⟩

/-- All full real-edge IDs are distinct, including the two different
foot edge IDs at the same actual interior vertex and label (if present). -/
theorem real_id_unique {i j : FE X F C} {e : E}
    (hi : physical X F C i=some e) (hj : physical X F C j=some e) : i=j := by
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      have he := (Option.some.inj hi).trans (Option.some.inj hj).symm
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext he))
    | inr j =>
      cases j with
      | inl f =>
        have he : u.val.val=f.edge.val := (Option.some.inj hi).trans (Option.some.inj hj).symm
        have h₁ := u.property.1
        have h₂ := u.property.2
        rw [he] at h₁ h₂
        have hh := f.joins.incident_right
        rcases hh with hh|hh
        · rw [hh] at h₁
          exact False.elim (h₁.choose f.label.property)
        · rw [hh] at h₂
          exact False.elim (h₂.choose f.label.property)
      | inr p => contradiction
  | inr i =>
    cases i with
    | inl f =>
      cases j with
      | inl u =>
        have he : u.val.val=f.edge.val := (Option.some.inj hj).trans (Option.some.inj hi).symm
        have h₁ := u.property.1
        have h₂ := u.property.2
        rw [he] at h₁ h₂
        have hh := f.joins.incident_right
        rcases hh with hh|hh
        · rw [hh] at h₁
          exact False.elim (h₁.choose f.label.property)
        · rw [hh] at h₂
          exact False.elim (h₂.choose f.label.property)
      | inr j =>
        cases j with
        | inl g =>
          have he := (Option.some.inj hi).trans (Option.some.inj hj).symm
          exact congrArg (Sum.inr ∘ Sum.inl) (foot_id_inj X F C (Subtype.ext he))
        | inr p => contradiction
    | inr p => contradiction

theorem full_loops_absent (hG : G.Loopless) : (full (frame X F C)).Loopless := by
  intro i hi
  cases i with
  | inl e =>
    have hh := congrArg (value X F C) hi
    exact hG e.val.val hh
  | inr i =>
    cases i with
    | inl f => cases hi
    | inr p =>
      exact (ne_of_lt p.property) (Sum.inr.inj hi)

omit [LinearOrder V] in
theorem inside_simple (hG : G.IsSimple) : (frame X F C).inside.IsSimple := by
  refine ⟨?_,?_⟩
  · intro e he
    exact hG.1 e.val.val (congrArg (fun x : InsideV X F C => x.val.val) he)
  · intro e f hf
    rcases hf with h|h
    · exact Subtype.ext (Subtype.ext (hG.2 (.inl (Prod.ext (congrArg (fun p => p.1.val.val) h)
        (congrArg (fun p => p.2.val.val) h)))))
    · exact Subtype.ext (Subtype.ext (hG.2 (.inr (Prod.ext (congrArg (fun p => p.1.val.val) h)
        (congrArg (fun p => p.2.val.val) h)))))

omit [LinearOrder V] in
theorem label_card (hG : ConnectedAfterTwo G F) : 3≤Fintype.card (LabelV X F C) := by
  simpa only [Fintype.card_coe] using three_labels X F C hG

#print axioms frame
#print axioms real_id_unique
#print axioms real_id_rep
#print axioms inside_simple

theorem lift_real_join (chord : E → Prop) {u v : FV X F C} {e : E}
    (he : e∈pieceEdges X F chord (.outside C))
    (hJ : G.Joins e (value X F C u) (value X F C v)) :
    ∃ i : FE X F C, physical X F C i=some e ∧ (full (frame X F C)).Joins i u v := by
  obtain ⟨i,hi⟩ := real_id_rep X F C chord he
  refine ⟨i,hi,?_⟩
  have hh := real_map_joins X F C hi
  let a := ((full (frame X F C)).ends i).1
  let b := ((full (frame X F C)).ends i).2
  change G.Joins e (value X F C a) (value X F C b) at hh
  change (a,b)=(u,v) ∨ (a,b)=(v,u)
  rcases hh with hh|hh <;> rcases hJ with hJ|hJ
  · exact .inl (Prod.ext (value_inj X F C (congrArg Prod.fst (hh.symm.trans hJ)))
      (value_inj X F C (congrArg Prod.snd (hh.symm.trans hJ))))
  · exact .inr (Prod.ext (value_inj X F C (congrArg Prod.fst (hh.symm.trans hJ)))
      (value_inj X F C (congrArg Prod.snd (hh.symm.trans hJ))))
  · exact .inr (Prod.ext (value_inj X F C (congrArg Prod.snd (hh.symm.trans hJ)))
      (value_inj X F C (congrArg Prod.fst (hh.symm.trans hJ))))
  · exact .inl (Prod.ext (value_inj X F C (congrArg Prod.snd (hh.symm.trans hJ)))
      (value_inj X F C (congrArg Prod.fst (hh.symm.trans hJ))))

theorem lift_clique_join {u v : FV X F C}
    (hu : value X F C u∈footLabels X F C)
    (hv : value X F C v∈footLabels X F C)
    (hne : value X F C u≠value X F C v) :
    ∃ i : FE X F C, physical X F C i=none ∧ (full (frame X F C)).Joins i u v := by
  let a : LabelV X F C := ⟨value X F C u,hu⟩
  let b : LabelV X F C := ⟨value X F C v,hv⟩
  have ha : u=Sum.inr a := value_inj X F C rfl
  have hb : v=Sum.inr b := value_inj X F C rfl
  have hc : a≠b := fun h => hne (congrArg Subtype.val h)
  rcases lt_or_gt_of_ne hc with h|h
  · refine ⟨.inr (.inr ⟨(a,b),h⟩),rfl,.inl ?_⟩
    exact Prod.ext ha.symm hb.symm
  · refine ⟨.inr (.inr ⟨(b,a),h⟩),rfl,.inr ?_⟩
    exact Prod.ext hb.symm ha.symm

def valueEmbedding : FV X F C ↪ V := ⟨value X F C,value_inj X F C⟩

omit [LinearOrder V] in
theorem mem_mapped_kill (kill : Finset (FV X F C)) (u : FV X F C) :
    value X F C u∈kill.map (valueEmbedding X F C) ↔ u∈kill := by
  change valueEmbedding X F C u∈kill.map (valueEmbedding X F C) ↔ u∈kill
  exact Finset.mem_map' _

theorem lift_augmented_step (chord : E → Prop) (kill : Finset (FV X F C))
    {u v : FV X F C}
    (h : AugmentedStep X F chord C (kill.map (valueEmbedding X F C))
      (value X F C u) (value X F C v)) :
    Graph.StepGood (full (frame X F C)) (· ∉ kill) u v := by
  obtain ⟨_,_,hu,hv,hh⟩ := h
  refine ⟨fun h => hu ((mem_mapped_kill X F C kill u).mpr h),
          fun h => hv ((mem_mapped_kill X F C kill v).mpr h),?_⟩
  rcases hh with ⟨e,he,hJ⟩|⟨hu,hv,hne⟩
  · obtain ⟨i,_,hJ⟩ := lift_real_join X F C chord he hJ
    exact ⟨i,hJ⟩
  · obtain ⟨i,_,hJ⟩ := lift_clique_join X F C hu hv hne
    exact ⟨i,hJ⟩

omit [LinearOrder V] in
theorem augmented_reach_inOmega (chord : E → Prop) (S : Finset V) {a b : V}
    (h : AugmentedReach X F chord C S a b) :
    InOmega X F C a ↔ InOmega X F C b := by
  induction h with
  | rel a b h => exact ⟨fun _ => h.2.1,fun _ => h.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem lift_augmented_reach (chord : E → Prop) (kill : Finset (FV X F C))
    {a b : V} (h : AugmentedReach X F chord C (kill.map (valueEmbedding X F C)) a b) :
    ∀ u v : FV X F C, value X F C u=a → value X F C v=b →
      Relation.EqvGen (Graph.StepGood (full (frame X F C)) (· ∉ kill)) u v := by
  induction h with
  | rel a b h =>
    intro u v hu hv
    exact .rel _ _ (lift_augmented_step X F C chord kill (hu.symm ▸ hv.symm ▸ h))
  | refl a =>
    intro u v hu hv
    have hh := value_inj X F C (hu.trans hv.symm)
    subst v
    exact .refl _
  | symm a b h ih =>
    intro u v hu hv
    exact .symm _ _ (ih v u hv hu)
  | trans a b c h h' ih ih' =>
    intro u v hu hv
    have ha := value_inOmega X F C u
    rw [hu] at ha
    obtain ⟨t,ht⟩ := exists_value X F C ((augmented_reach_inOmega X F C chord _ h).mp ha)
    exact .trans _ _ _ (ih u t hu ht) (ih' t v ht hv)

/-- This native full graph is precisely the analytic Ω, including unique
virtual clique IDs. Connectivity after deleting at most two vertices is
now supplied by real positive-length simple Graph.Path terms. -/
theorem full_connection (chord : E → Prop) (hG : ConnectedAfterTwo G F) (hL : G.Loopless) :
    FullConnection (frame X F C) := by
  refine ⟨?_⟩
  intro kill hk u v hne hu hv
  let S := kill.map (valueEmbedding X F C)
  have hc : S.card ≤ 2 := by simpa [S] using hk
  have ha : value X F C u∉S := fun h => hu ((mem_mapped_kill X F C kill u).mp h)
  have hb : value X F C v∉S := fun h => hv ((mem_mapped_kill X F C kill v).mp h)
  have h := augmented_connected_after_two X F chord C hG S hc (value X F C u)
    (value X F C v) (value_inOmega X F C u) (value_inOmega X F C v) ha hb
  have h' := lift_augmented_reach X F C chord kill h u v rfl rfl
  exact (Graph.path_of_eqvgen (full_loops_absent X F C hL) h').resolve_left hne

#print axioms full_connection

omit [LinearOrder V] in
theorem inside_loops_absent (hG : G.Loopless) : (frame X F C).inside.Loopless := by
  intro e he
  exact hG e.val.val (congrArg (fun u : InsideV X F C => u.val.val) he)

omit [LinearOrder V] in
theorem inside_join {u v : InsideV X F C} {e : E}
    (he : e∈F) (hJ : G.Joins e u.val.val v.val.val) :
    ∃ r : InsideE X F C, r.val.val=e ∧ (frame X F C).inside.Joins r u v := by
  let a := (G.ends e).1
  let b := (G.ends e).2
  have ha : BelongsTo X F C u.val.val := ⟨u.val.property,u.property⟩
  have hb : BelongsTo X F C v.val.val := ⟨v.val.property,v.property⟩
  rcases hJ with h|h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have h₁' : a=u.val.val := h₁
    have h₂' : b=v.val.val := h₂
    let r : InsideE X F C := ⟨⟨e,he⟩,Eq.mpr (congrArg (BelongsTo X F C) h₁') ha,
      Eq.mpr (congrArg (BelongsTo X F C) h₂') hb⟩
    exact ⟨r,rfl,.inl (Prod.ext (Subtype.ext (Subtype.ext h₁')) (Subtype.ext (Subtype.ext h₂')))⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have h₁' : a=v.val.val := h₁
    have h₂' : b=u.val.val := h₂
    let r : InsideE X F C := ⟨⟨e,he⟩,Eq.mpr (congrArg (BelongsTo X F C) h₁') hb,
      Eq.mpr (congrArg (BelongsTo X F C) h₂') ha⟩
    exact ⟨r,rfl,.inr (Prod.ext (Subtype.ext (Subtype.ext h₁')) (Subtype.ext (Subtype.ext h₂')))⟩

omit [LinearOrder V] in
theorem inside_step_path {x y : Off X} (h : Relation.EqvGen (OffAdjacent X F) x y) :
    ∀ hx : component X F x=C, ∀ hy : component X F y=C,
      Relation.EqvGen (Graph.StepGood (frame X F C).inside (fun _ => True))
        ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | rel x y h =>
    intro hx hy
    obtain ⟨e,he,hJ⟩ := h
    obtain ⟨r,_,hR⟩ := inside_join X F C (u := ⟨x,hx⟩) (v := ⟨y,hy⟩) he hJ
    exact .rel _ _ ⟨trivial,trivial,r,hR⟩
  | refl x =>
    intro hx hy
    exact .refl _
  | symm _ _ _ ih =>
    intro hx hy
    exact .symm _ _ (ih hy hx)
  | trans x y z h h' ih ih' =>
    intro hx hz
    have hy : component X F y=C :=
      (show component X F x=component X F y from Quotient.sound h).symm.trans hx
    exact .trans _ _ _ (ih hx hy) (ih' hy hz)

omit [LinearOrder V] in
theorem inside_connected (hG : G.Loopless) :
    ∀ u v : InsideV X F C, u≠v → Nonempty ((frame X F C).inside.Path u v) := by
  intro u v hne
  have hh : component X F u.val=component X F v.val := u.property.trans v.property.symm
  have h := inside_step_path X F C (component_sound X F hh) u.property v.property
  obtain ⟨P,_⟩ := (Graph.path_of_eqvgen (inside_loops_absent X F C hG) h).resolve_left hne
  exact ⟨P⟩

/-- All input properties used by the analytic C3 row projections now
come from this actual active component and the original graph. -/
theorem analytic_inputs (chord : E → Prop)
    (hG : ConnectedAfterTwo G F) (hS : G.IsSimple) :
    (frame X F C).inside.IsSimple ∧ FullConnection (frame X F C) ∧
    3≤Fintype.card (LabelV X F C) ∧
    (∀ u v : InsideV X F C, u≠v → Nonempty ((frame X F C).inside.Path u v)) :=
  ⟨inside_simple X F C hS,full_connection X F C chord hG hS.1,label_card X F C hG,
    inside_connected X F C hS.1⟩

#print axioms inside_connected
#print axioms analytic_inputs

end FrameAdapter

#print axioms physical_endpoints_omega
#print axioms physical_no_two_labels
#print axioms augmented_connected_after_two
end
end Kuratowski.CoreBridges.Omega
