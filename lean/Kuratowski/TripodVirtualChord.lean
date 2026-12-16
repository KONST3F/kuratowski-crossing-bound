import Kuratowski.TripodPairLift

namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v w z
variable {U : Type u} {E : Type v} {V : Type w} {F : Type z}
variable {G : Graph U E} {H : Graph V F} {a b : U}

def mapNative (P : G.Path a b) (verts : U ↪ V) (edges : E ↪ F)
    (h : ∀ i,H.ends (edges i)=(verts (G.ends i).1,verts (G.ends i).2)) :
    H.Path (verts a) (verts b) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans verts
  edge := P.edge.trans edges
  first := congrArg verts P.first
  last := congrArg verts P.last
  adjacent := fun i => by
    change H.Joins (edges (P.edge i)) (verts (P.vertex i.castSucc)) (verts (P.vertex i.succ))
    unfold Graph.Joins
    rw [h]
    rcases P.adjacent i with he|he <;> simp [he]

theorem mapNative_edges (P : G.Path a b) (verts : U ↪ V) (edges : E ↪ F)
    (h : ∀ i,H.ends (edges i)=(verts (G.ends i).1,verts (G.ends i).2)) :
    (P.mapNative verts edges h).edges=P.edges.map edges := by
  change Finset.univ.map (P.edge.trans edges)=_
  rw [Path.edges,Finset.map_map]

end
end Kuratowski.Graph.Path

namespace Kuratowski.BinaryCycles
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {V : Type u} {E : Type v} {F : Type w}
variable (inc : E ↪ F)

def pushEdges : (E → F₂) →ₗ[F₂] (F → F₂) where
  toFun z f := if h : ∃ e,inc e=f then z (Classical.choose h) else 0
  map_add' x y := by funext f; by_cases h : ∃ i,inc i=f <;> simp [h]
  map_smul' c x := by funext f; by_cases h : ∃ i,inc i=f <;> simp [h]

theorem pushEdges_at (z : E → F₂) (e : E) : pushEdges inc z (inc e)=z e := by
  have h : ∃ i,inc i=inc e := ⟨e,rfl⟩
  have hh : Classical.choose h = e := inc.injective (Classical.choose_spec h)
  change (if h : ∃ i,inc i=inc e then z (Classical.choose h) else 0)=_
  rw [dite_eq_left h,hh]

theorem pushEdges_outside (z : E → F₂) (f : F) (h : ∀ e,inc e≠f) :
    pushEdges inc z f=0 := by
  change (if h : ∃ e,inc e=f then z (Classical.choose h) else 0)=_
  exact dite_eq_right (fun ⟨e,he⟩ => h e he)

theorem pushEdges_boundary [Fintype E] [Fintype F] [DecidableEq V]
    (G : Graph V E) (H : Graph V F) (h : ∀ e,H.ends (inc e)=G.ends e)
    (z : E → F₂) : boundary H (pushEdges inc z)=boundary G z := by
  change (∑ e,pushEdges inc z e • edgeDir H e) = _
  calc
    _ = ∑ e∈Finset.univ.map inc,pushEdges inc z e • edgeDir H e := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hnf
      rw [pushEdges_outside inc z f (fun e he => hnf (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,he⟩)),zero_smul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      simp [pushEdges_at,edgeDir,h]

theorem pushEdges_cycle [Fintype E] [Fintype F] [DecidableEq V]
    (G : Graph V E) (H : Graph V F) (h : ∀ e,H.ends (inc e)=G.ends e)
    (z : E → F₂) (hz : z∈cycle G) : pushEdges inc z∈cycle H := by
  change boundary H (pushEdges inc z)=0
  rwa [pushEdges_boundary inc G H h]

end
end Kuratowski.BinaryCycles

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
open BinaryCycles
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)

def addInternal (u v : U) : Frame U C (Option E) F := ⟨D.inside.addVirtual u v,D.foot⟩
def addFoot (u : U) (c : C) : Frame U C E (Option F) := ⟨D.inside,fun f => f.elim (u,c) D.foot⟩

def addInternalEmbedding : (E ⊕ F) ↪ (Option E ⊕ F) :=
  Function.Embedding.sumMap ⟨some,Option.some_injective _⟩ (Function.Embedding.refl _)

def addFootEmbedding : (E ⊕ F) ↪ (E ⊕ Option F) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) ⟨some,Option.some_injective _⟩

def addInternalFullEmbedding :
    FullEdge (C:=C) (E:=E) (F:=F) ↪ FullEdge (C:=C) (E:=Option E) (F:=F) :=
  Function.Embedding.sumMap ⟨some,Option.some_injective _⟩ (Function.Embedding.refl _)

def addFootFullEmbedding :
    FullEdge (C:=C) (E:=E) (F:=F) ↪ FullEdge (C:=C) (E:=E) (F:=Option F) :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.sumMap ⟨some,Option.some_injective _⟩ (Function.Embedding.refl _))

omit [LinearOrder C] in
theorem addInternal_merge_ends (u v : U) (e : E ⊕ F) :
    (merged (addInternal D u v)).ends (addInternalEmbedding e)=(merged D).ends e := by
  cases e <;> rfl

omit [LinearOrder C] in
theorem addFoot_merge_ends (u : U) (c : C) (e : E ⊕ F) :
    (merged (addFoot D u c)).ends (addFootEmbedding e)=(merged D).ends e := by
  cases e <;> rfl

theorem addInternal_full_ends (u v : U) (e : FullEdge (C:=C) (E:=E) (F:=F)) :
    (full (addInternal D u v)).ends (addInternalFullEmbedding e)=(full D).ends e := by
  cases e with
  | inl e => rfl
  | inr e => cases e <;> rfl

theorem addFoot_full_ends (u : U) (c : C) (e : FullEdge (C:=C) (E:=E) (F:=F)) :
    (full (addFoot D u c)).ends (addFootFullEmbedding e)=(full D).ends e := by
  cases e with
  | inl e => rfl
  | inr e => cases e <;> rfl

theorem addInternal_fullConnection (u v : U) (h : FullConnection D) :
    FullConnection (addInternal D u v) := by
  constructor
  intro X hx a b hab ha hb
  obtain ⟨P,hP⟩ := h.avoiding X hx a b hab ha hb
  exact ⟨P.mapNative (Function.Embedding.refl _) addInternalFullEmbedding (addInternal_full_ends D u v),hP⟩

theorem addFoot_fullConnection (u : U) (c : C) (h : FullConnection D) :
    FullConnection (addFoot D u c) := by
  constructor
  intro X hx a b hab ha hb
  obtain ⟨P,hP⟩ := h.avoiding X hx a b hab ha hb
  exact ⟨P.mapNative (Function.Embedding.refl _) addFootFullEmbedding (addFoot_full_ends D u c),hP⟩

omit [LinearOrder C] in
theorem addInternal_simple {u v : U} (hG : D.inside.IsSimple) (huv : u≠v)
    (hAbsent : ∀ e : E,¬ D.inside.Joins e u v) : (addInternal D u v).inside.IsSimple := by
  constructor
  · exact Graph.OpenEar.loopless_addVirtual hG.1 huv
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hh : D.inside.Joins b u v := by
          rcases h with h|h
          · exact Or.inl h.symm
          · exact Or.inr (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)
        exact (hAbsent b hh).elim
    | some a =>
      cases b with
      | none =>
        have hh : D.inside.Joins a u v := h
        exact (hAbsent a hh).elim
      | some b =>
        exact congrArg some (hG.2 (show D.inside.Joins a (D.inside.ends b).1 (D.inside.ends b).2 from h))

omit [LinearOrder C] in
theorem addInternal_connected {u v : U} (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b)) :
    ∀ a b,a≠b → Nonempty ((addInternal D u v).inside.Path a b) := by
  intro a b hab
  obtain ⟨P⟩ := hu a b hab
  exact ⟨P.addVirtualPath u v⟩

omit [LinearOrder C] in
theorem addInternal_witness [Fintype E] [Fintype F] (u v : U) (P : D.inside.Path u v) :
    ∃ z∈cycle (merged (addInternal D u v)),z (.inl none)=1 := by
  let H := merged (addInternal D u v)
  let d : Option E ⊕ F := .inl none
  let vv : U ↪ Option U := ⟨some,Option.some_injective _⟩
  let ee : E ↪ (Option E ⊕ F) := (⟨some,Option.some_injective _⟩ : E ↪ Option E).trans
    Function.Embedding.inl
  let Q : H.Path (.some u) (.some v) := P.mapNative vv ee (fun e => rfl)
  have hn : d∉Q.edges := by
    intro he
    rw [show Q.edges = P.edges.map ee from Graph.Path.mapNative_edges _ _ _ _] at he
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp he
    change (Sum.inl (.some i) : Option E ⊕ F)=.inl none at he
    have hfalse : (some i : Option E)=none := Sum.inl.inj he
    cases hfalse
  exact ⟨indicator (insert d Q.edges),cycle_close (e:=d) Q hn,by simp [indicator,d]⟩

theorem native_foot_witness [Fintype C] (_hG : D.inside.Loopless) (conn : FullConnection D)
    (i : F) (b : C) (hb : b≠(D.foot i).2) [Fintype (E ⊕ F)] :
    ∃ z∈cycle (merged D) ⊓ zeroDeleted D i,z (.inr i)=1 := by
  obtain ⟨P,hP,_⟩ := root_without D i conn b hb ∅ (by simp) (D.foot i).1 (by simp)
  obtain ⟨l,Q,hl,hQ,hEq⟩ := labelled_trace_of_alternate D i P hP
  let S := (insert (rootId D i) P.edges).map (keptEmbedding D i)
  have he : Q.edges=S.map (expandMerged (C:=C)) := by
    rw [hEq,show S=_ by rfl,Finset.map_map]
    have hm : expandEdges D i = (keptEmbedding D i).trans (expandMerged (C:=C)) := by
      ext e
      rfl
    rw [hm]
  have hroot : (.inr i : E ⊕ F)∈S := Finset.mem_map.mpr ⟨_,Finset.mem_insert_self _ _,rfl⟩
  have hT : indicator S∈LabelTrace D i := ⟨l,Q,S,hl,hQ,hroot,he,rfl⟩
  exact ⟨_,external_trace_in_cycle D i hT,(label_trace_clean D i hT).2⟩

theorem native_internal_witness [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.Loopless) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b)) (f : E) :
    ∃ z∈cycle (merged D),z (.inl f)=1 := by
  obtain ⟨A,hA,hf₀,hf₁⟩ := D.inside.block_containing_edge f hG
  let K := D.inside.blockGates hG hu hA ⟨_,hf₀⟩
  obtain ⟨c,_⟩ := some_surviving_label (U:=U) hC ∅ (by simp)
  obtain ⟨i,_,_⟩ := three_labels_used D conn hC (D.inside.ends f).1 c c
  obtain ⟨u,hu,hne⟩ : ∃ u∈A,u≠K.gate (D.foot i).1 := by
    by_cases h : (D.inside.ends f).1=K.gate (D.foot i).1
    · exact ⟨_,hf₁,fun hh => hG f (h.trans hh.symm)⟩
    · exact ⟨_,hf₀,h⟩
  obtain ⟨j,hj₁,hj₂⟩ := foot_away_from_gate D conn hC K hu hne (D.foot i).2
  obtain ⟨z,hz,_⟩ := c3_1_foot_blocks D K hG hA.robust f hf₀ hf₁ i j ⟨Ne.symm hj₁,Ne.symm hj₂⟩
  exact ⟨z,internalTrace_in_cycle D f hz,(internal_trace_clean D f hz).2⟩

end
end Kuratowski.LabelContraction

namespace Kuratowski.LabelContraction.PairLift
open scoped Classical
noncomputable section
open BinaryCycles TripodRank.Gram
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable {K : TripodView D D'} {g : Fin 3}
variable [Fintype U] [Fintype C] [Fintype E] [Fintype F]

/-- Present internal chord: replace this one old edge by the chosen two spokes;
the old edge coordinate is absent in every resulting path. -/
theorem present_internal_family (i : E) (P : PairLift K D (.inl i) g)
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOn : ∀ e,e≠.inl i → K.key (.inr e)∈(P.wire.wire e).edges)
    (hOff : K.key (.inr (.inl i))∉P.wire.edges) :
    (∃ x,K.ok g x) ∧ (cycle (merged D) ⊓ LinearMap.ker (LinearMap.proj (.inl i))) ≤
      differenceSpan K.ok g := by
  obtain ⟨z,hz,hzf⟩ := native_internal_witness D hG.1 conn hC hu i
  obtain ⟨hne,hSpan⟩ := P.lifted_internal_pair hG conn hC hu z hz hzf
  refine ⟨hne,P.pullback_difference _ _ hSpan LinearMap.id (fun x hx => hx.1) (fun x hx => hx.2) ?_⟩
  intro x hx
  exact P.project_matching_coordinates id hOn (fun e he => by change e=.inl i at he; rwa [he]) x hx.2

/-- Absent internal chord: add a genuine virtual edge in the source frame, lift
the old cycle with zero virtual coordinate, then route through the two spokes. -/
theorem absent_internal_family {a b : U} (P : PairLift K (addInternal D a b) (.inl none) g)
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b)) (hab : a≠b)
    (hAbsent : ∀ e : E,¬ D.inside.Joins e a b)
    (hOld : ∀ e,K.key (.inr e)∈(P.wire.wire (addInternalEmbedding e)).edges) :
    (∃ x,K.ok g x) ∧ cycle (merged D) ≤ differenceSpan K.ok g := by
  obtain ⟨T⟩ := hu a b hab
  obtain ⟨z,hz,hzf⟩ := addInternal_witness D a b T
  have hag := addInternal_simple D hG hab hAbsent
  have hc := addInternal_fullConnection D a b conn
  obtain ⟨hne,hSpan⟩ := P.lifted_internal_pair hag hc hC (addInternal_connected D hu) z hz hzf
  have hNew (e : E ⊕ F) : addInternalEmbedding e ≠ (.inl none : Option E ⊕ F) := by
    cases e with
    | inl e =>
      intro he
      have hh : (some e : Option E)=none := Sum.inl.inj he
      cases hh
    | inr f => exact Sum.inr_ne_inl
  let L : ((E ⊕ F) → F₂) →ₗ[F₂] ((Option E ⊕ F) → F₂) := pushEdges addInternalEmbedding
  have hz0 (z : (E ⊕ F) → F₂) : L z (.inl none)=0 :=
    pushEdges_outside addInternalEmbedding z _ hNew
  refine ⟨hne,P.pullback_difference _ _ hSpan L
    (fun z hz => pushEdges_cycle addInternalEmbedding _ _ (addInternal_merge_ends D a b) z hz)
    (fun z _ => hz0 z) ?_⟩
  intro z _
  rw [P.project_matching_coordinates addInternalEmbedding (fun e _ => hOld e)
    (fun e h => (hNew e h).elim) (L z) (hz0 z)]
  funext e
  exact pushEdges_at addInternalEmbedding z e

/-- Present terminal chord. Both the replaced foot and every other old foot at
that label vanish on all old-part differences. -/
theorem present_foot_family (i : F) (P : PairLift K D (.inr i) g)
    (hG : D.inside.Loopless) (conn : FullConnection D)
    (b : C) (hb : b≠(D.foot i).2) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOn : ∀ e,e≠.inr i → K.key (.inr e)∈(P.wire.wire e).edges)
    (hOff : K.key (.inr (.inr i))∉P.wire.edges) :
    (∃ x,K.ok g x) ∧ cycle (merged D) ⊓ TripodView.zeroLabel D (D.foot i).2 ≤
      differenceSpan K.ok g := by
  let : Fintype (Kept D i) := Fintype.ofFinite _
  obtain ⟨z,hz,hzf⟩ := native_foot_witness D hG conn i b hb
  obtain ⟨hne,hSpan⟩ := P.lifted_foot_pair hG conn b hb hu z hz hzf
  refine ⟨hne,P.pullback_difference _ _ hSpan LinearMap.id ?_ (fun x hx => hx.2 i rfl) ?_⟩
  · intro x hx
    refine ⟨hx.1,?_⟩
    intro e he
    cases e with
    | inl e => exact (he trivial).elim
    | inr l => exact hx.2 l (not_not.mp (fun h => he (Or.inl h)))
  · intro x hx
    exact P.project_matching_coordinates id hOn (fun e he => by change e=.inr i at he; rwa [he]) x (hx.2 i rfl)

/-- Absent terminal chord: add one virtual foot while preserving all old edge
IDs. The old cycle extension vanishes on the whole label class. -/
theorem absent_foot_family {a : U} {c : C} (P : PairLift K (addFoot D a c) (.inr none) g)
    (hG : D.inside.Loopless) (conn : FullConnection D)
    (b : C) (hb : b≠c) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOld : ∀ e,K.key (.inr e)∈(P.wire.wire (addFootEmbedding e)).edges) :
    (∃ x,K.ok g x) ∧ cycle (merged D) ⊓ TripodView.zeroLabel D c ≤
      differenceSpan K.ok g := by
  let B := addFoot D a c
  let : Fintype (Kept B (none : Option F)) := Fintype.ofFinite _
  have hB := addFoot_fullConnection D a c conn
  obtain ⟨z,hz,hzf⟩ := native_foot_witness B hG hB (none : Option F) b hb
  obtain ⟨hne,hSpan⟩ := P.lifted_foot_pair hG hB b hb hu z hz hzf
  have hNew (e : E ⊕ F) : addFootEmbedding e ≠ (.inr none : E ⊕ Option F) := by
    cases e with
    | inl e => exact Sum.inl_ne_inr
    | inr f =>
      intro he
      have hh : (some f : Option F)=none := Sum.inr.inj he
      cases hh
  let L : ((E ⊕ F) → F₂) →ₗ[F₂] ((E ⊕ Option F) → F₂) := pushEdges addFootEmbedding
  have hz0 (z : (E ⊕ F) → F₂) : L z (.inr none)=0 :=
    pushEdges_outside addFootEmbedding z _ hNew
  refine ⟨hne,P.pullback_difference _ _ hSpan L ?_ (fun z _ => hz0 z) ?_⟩
  · intro z hz
    refine ⟨pushEdges_cycle addFootEmbedding _ _ (addFoot_merge_ends D a c) z hz.1,?_⟩
    intro e he
    cases e with
    | inl e => exact (he trivial).elim
    | inr f =>
      cases f with
      | none => exact (he (Or.inr rfl)).elim
      | some f =>
        have hc : (D.foot f).2=c := not_not.mp (fun h => he (Or.inl h))
        exact (pushEdges_at addFootEmbedding z (.inr f)).trans (hz.2 f hc)
  · intro z _
    rw [P.project_matching_coordinates addFootEmbedding (fun e _ => hOld e)
      (fun e h => (hNew e h).elim) (L z) (hz0 z)]
    funext e
    exact pushEdges_at addFootEmbedding z e

end
end Kuratowski.LabelContraction.PairLift

#print axioms Kuratowski.LabelContraction.native_foot_witness
#print axioms Kuratowski.LabelContraction.native_internal_witness
#print axioms Kuratowski.LabelContraction.PairLift.present_internal_family
#print axioms Kuratowski.LabelContraction.PairLift.absent_internal_family
#print axioms Kuratowski.LabelContraction.PairLift.present_foot_family
#print axioms Kuratowski.LabelContraction.PairLift.absent_foot_family

