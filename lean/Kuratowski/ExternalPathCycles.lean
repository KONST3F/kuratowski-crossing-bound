import Kuratowski.LabelContraction

/-! Interpreting retained fixed-edge cycles as genuine different-label paths, with
exact original edge supports, including two-edge paths through a single interior vertex. -/
namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F) (a : F)

def expandVertex (b : C) : Option U ↪ (U ⊕ C) where
  toFun x := x.elim (.inr b) .inl
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all

def expandEdges : Kept D a ↪ FullEdge (C:=C) (E:=E) (F:=F) where
  toFun := expandEdge D a
  inj' := by
    intro x y h
    apply Subtype.ext
    rcases x with ⟨x,hx⟩
    rcases y with ⟨y,hy⟩
    cases x <;> cases y <;> simp_all [expandEdge,Function.comp_def]

omit [LinearOrder C] in
theorem all_path_feet_equal (P : (kept D a).Path (some (D.foot a).1) none)
    (j : Fin P.length) (l : F) (hj : (P.edge j).val = .inr l)
    (i : Fin P.length) (l' : F) (hi : (P.edge i).val = .inr l') : l' = l := by
  have he := (retained_foot_at_end D a P i l' hi).trans (retained_foot_at_end D a P j l hj).symm
  have hh : i = j := Fin.ext (by have h := congrArg Fin.val he; change i.val+1=j.val+1 at h; omega)
  rw [hh,hj] at hi
  exact (Sum.inr.inj hi).symm

def expandAlternate (P : (kept D a).Path (some (D.foot a).1) none)
    (j : Fin P.length) (l : F) (hj : (P.edge j).val = .inr l) :
    (full D).Path (.inl (D.foot a).1) (.inr (D.foot l).2) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans (expandVertex (D.foot l).2)
  edge := P.edge.trans (expandEdges D a)
  first := congrArg (expandVertex (D.foot l).2) P.first
  last := congrArg (expandVertex (D.foot l).2) P.last
  adjacent := fun i => by
    have hh : (full D).ends (expandEdge D a (P.edge i)) =
      (expandVertex (D.foot l).2 ((kept D a).ends (P.edge i)).1,
       expandVertex (D.foot l).2 ((kept D a).ends (P.edge i)).2) := by
      cases he : (P.edge i).val with
      | inl e => simp only [expandEdge,kept,full,he,Sum.elim_inl]; rfl
      | inr l' =>
          rw [all_path_feet_equal D a P j l hj i l' he] at he
          simp only [expandEdge,kept,full,he,Sum.elim_inr,Function.comp_apply]
          rfl
    change (full D).Joins (expandEdge D a (P.edge i))
      (expandVertex (D.foot l).2 (P.vertex i.castSucc))
      (expandVertex (D.foot l).2 (P.vertex i.succ))
    unfold Graph.Joins
    rw [hh]
    have he := P.adjacent i
    rcases he with he | he <;> rw [he] <;> simp

@[simp] theorem expandAlternate_edges (P : (kept D a).Path (some (D.foot a).1) none)
    (j : Fin P.length) (l : F) (hj : (P.edge j).val = .inr l) :
    (expandAlternate D a P j l hj).edges = P.edges.map (expandEdges D a) := by
  change Finset.univ.map (P.edge.trans (expandEdges D a)) = _
  rw [Graph.Path.edges,Finset.map_map]

theorem expandAlternate_interior (P : (kept D a).Path (some (D.foot a).1) none)
    (j : Fin P.length) (l : F) (hj : (P.edge j).val = .inr l)
    {x : U ⊕ C} (h : (expandAlternate D a P j l hj).Interior x) :
    ∃ u, x = .inl u := by
  obtain ⟨i,_,hi,hx⟩ := h
  change expandVertex (D.foot l).2 (P.vertex i) = x at hx
  cases he : P.vertex i with
  | none => exact False.elim (hi (P.vertex.injective (he.trans P.last.symm)))
  | some u =>
      rw [he] at hx
      exact ⟨u,hx.symm⟩

private def legRank : U ⊕ C → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

def anchorLeg : Graph.Ramp (full D) legRank (.inr (D.foot a).2) (.inl (D.foot a).1) :=
  .cons (expandEdge D a (rootId D a)) (Or.inr rfl) (by change 0 < 1; decide) (.nil _)

/-- An alternate root path lifts to a genuine path between distinct original labels.
Its edge set is exactly the expanded kept-edge cycle set, including the anchor leg. -/
theorem labelled_trace_of_alternate [DecidableEq U] [DecidableEq E] [DecidableEq F]
    (P : (kept D a).Path (some (D.foot a).1) none)
    (hP : rootId D a ∉ P.edges) :
    ∃ (l : F) (Q : (full D).Path (.inr (D.foot a).2) (.inr (D.foot l).2)),
      (D.foot l).2 ≠ (D.foot a).2 ∧
      (∀ x, Q.Interior x → ∃ u, x = .inl u) ∧
      Q.edges = (insert (rootId D a) P.edges).map (expandEdges D a) := by
  obtain ⟨j,l,hj,hl,_⟩ := other_retained_foot D a P hP
  let T := expandAlternate D a P j l hj
  let R := (anchorLeg D a).toPath (by simp)
  have hR : R.length = 1 := rfl
  have hRedges : R.edges = {expandEdge D a (rootId D a)} := by
    rw [Graph.Ramp.path_edges]; exact Graph.Ramp.one_support _ _ _
  have hsmall (i : Fin (R.length+1)) : i = 0 ∨ i = Fin.last R.length := by
    have h := i.isLt
    by_cases hz : i.val = 0
    · exact Or.inl (Fin.ext hz)
    · apply Or.inr
      apply Fin.ext
      change i.val = R.length
      omega
  have hjoin : R.OnlyJoin T := by
    intro i k he
    rcases hsmall i with hi|hi
    · exfalso
      rw [hi,R.first] at he
      change (.inr (D.foot a).2 : U ⊕ C) = expandVertex (D.foot l).2 (P.vertex k) at he
      cases hh : P.vertex k with
      | none => rw [hh] at he; exact hl (Sum.inr.inj he.symm)
      | some x => rw [hh] at he; contradiction
    · exact ⟨hi,T.vertex.injective ((he.symm.trans (congrArg R.vertex hi)).trans
        (R.last.trans T.first.symm))⟩
  have hdis : Disjoint R.edges T.edges := by
    rw [hRedges,expandAlternate_edges]
    apply Finset.disjoint_left.mpr
    intro v hv h
    have hv' : v = expandEdge D a (rootId D a) := Finset.mem_singleton.mp hv
    obtain ⟨e,he,hv''⟩ := Finset.mem_map.mp h
    have hh : (expandEdges D a) e = (expandEdges D a) (rootId D a) := hv''.trans hv'
    exact hP (((expandEdges D a).injective hh) ▸ he)
  let Q := R.appendDisjoint T hjoin hdis
  refine ⟨l,Q,hl,?_,?_⟩
  · intro x hx
    rcases (R.appendDisjoint_interior T hjoin hdis _).mp hx with h|h|h
    · obtain ⟨i,hi,hj,_⟩ := h
      exact False.elim ((hsmall i).elim hi hj)
    · exact ⟨_,h⟩
    · exact expandAlternate_interior D a P j l hj h
  · rw [Graph.Path.appendDisjoint_edges,hRedges,expandAlternate_edges,Finset.map_insert,Finset.singleton_union]
    rfl

/-- The uncut merged graph J, before the other anchor-label feet are deleted. -/
def merged : Graph (Option U) (E ⊕ F) where
  ends
  | .inl e => (some (D.inside.ends e).1, some (D.inside.ends e).2)
  | .inr l => (some (D.foot l).1, none)

def keptEmbedding : Kept D a ↪ (E ⊕ F) := Function.Embedding.subtype _

def expandMerged : (E ⊕ F) ↪ FullEdge (C:=C) (E:=E) (F:=F) where
  toFun x := x.elim Sum.inl (Sum.inr ∘ Sum.inl)
  inj' := by intro x y h; cases x <;> cases y <;> simp_all [Function.comp_def]

def extendZero : (Kept D a → BinaryCycles.F₂) →ₗ[BinaryCycles.F₂]
    ((E ⊕ F) → BinaryCycles.F₂) where
  toFun x e := if h : keep D a e then x ⟨e,h⟩ else 0
  map_add' x y := by funext e; by_cases h : keep D a e <;> simp [h]
  map_smul' c x := by funext e; by_cases h : keep D a e <;> simp [h]

omit [LinearOrder C] in
theorem extendZero_boundary [DecidableEq U] [Fintype (E ⊕ F)] [Fintype (Kept D a)]
    (x : Kept D a → BinaryCycles.F₂) :
    BinaryCycles.boundary (merged D) (extendZero D a x) = BinaryCycles.boundary (kept D a) x := by
  let ks : Finset (E ⊕ F) := Finset.univ.map (keptEmbedding D a)
  change (∑ e, extendZero D a x e • BinaryCycles.edgeDir (merged D) e) = _
  calc
    _ = ∑ e ∈ ks, extendZero D a x e • BinaryCycles.edgeDir (merged D) e := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have hno : ¬ keep D a e := fun h =>
        he (Finset.mem_map.mpr ⟨⟨e,h⟩, Finset.mem_univ _,rfl⟩)
      simp [extendZero,hno]
    _ = _ := by
      rw [show ks = Finset.univ.map (keptEmbedding D a) by rfl,Finset.sum_map]
      change (∑ e : Kept D a, extendZero D a x e.val • BinaryCycles.edgeDir (merged D) e.val) =
        ∑ e, x e • BinaryCycles.edgeDir (kept D a) e
      apply Finset.sum_congr rfl
      intro e _
      have hdir : BinaryCycles.edgeDir (merged D) e.val = BinaryCycles.edgeDir (kept D a) e := by
        rcases e with ⟨ev,hk⟩
        cases ev <;> rfl
      simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk,
        dite_eq_left e.property, hdir]

omit [LinearOrder C] in
theorem kept_cycle_of_zero [DecidableEq U] [Fintype (E ⊕ F)] [Fintype (Kept D a)]
    (z : (E ⊕ F) → BinaryCycles.F₂) (hz : z ∈ BinaryCycles.cycle (merged D))
    (hzero : ∀ e, ¬ keep D a e → z e = 0) :
    ∃ x ∈ BinaryCycles.cycle (kept D a), extendZero D a x = z := by
  let x : Kept D a → BinaryCycles.F₂ := fun e => z e.val
  have he : extendZero D a x = z := by
    funext e
    by_cases h : keep D a e <;> simp [extendZero,h,x,hzero]
  refine ⟨x,?_ ,he⟩
  change BinaryCycles.boundary (kept D a) x = 0
  rw [← extendZero_boundary D a,he]
  exact hz

omit [LinearOrder C] in
theorem extendZero_indicator [DecidableEq (Kept D a)] [DecidableEq (E ⊕ F)]
    (S : Finset (Kept D a)) :
    extendZero D a (BinaryCycles.indicator S) =
      BinaryCycles.indicator (S.map (keptEmbedding D a)) := by
  funext e
  by_cases he : keep D a e
  · have hm : e ∈ S.map (keptEmbedding D a) ↔ (⟨e,he⟩ : Kept D a) ∈ S := by
      constructor
      · intro hv
        obtain ⟨v,hv,heq⟩ := Finset.mem_map.mp hv
        exact (Subtype.ext heq : v = ⟨e,he⟩) ▸ hv
      · intro hv
        exact Finset.mem_map.mpr ⟨⟨e,he⟩,hv,rfl⟩
    simp [extendZero,he,BinaryCycles.indicator,hm]
  · have hm : e ∉ S.map (keptEmbedding D a) := by
      intro hv
      obtain ⟨v,_,heq⟩ := Finset.mem_map.mp hv
      exact he ((show v.val = e from heq) ▸ v.property)
    simp [extendZero,he,BinaryCycles.indicator,hm]

/-- A generator here is represented by an actual different-label external path through
the anchor leg. Its support is indexed by the genuine uncut merged edges. -/
def LabelTrace [DecidableEq (E ⊕ F)] : Set ((E ⊕ F) → BinaryCycles.F₂) :=
  {z | ∃ (l : F) (Q : (full D).Path (.inr (D.foot a).2) (.inr (D.foot l).2))
      (S : Finset (E ⊕ F)), (D.foot l).2 ≠ (D.foot a).2 ∧
        (∀ x, Q.Interior x → ∃ u, x = .inl u) ∧
        (.inr a : E ⊕ F) ∈ S ∧ Q.edges = S.map (expandMerged (C:=C)) ∧
        z = BinaryCycles.indicator S}

/-- C3.2 spanning direction in the actual original edge coordinates. -/
theorem c3_2_external_span [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C]
    [DecidableEq (E ⊕ F)] [DecidableEq (Kept D a)] [Fintype (E ⊕ F)] [Fintype (Kept D a)]
    (hG : D.inside.Loopless) (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (hin : ∀ x y, x ≠ y → Nonempty (D.inside.Path x y))
    (z : (E ⊕ F) → BinaryCycles.F₂) (hz : z ∈ BinaryCycles.cycle (merged D))
    (hzero : ∀ e, ¬ keep D a e → z e = 0) :
    z ∈ Submodule.span BinaryCycles.F₂ (LabelTrace D a) := by
  obtain ⟨x,hx,he⟩ := kept_cycle_of_zero D a z hz hzero
  have hK := kept_root_cycles_span D a hG conn b hb hin
  rw [← hK] at hx
  have hm : z ∈ (BinaryCycles.fixedEdgeCycles (kept D a) (rootId D a)).map (extendZero D a) :=
    ⟨x,hx,he⟩
  unfold BinaryCycles.fixedEdgeCycles at hm
  rw [Submodule.map_span] at hm
  apply Submodule.span_mono _ hm
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  obtain ⟨l,Q,hl,hQ,hEq⟩ := labelled_trace_of_alternate D a P hP
  let S := (insert (rootId D a) P.edges).map (keptEmbedding D a)
  refine ⟨l,Q,S,hl,hQ,?_,?_,extendZero_indicator D a _⟩
  · exact Finset.mem_map.mpr ⟨rootId D a, Finset.mem_insert_self _ _,rfl⟩
  · rw [hEq,show S = _ by rfl,Finset.map_map]
    have hemb : expandEdges D a = (keptEmbedding D a).trans (expandMerged (C:=C)) := by ext e; rfl
    rw [hemb]
    congr 1
    ext e
    simp only [Finset.mem_insert]
    rfl

/-- The subspace of uncut edge coordinates vanishing on the deleted legs. -/
def zeroDeleted : Submodule BinaryCycles.F₂ ((E ⊕ F) → BinaryCycles.F₂) where
  carrier := {x | ∀ e, ¬ keep D a e → x e = 0}
  zero_mem' := by intro e _; rfl
  add_mem' := by
    intro x y hx hy e h
    change x e + y e = 0
    rw [hx e h,hy e h,add_zero]
  smul_mem' c x hx := by intro e h; change c * x e = 0; rw [hx e h,mul_zero]

def mappedDir (e : FullEdge (C:=C) (E:=E) (F:=F)) [DecidableEq U] : Option U → BinaryCycles.F₂ :=
  BinaryCycles.atom (contract ((full D).ends e).1) +
  BinaryCycles.atom (contract ((full D).ends e).2)

theorem mappedDir_of_merged [DecidableEq U] (e : E ⊕ F) :
    mappedDir D (expandMerged (C:=C) e) = BinaryCycles.edgeDir (merged D) e := by
  cases e <;> rfl

theorem mappedDir_joins [DecidableEq U] (e : FullEdge (C:=C) (E:=E) (F:=F))
    {s t : U ⊕ C} (h : (full D).Joins e s t) :
    mappedDir D e = BinaryCycles.atom (contract s) + BinaryCycles.atom (contract t) := by
  rcases h with h | h <;> simp [mappedDir,h,add_comm]

theorem external_trace_in_cycle [DecidableEq U] [DecidableEq (E ⊕ F)] [Fintype (E ⊕ F)]
    {z : (E ⊕ F) → BinaryCycles.F₂} (hz : z ∈ LabelTrace D a) :
    z ∈ BinaryCycles.cycle (merged D) ⊓ zeroDeleted D a := by
  obtain ⟨l,Q,S,hLabel,hInter,hRoot,hSupport,rfl⟩ := hz
  constructor
  · change BinaryCycles.boundary (merged D) (BinaryCycles.indicator S) = 0
    rw [BinaryCycles.boundary_indicator]
    calc
      _ = ∑ e ∈ Q.edges, mappedDir D e := by
        rw [hSupport,Finset.sum_map]
        apply Finset.sum_congr rfl
        intro e _
        exact (mappedDir_of_merged D e).symm
      _ = ∑ i : Fin Q.length,
          (BinaryCycles.atom (contract (Q.vertex i.castSucc)) +
           BinaryCycles.atom (contract (Q.vertex i.succ))) := by
        rw [Graph.Path.edges,Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        exact mappedDir_joins D _ (Q.adjacent i)
      _ = 0 := by
        have h := BinaryCycles.sum_path_endpoints
          (W := Option U → BinaryCycles.F₂) TripodRank.add_self_char_two
          (fun i : Fin (Q.length+1) => BinaryCycles.atom (contract (Q.vertex i)))
        rw [Q.first,Q.last] at h
        exact h.trans (TripodRank.add_self_char_two _)
  · intro j h
    apply dite_eq_right
    intro hm
    cases j with
    | inl e => exact h trivial
    | inr j =>
        have hjLabel : (D.foot j).2 = (D.foot a).2 := by
          by_contra hn
          exact h (Or.inl hn)
        have hjEdge : expandMerged (C:=C) (.inr j : E ⊕ F) ∈ Q.edges :=
          hSupport.symm ▸ (Finset.mem_map.mpr ⟨_,hm,rfl⟩)
        have haEdge : expandMerged (C:=C) (.inr a : E ⊕ F) ∈ Q.edges :=
          hSupport.symm ▸ (Finset.mem_map.mpr ⟨_,hRoot,rfl⟩)
        have hjIncident : (full D).Incident (expandMerged (C:=C) (.inr j : E ⊕ F)) (.inr (D.foot a).2) :=
          Or.inr (congrArg Sum.inr hjLabel)
        have he := Q.initial_incident_unique hjEdge haEdge hjIncident (Or.inr rfl)
        exact h (Or.inr (Sum.inr.inj (expandMerged.injective he)))

theorem c3_2_external_span_eq [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C]
    [DecidableEq (E ⊕ F)] [DecidableEq (Kept D a)] [Fintype (E ⊕ F)] [Fintype (Kept D a)]
    (hG : D.inside.Loopless) (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (hin : ∀ x y, x ≠ y → Nonempty (D.inside.Path x y)) :
    Submodule.span BinaryCycles.F₂ (LabelTrace D a) =
      BinaryCycles.cycle (merged D) ⊓ zeroDeleted D a := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    exact external_trace_in_cycle D a hz
  · intro z hz
    exact c3_2_external_span D a hG conn b hb hin z hz.1 hz.2

end
end Kuratowski.LabelContraction
