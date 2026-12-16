import Kuratowski.ChordSubdivisions

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
open BinaryCycles
universe u v e w u' v' e' w' e₀ w₀
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable (K : TripodView D D')

/-- The actual full and fused presentations of a native tripod insertion.
Each new spoke is an actual edge, and its original endpoint is a branch vertex
of the old subdivision. No trace/rank property is required. -/
structure PhysicalTripod [Fintype (FullEdge (C:=C) (E:=E) (F:=F))] where
  oldFull : Subdivision (full D) (full D')
  label : C → C'
  labels_fixed : ∀ c,oldFull.branch (.inr c)=.inr (label c)
  labels_onto : Function.Surjective label
  branches_match : ∀ x : U ⊕ C,K.old.branch (contract x)=contract (oldFull.branch x)
  wire_match : ∀ e : E ⊕ F,(oldFull.wire (expandMerged e)).edges =
    (K.old.wire e).edges.map (expandMerged (C:=C'))
  full_one : ∀ j,(oldFull.wire j).length=1
  full_center_fresh : ∀ x : U ⊕ C,oldFull.branch x≠.inl K.center
  merged_center_fresh : ∀ x : Option U,K.old.branch x≠.some K.center
  full_spoke_fresh : ∀ i,(expandMerged (C:=C') (K.key (.inl i)))∉oldFull.edges
  ends : Fin 3 ↪ (U ⊕ C)
  spoke : ∀ i,(full D').Joins (expandMerged (C:=C') (K.key (.inl i)))
    (oldFull.branch (ends i)) (.inl K.center)

namespace PhysicalTripod
variable [Fintype (E ⊕ F)] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))]
variable {K} (P : PhysicalTripod K)

omit [Fintype (E ⊕ F)] in
theorem merged_spoke (i : Fin 3) : (merged D').Joins (K.key (.inl i))
    (K.old.branch (contract (P.ends i))) (.some K.center) := by
  rw [P.branches_match]
  have h := P.spoke i
  have he : (merged D').ends (K.key (.inl i)) =
    (contract ((full D').ends (expandMerged (C:=C') (K.key (.inl i)))).1,
     contract ((full D').ends (expandMerged (C:=C') (K.key (.inl i)))).2) := by
    cases K.key (.inl i) <;> rfl
  change _ ∨ _ at h ⊢
  rcases h with h|h
  · exact Or.inl (he.trans (congrArg (fun p : (U' ⊕ C') × (U' ⊕ C') =>
      (contract p.1,contract p.2)) h))
  · exact Or.inr (he.trans (congrArg (fun p : (U' ⊕ C') × (U' ⊕ C') =>
      (contract p.1,contract p.2)) h))

omit [LinearOrder C] [LinearOrder C'] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))] in
theorem merged_spoke_fresh (i : Fin 3) : K.key (.inl i)∉K.old.edges := by
  intro hi
  obtain ⟨j,hj⟩ := (K.old.mem_edges _).mp hi
  rw [K.old_one] at hj
  have hh := K.key.injective (Finset.mem_singleton.mp hj)
  contradiction

omit [LinearOrder C] [LinearOrder C'] [Fintype (E ⊕ F)] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))] in
theorem merged_wire_no_interior (e : E ⊕ F) (x : Option U') :
    ¬ (K.old.wire e).Interior x := by
  have he : (K.old.wire e).length=1 := by
    have hh := Finset.card_map (s:=Finset.univ) ((K.old.wire e).edge)
    change (K.old.wire e).edges.card = _ at hh
    rwa [K.old_one,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,eq_comm] at hh
  exact Graph.Path.one_no_interior _ he

/-- Two genuine ways of reading the same physical pair of tripod spokes. -/
structure Cable {E₀ : Type e₀} {F₀ : Type w₀}
    (B : Frame U C E₀ F₀) (f : E₀ ⊕ F₀) (i j : Fin 3) where
  fullPath : (full D').Path (P.oldFull.branch ((full B).ends (expandMerged f)).1)
    (P.oldFull.branch ((full B).ends (expandMerged f)).2)
  mergedPath : (merged D').Path (K.old.branch ((merged B).ends f).1)
    (K.old.branch ((merged B).ends f).2)
  full_support : fullPath.edges=
    {expandMerged (C:=C') (K.key (.inl i)),expandMerged (C:=C') (K.key (.inl j))}
  merged_support : mergedPath.edges={K.key (.inl i),K.key (.inl j)}
  full_inside : ∀ x,fullPath.Interior x → x=.inl K.center
  merged_inside : ∀ x,mergedPath.Interior x → x=.some K.center

omit [Fintype (E ⊕ F)] in
theorem cable_exists {E₀ : Type e₀} {F₀ : Type w₀}
    (B : Frame U C E₀ F₀) (f : E₀ ⊕ F₀) (i j : Fin 3)
    (hadj : (full B).Joins (expandMerged f) (P.ends i) (P.ends j))
    (hne : contract (P.ends i)≠contract (P.ends j)) : Nonempty (P.Cable B f i j) := by
  have hne' : P.ends i≠P.ends j := fun h => hne (congrArg contract h)
  obtain ⟨Q,hQ,hQi⟩ := Graph.Path.two_edge_cable
    (fun h => hne' (P.oldFull.branch.injective h))
    (P.full_center_fresh (P.ends i)) (P.full_center_fresh (P.ends j))
    _ _ (P.spoke i) (P.spoke j).symm
  obtain ⟨R,hR,hRi⟩ := Graph.Path.two_edge_cable
    (fun h => hne (K.old.branch.injective h))
    (P.merged_center_fresh (contract (P.ends i))) (P.merged_center_fresh (contract (P.ends j)))
    _ _ (P.merged_spoke i) (P.merged_spoke j).symm
  have hQ' : Q.edges = {expandMerged (C:=C') (K.key (.inl i)),expandMerged (C:=C') (K.key (.inl j))} := by
    ext e
    rw [hQ]
    simp only [Finset.mem_insert]
  have hR' : R.edges = {K.key (.inl i),K.key (.inl j)} := by
    ext e
    rw [hR]
    simp only [Finset.mem_insert]
  have eqEnds : (merged B).ends f =
      (contract ((full B).ends (expandMerged f)).1,contract ((full B).ends (expandMerged f)).2) := by
    cases f <;> rfl
  rcases hadj with h|h
  · have h₁ := congrArg (fun a : (U ⊕ C) × (U ⊕ C) => P.oldFull.branch a.1) h
    have h₂ := congrArg (fun a : (U ⊕ C) × (U ⊕ C) => P.oldFull.branch a.2) h
    have h₃ : K.old.branch ((merged B).ends f).1=K.old.branch (contract (P.ends i)) :=
      congrArg (fun a : Option U × Option U => K.old.branch a.1)
        (eqEnds.trans (congrArg (fun a : (U ⊕ C) × (U ⊕ C) => (contract a.1,contract a.2)) h))
    have h₄ : K.old.branch ((merged B).ends f).2=K.old.branch (contract (P.ends j)) :=
      congrArg (fun a : Option U × Option U => K.old.branch a.2)
        (eqEnds.trans (congrArg (fun a : (U ⊕ C) × (U ⊕ C) => (contract a.1,contract a.2)) h))
    exact ⟨⟨Q.adjust h₁.symm h₂.symm,R.adjust h₃.symm h₄.symm,
      (Graph.Path.adjust_edges _ _ _).trans hQ',(Graph.Path.adjust_edges _ _ _).trans hR',
      fun x hx => (hQi x).mp ((Graph.Path.adjust_interior _ _ _ _).mp hx),
      fun x hx => (hRi x).mp ((Graph.Path.adjust_interior _ _ _ _).mp hx)⟩⟩
  · have h₁ := congrArg (fun a : (U ⊕ C) × (U ⊕ C) => P.oldFull.branch a.1) h
    have h₂ := congrArg (fun a : (U ⊕ C) × (U ⊕ C) => P.oldFull.branch a.2) h
    have h₃ : K.old.branch ((merged B).ends f).1=K.old.branch (contract (P.ends j)) :=
      congrArg (fun a : Option U × Option U => K.old.branch a.1)
        (eqEnds.trans (congrArg (fun a : (U ⊕ C) × (U ⊕ C) => (contract a.1,contract a.2)) h))
    have h₄ : K.old.branch ((merged B).ends f).2=K.old.branch (contract (P.ends i)) :=
      congrArg (fun a : Option U × Option U => K.old.branch a.2)
        (eqEnds.trans (congrArg (fun a : (U ⊕ C) × (U ⊕ C) => (contract a.1,contract a.2)) h))
    exact ⟨⟨Q.reverse.adjust h₁.symm h₂.symm,R.reverse.adjust h₃.symm h₄.symm,
      (Graph.Path.adjust_edges _ _ _).trans ((Graph.Path.reverse_edges _).trans hQ'),
      (Graph.Path.adjust_edges _ _ _).trans ((Graph.Path.reverse_edges _).trans hR'),
      fun x hx => (hQi x).mp ((Graph.Path.reverse_interior _ _).mp ((Graph.Path.adjust_interior _ _ _ _).mp hx)),
      fun x hx => (hRi x).mp ((Graph.Path.reverse_interior _ _).mp ((Graph.Path.adjust_interior _ _ _ _).mp hx))⟩⟩

namespace Cable
variable {E₀ : Type e₀} {F₀ : Type w₀} {B : Frame U C E₀ F₀} {f : E₀ ⊕ F₀} {i j : Fin 3}
variable {P} (Q : P.Cable B f i j)

omit [Fintype (E ⊕ F)] in
theorem support_match : Q.fullPath.edges=Q.mergedPath.edges.map (expandMerged (C:=C')) := by
  rw [Q.full_support,Q.merged_support,Finset.map_insert,Finset.map_singleton]

omit [Fintype (E ⊕ F)] in
theorem full_avoid (a : U ⊕ C) : ¬ Q.fullPath.Interior (P.oldFull.branch a) :=
  fun h => P.full_center_fresh a (Q.full_inside _ h)
omit [Fintype (E ⊕ F)] in
theorem merged_avoid (a : Option U) : ¬ Q.mergedPath.Interior (K.old.branch a) :=
  fun h => P.merged_center_fresh a (Q.merged_inside _ h)

omit [Fintype (E ⊕ F)] in
theorem full_disjoint (e : FullEdge (C:=C) (E:=E) (F:=F)) :
    Disjoint Q.fullPath.edges (P.oldFull.wire e).edges := by
  rw [Q.full_support]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact P.full_spoke_fresh i ((P.oldFull.mem_edges _).mpr ⟨e,hy⟩)
  · obtain rfl := Finset.mem_singleton.mp hx
    exact P.full_spoke_fresh j ((P.oldFull.mem_edges _).mpr ⟨e,hy⟩)

theorem merged_disjoint (e : E ⊕ F) :
    Disjoint Q.mergedPath.edges (K.old.wire e).edges := by
  rw [Q.merged_support]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact merged_spoke_fresh (K:=K) i ((K.old.mem_edges _).mpr ⟨e,hy⟩)
  · obtain rfl := Finset.mem_singleton.mp hx
    exact merged_spoke_fresh (K:=K) j ((K.old.mem_edges _).mpr ⟨e,hy⟩)

end Cable
end PhysicalTripod
end
end Kuratowski.LabelContraction

#print axioms Kuratowski.LabelContraction.PhysicalTripod.cable_exists

