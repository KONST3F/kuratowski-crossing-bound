import Kuratowski.PhysicalTripod
namespace Kuratowski.LabelContraction.PhysicalTripod
open scoped Classical
noncomputable section
open BinaryCycles TripodRank.Gram
universe u v e w u' v' e' w' e₀ w₀
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable {K : TripodView D D'}
variable [Fintype (E ⊕ F)] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))]
variable (P : PhysicalTripod K)

private theorem third_else (g i j k : Fin 3) (hi : i≠g) (hj : j≠g)
    (hij : i≠j) (hk : k≠g) : k=i ∨ k=j := by
  by_contra hn
  have hn₀ : k≠i := fun h => hn (Or.inl h)
  have hn₁ : k≠j := fun h => hn (Or.inr h)
  have hv₀ : i.val≠g.val := fun h => hi (Fin.ext h)
  have hv₁ : j.val≠g.val := fun h => hj (Fin.ext h)
  have hv₂ : i.val≠j.val := fun h => hij (Fin.ext h)
  have hv₃ : k.val≠g.val := fun h => hk (Fin.ext h)
  have hv₄ : k.val≠i.val := fun h => hn₀ (Fin.ext h)
  have hv₅ : k.val≠j.val := fun h => hn₁ (Fin.ext h)
  have a := g.isLt
  have b := i.isLt
  have c := j.isLt
  have d := k.isLt
  omega

theorem present_pair (f : E ⊕ F) (i j g : Fin 3)
    (hi : i≠g) (hj : j≠g) (hij : i≠j)
    (hadj : (full D).Joins (expandMerged f) (P.ends i) (P.ends j))
    (hne : contract (P.ends i)≠contract (P.ends j)) :
    ∃ B : PairLift K D f g,
      (∀ e,e≠f → K.key (.inr e)∈(B.wire.wire e).edges) ∧ K.key (.inr f)∉B.wire.edges := by
  obtain ⟨Q⟩ := P.cable_exists D f i j hadj hne
  let R := K.old.replaceWire f Q.mergedPath Q.merged_avoid
    (fun e _ x _ => merged_wire_no_interior (K:=K) e x) (fun e _ => Q.merged_disjoint e)
  let T := P.oldFull.replaceWire (expandMerged f) Q.fullPath Q.full_avoid
    (fun e _ x _ => Graph.Path.one_no_interior _ (P.full_one e)) (fun e _ => Q.full_disjoint e)
  have hr : R.wire f=Q.mergedPath := Subdivision.replaceWire_here _ _ _ _ _ _
  have ht : T.wire (expandMerged f)=Q.fullPath := Subdivision.replaceWire_here _ _ _ _ _ _
  have hOld (e : E ⊕ F) (he : e≠f) : (R.wire e).edges={K.key (.inr e)} := by
    have hh : R.wire e=K.old.wire e := Subdivision.replaceWire_there _ _ _ he _ _ _ _
    exact (congrArg Graph.Path.edges hh).trans (K.old_one e)
  have hrE : (R.wire f).edges={K.key (.inl i),K.key (.inl j)} :=
    (congrArg Graph.Path.edges hr).trans Q.merged_support
  have htE : (T.wire (expandMerged f)).edges=Q.fullPath.edges := congrArg Graph.Path.edges ht
  have hWire (e : E ⊕ F) : (T.wire (expandMerged e)).edges =
      (R.wire e).edges.map (expandMerged (C:=C')) := by
    by_cases he : e=f
    · subst e
      rw [htE,Q.support_match]
      exact congrArg (fun T => T.map (expandMerged (C:=C'))) (Q.merged_support.trans hrE.symm)
    · have he' : (expandMerged (C:=C)) e≠expandMerged f := fun h => he (expandMerged.injective h)
      have hh : T.wire (expandMerged e)=P.oldFull.wire (expandMerged e) :=
        Subdivision.replaceWire_there _ _ _ he' _ _ _ _
      have hn : R.wire e=K.old.wire e := Subdivision.replaceWire_there _ _ _ he _ _ _ _
      exact (congrArg Graph.Path.edges hh).trans ((P.wire_match e).trans
        (congrArg (fun T => T.map (expandMerged (C:=C'))) (congrArg Graph.Path.edges hn).symm))
  have hClean : ∀ z∈CleanTrace D,R.copyEdges z∈CleanTrace D' :=
    clean_trace_lift_of_full_subdivision D D' T R P.label P.labels_fixed P.labels_onto hWire
  have on (k : Fin 3) (hk : k≠g) : K.key (.inl k)∈(R.wire f).edges := by
    rw [hrE]
    rcases third_else g i j k hi hj hij hk with rfl|rfl <;> simp
  have off : K.key (.inl g)∉R.edges := by
    intro he
    obtain ⟨l,hl⟩ := (R.mem_edges _).mp he
    by_cases hf : l=f
    · subst l
      rw [hrE] at hl
      rcases Finset.mem_insert.mp hl with h|h
      · exact hi (Sum.inl.inj (K.key.injective h)).symm
      · exact hj (Sum.inl.inj (K.key.injective (Finset.mem_singleton.mp h))).symm
    · rw [hOld _ hf] at hl
      have hh := K.key.injective (Finset.mem_singleton.mp hl)
      contradiction
  let PL : PairLift K D f g := ⟨R,hClean,on,off⟩
  refine ⟨PL,?_,?_⟩
  · intro l hl
    change K.key (.inr l)∈(R.wire l).edges
    rw [hOld _ hl]
    simp
  · change K.key (.inr f)∉R.edges
    intro he
    obtain ⟨l,hl⟩ := (R.mem_edges _).mp he
    by_cases hf : l=f
    · subst l
      rw [hrE] at hl
      rcases Finset.mem_insert.mp hl with h|h
      · have hh := K.key.injective h
        contradiction
      · have hh := K.key.injective (Finset.mem_singleton.mp h)
        contradiction
    · rw [hOld _ hf] at hl
      exact hf (Sum.inr.inj (K.key.injective (Finset.mem_singleton.mp hl))).symm

/-- Exact ID extension by a single source chord in both old models. -/
structure ChordLayout {E₀ : Type e₀} {F₀ : Type w₀} (B : Frame U C E₀ F₀) (f : E₀ ⊕ F₀) where
  inc : (E ⊕ F) ↪ (E₀ ⊕ F₀)
  fullInc : FullEdge (C:=C) (E:=E) (F:=F) ↪ FullEdge (C:=C) (E:=E₀) (F:=F₀)
  no_real : ∀ e,inc e≠f
  no_full : ∀ e,fullInc e≠expandMerged f
  pre_real : ∀ l,l≠f → ∃ e,inc e=l
  pre_full : ∀ l,l≠expandMerged f → ∃ e,fullInc e=l
  ends_real : ∀ e,(merged B).ends (inc e)=(merged D).ends e
  ends_full : ∀ e,(full B).ends (fullInc e)=(full D).ends e
  commute : ∀ e,fullInc (expandMerged e)=expandMerged (inc e)

theorem absent_pair {E₀ : Type e₀} {F₀ : Type w₀} [Fintype (E₀ ⊕ F₀)]
    (B : Frame U C E₀ F₀) (f : E₀ ⊕ F₀) (L : ChordLayout (D:=D) B f) (i j g : Fin 3)
    (hi : i≠g) (hj : j≠g) (hij : i≠j)
    (hadj : (full B).Joins (expandMerged f) (P.ends i) (P.ends j))
    (hne : contract (P.ends i)≠contract (P.ends j)) :
    ∃ PL : PairLift K B f g,∀ e,K.key (.inr e)∈(PL.wire.wire (L.inc e)).edges := by
  obtain ⟨Q⟩ := P.cable_exists B f i j hadj hne
  let R := K.old.insertWire L.inc f L.no_real L.pre_real L.ends_real Q.mergedPath Q.merged_avoid
    (fun e x _ => merged_wire_no_interior (K:=K) e x) Q.merged_disjoint
  let T := P.oldFull.insertWire L.fullInc (expandMerged f) L.no_full L.pre_full L.ends_full
    Q.fullPath Q.full_avoid (fun e x _ => Graph.Path.one_no_interior _ (P.full_one e)) Q.full_disjoint
  have hr : R.wire f=Q.mergedPath := Subdivision.insertWire_here _ _ _ _ _ _ _ _ _ _
  have ht : T.wire (expandMerged f)=Q.fullPath := Subdivision.insertWire_here _ _ _ _ _ _ _ _ _ _
  have hrOld (e : E ⊕ F) : (R.wire (L.inc e)).edges={K.key (.inr e)} :=
    (Subdivision.insertWire_there_edges _ _ _ _ _ _ _ _ _ _ e).trans (K.old_one e)
  have hrE : (R.wire f).edges={K.key (.inl i),K.key (.inl j)} :=
    (congrArg Graph.Path.edges hr).trans Q.merged_support
  have htE : (T.wire (expandMerged f)).edges=Q.fullPath.edges := congrArg Graph.Path.edges ht
  have hWire (e : E₀ ⊕ F₀) : (T.wire (expandMerged e)).edges =
      (R.wire e).edges.map (expandMerged (C:=C')) := by
    by_cases he : e=f
    · subst e
      rw [htE,Q.support_match]
      exact congrArg (fun T => T.map (expandMerged (C:=C'))) (Q.merged_support.trans hrE.symm)
    obtain ⟨l,rfl⟩ := L.pre_real e he
    rw [← L.commute]
    change ((P.oldFull.insertWire _ _ _ _ _ _ _ _ _).wire (L.fullInc (expandMerged l))).edges =
      ((K.old.insertWire _ _ _ _ _ _ _ _ _).wire (L.inc l)).edges.map _
    rw [Subdivision.insertWire_there_edges,Subdivision.insertWire_there_edges,P.wire_match]
  have hClean : ∀ z∈CleanTrace B,R.copyEdges z∈CleanTrace D' :=
    clean_trace_lift_of_full_subdivision B D' T R P.label P.labels_fixed P.labels_onto hWire
  have on (k : Fin 3) (hk : k≠g) : K.key (.inl k)∈(R.wire f).edges := by
    rw [hrE]
    rcases third_else g i j k hi hj hij hk with rfl|rfl <;> simp
  have off : K.key (.inl g)∉R.edges := by
    intro he
    obtain ⟨l,hl⟩ := (R.mem_edges _).mp he
    by_cases hf : l=f
    · subst l
      rw [hrE] at hl
      rcases Finset.mem_insert.mp hl with h|h
      · exact hi (Sum.inl.inj (K.key.injective h)).symm
      · exact hj (Sum.inl.inj (K.key.injective (Finset.mem_singleton.mp h))).symm
    · obtain ⟨e,rfl⟩ := L.pre_real l hf
      rw [hrOld] at hl
      have hh := K.key.injective (Finset.mem_singleton.mp hl)
      contradiction
  refine ⟨⟨R,hClean,on,off⟩,?_⟩
  intro l
  change K.key (.inr l)∈(R.wire (L.inc l)).edges
  rw [hrOld]
  simp

def internalChordLayout (D : Frame U C E F) (a b : U) :
    ChordLayout (D:=D) (addInternal D a b) (.inl none) where
  inc := addInternalEmbedding
  fullInc := addInternalFullEmbedding
  no_real := fun e => by
    cases e with
    | inl e =>
      intro h
      have hh : (some e : Option E)=none := Sum.inl.inj h
      cases hh
    | inr e => exact Sum.inr_ne_inl
  no_full := fun e => by
    cases e with
    | inl e =>
      intro h
      have hh : (some e : Option E)=none := Sum.inl.inj h
      cases hh
    | inr e => exact Sum.inr_ne_inl
  pre_real := fun e he => by
    cases e with
    | inl e =>
      cases e with
      | none => exact (he rfl).elim
      | some e => exact ⟨.inl e,rfl⟩
    | inr f => exact ⟨.inr f,rfl⟩
  pre_full := fun e he => by
    cases e with
    | inl e =>
      cases e with
      | none => exact (he rfl).elim
      | some e => exact ⟨.inl e,rfl⟩
    | inr f => exact ⟨.inr f,rfl⟩
  ends_real := addInternal_merge_ends D a b
  ends_full := addInternal_full_ends D a b
  commute := fun e => by cases e <;> rfl

def footChordLayout (D : Frame U C E F) (a : U) (c : C) :
    ChordLayout (D:=D) (addFoot D a c) (.inr none) where
  inc := addFootEmbedding
  fullInc := addFootFullEmbedding
  no_real := fun e => by
    cases e with
    | inl e => exact Sum.inl_ne_inr
    | inr e =>
      intro h
      have hh : (some e : Option F)=none := Sum.inr.inj h
      cases hh
  no_full := fun e => by
    cases e with
    | inl e => exact Sum.inl_ne_inr
    | inr e =>
      cases e with
      | inl f =>
        intro h
        have hh : (some f : Option F)=none := Sum.inl.inj (Sum.inr.inj h)
        cases hh
      | inr c =>
        intro h
        have hh : (Sum.inr c : Option F ⊕ {p : C×C // p.1<p.2})=.inl none := Sum.inr.inj h
        contradiction
  pre_real := fun e he => by
    cases e with
    | inl e => exact ⟨.inl e,rfl⟩
    | inr e =>
      cases e with
      | none => exact (he rfl).elim
      | some f => exact ⟨.inr f,rfl⟩
  pre_full := fun e he => by
    cases e with
    | inl e => exact ⟨.inl e,rfl⟩
    | inr e =>
      cases e with
      | inl f =>
        cases f with
        | none => exact (he rfl).elim
        | some f => exact ⟨.inr (.inl f),rfl⟩
      | inr c => exact ⟨.inr (.inr c),rfl⟩
  ends_real := addFoot_merge_ends D a c
  ends_full := addFoot_full_ends D a c
  commute := fun e => by cases e <;> rfl

omit [Fintype (E ⊕ F)] in
/-- The terminal-terminal mode is witnessed by the two actual new feet, with
no old edge in its native path. -/
theorem label_label_mode (i j g : Fin 3) (hi : i≠g) (hj : j≠g) (hij : i≠j)
    (c d : C) (hc : P.ends i=.inr c) (hd : P.ends j=.inr d) : K.ok g 0 := by
  have hne : P.ends i≠P.ends j := fun h => hij (P.ends.injective h)
  obtain ⟨Q,hQ,hQi⟩ := Graph.Path.two_edge_cable
    (fun h => hne (P.oldFull.branch.injective h))
    (P.full_center_fresh (P.ends i)) (P.full_center_fresh (P.ends j))
    _ _ (P.spoke i) (P.spoke j).symm
  let T : Finset (E' ⊕ F') := {K.key (.inl i),K.key (.inl j)}
  have hc' : P.oldFull.branch (P.ends i)=.inr (P.label c) := hc ▸ P.labels_fixed c
  have hd' : P.oldFull.branch (P.ends j)=.inr (P.label d) := hd ▸ P.labels_fixed d
  let Q' := Q.adjust hc' hd'
  have hSup : Q'.edges=T.map (expandMerged (C:=C')) := by
    rw [show Q'.edges=Q.edges from Graph.Path.adjust_edges _ _ _,show T=_ by rfl,
      Finset.map_insert,Finset.map_singleton]
    ext e
    rw [hQ]
    simp only [Finset.mem_insert]
  have hclean : indicator T∈CleanTrace D' := by
    refine ⟨_,_,Q',T,?_,hSup,rfl⟩
    intro x hx
    exact ⟨K.center,(hQi x).mp ((Graph.Path.adjust_interior _ _ _ _).mp hx)⟩
  refine ⟨indicator T,hclean,?_,?_⟩
  · intro k
    by_cases h : k=g
    · subst k
      simp [indicator,T,pattern,hi.symm,hj.symm]
    · rcases third_else g i j k hi hj hij h with rfl|rfl <;> simp [indicator,T,pattern,h]
  · intro e
    simp [indicator,T]

end
end Kuratowski.LabelContraction.PhysicalTripod

#print axioms Kuratowski.LabelContraction.PhysicalTripod.present_pair
#print axioms Kuratowski.LabelContraction.PhysicalTripod.absent_pair
#print axioms Kuratowski.LabelContraction.PhysicalTripod.label_label_mode

