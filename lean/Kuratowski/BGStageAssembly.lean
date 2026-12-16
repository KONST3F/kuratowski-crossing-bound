import Kuratowski.BGSlices
import Mathlib.Data.Fintype.Option

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
variable {G : Graph V E} {H : Graph U L}

def insertOldWire (D : Subdivision H G) {a b : U}
    (p : G.Path (D.branch a) (D.branch b))
    (hfresh : ∀ v, p.Interior v → ¬subdividedUses D v)
    (hdis : ∀ j, Disjoint p.edges (D.wire j).edges) : Subdivision (H.addVirtual a b) G where
  branch := D.branch
  wire := fun e => match e with
    | none => p
    | some j => D.wire j
  interior_avoids_branch := by
    intro e j h
    cases e with
    | none => exact hfresh _ h (Or.inl ⟨j,rfl⟩)
    | some e => exact D.interior_avoids_branch e j h
  internal_disjoint := by
    intro e f hef v he hf
    rcases e with _ | e <;> rcases f with _ | f
    · exact hef rfl
    · exact hfresh _ he (Or.inr ⟨f,hf⟩)
    · exact hfresh _ hf (Or.inr ⟨e,he⟩)
    · exact D.internal_disjoint _ _ (fun h => hef (congrArg some h)) _ he hf
  edge_disjoint := by
    intro e f h
    rcases e with _ | e <;> rcases f with _ | f
    · exact False.elim (h rfl)
    · exact hdis f
    · exact (hdis e).symm
    · exact D.edge_disjoint _ _ (fun he => h (congrArg some he))

theorem insert_old_mem [Fintype L] (D : Subdivision H G) {a b : U}
    (p : G.Path (D.branch a) (D.branch b))
    (hfresh : ∀ v, p.Interior v → ¬subdividedUses D v)
    (hdis : ∀ j, Disjoint p.edges (D.wire j).edges) (e : E) :
    e∈(insertOldWire D p hfresh hdis).edges ↔ e∈D.edges ∨ e∈p.edges := by
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨j,hj⟩
    cases j with
    | none => exact Or.inr hj
    | some j => exact Or.inl ⟨j,hj⟩
  · rintro (⟨j,hj⟩ | hj)
    · exact ⟨some j,hj⟩
    · exact ⟨none,hj⟩

theorem insert_old_strict [Fintype L] (D : Subdivision H G) {a b : U}
    (p : G.Path (D.branch a) (D.branch b))
    (hfresh : ∀ v, p.Interior v → ¬subdividedUses D v)
    (hdis : ∀ j, Disjoint p.edges (D.wire j).edges) :
    D.edges ⊂ (insertOldWire D p hfresh hdis).edges := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun e he => (insert_old_mem D p hfresh hdis e).mpr (Or.inl he),fun hh => ?_⟩
  obtain ⟨e,he,_⟩ := p.initial_incident
  have he' := (insert_old_mem D p hfresh hdis e).mpr (Or.inr he)
  rw [← hh] at he'
  obtain ⟨j,hj⟩ := (Subdivision.mem_edges D e).mp he'
  exact (Finset.disjoint_left.mp (hdis j)) he hj

theorem insert_old_keep_branch (D : Subdivision H G) {a b : U}
    (p : G.Path (D.branch a) (D.branch b))
    (hfresh : ∀ v, p.Interior v → ¬subdividedUses D v)
    (hdis : ∀ j, Disjoint p.edges (D.wire j).edges) (j : L) :
    ((insertOldWire D p hfresh hdis).wire (some j)).edges=(D.wire j).edges := rfl

structure TripodAttach (D : Subdivision H G) (nb : Fin 3 ↪ U) where
  center : V
  center_fresh : ¬subdividedUses D center
  arm : ∀ i, G.Path center (D.branch (nb i))
  interiors_fresh : ∀ i v, (arm i).Interior v → ¬subdividedUses D v
  interiors_disjoint : ∀ i j, i≠j → ∀ v, (arm i).Interior v → ¬(arm j).Interior v
  edges_disjoint : ∀ i j, i≠j → Disjoint (arm i).edges (arm j).edges
  outside_edges : ∀ i j, Disjoint (arm i).edges (D.wire j).edges

def tripodSubdivision (D : Subdivision H G) (nb : Fin 3 ↪ U) (T : TripodAttach D nb) :
    Subdivision (tripodPrototype H nb) G where
  branch := ⟨fun v => match v with
    | .inl a => D.branch a
    | .inr _ => T.center, by
      intro a b h
      rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
      · exact congrArg Sum.inl (D.branch.injective h)
      · exact False.elim (T.center_fresh (Or.inl ⟨a,h⟩))
      · exact False.elim (T.center_fresh (Or.inl ⟨b,h.symm⟩))
      · rfl⟩
  wire := fun e => match e with
    | .inl j => D.wire j
    | .inr i => T.arm i
  interior_avoids_branch := by
    intro e v h
    rcases e with e | i <;> rcases v with v | ⟨⟩
    · exact D.interior_avoids_branch _ _ h
    · exact T.center_fresh (Or.inr ⟨e,h⟩)
    · exact T.interiors_fresh _ _ h (Or.inl ⟨v,rfl⟩)
    · obtain ⟨j,hj,_,he⟩ := h
      exact hj ((T.arm i).vertex.injective (he.trans (T.arm i).first.symm))
  internal_disjoint := by
    intro e f h v he hf
    rcases e with e | i <;> rcases f with f | j
    · exact D.internal_disjoint e f (fun hh => h (congrArg Sum.inl hh)) v he hf
    · exact T.interiors_fresh _ _ hf (Or.inr ⟨e,he⟩)
    · exact T.interiors_fresh _ _ he (Or.inr ⟨f,hf⟩)
    · exact T.interiors_disjoint i j (fun hh => h (congrArg Sum.inr hh)) v he hf
  edge_disjoint := by
    intro e f h
    rcases e with e | i <;> rcases f with f | j
    · exact D.edge_disjoint e f (fun hh => h (congrArg Sum.inl hh))
    · exact (T.outside_edges j e).symm
    · exact T.outside_edges i f
    · exact T.edges_disjoint i j (fun hh => h (congrArg Sum.inr hh))

theorem tripod_mem_edges [Fintype L] (D : Subdivision H G) (nb : Fin 3 ↪ U)
    (T : TripodAttach D nb) (e : E) :
    e∈(tripodSubdivision D nb T).edges ↔ e∈D.edges ∨ ∃ i, e∈(T.arm i).edges := by
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr i => exact Or.inr ⟨i,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr i,hi⟩

theorem tripod_strict [Fintype L] (D : Subdivision H G) (nb : Fin 3 ↪ U) (T : TripodAttach D nb) :
    D.edges ⊂ (tripodSubdivision D nb T).edges := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun e he => (tripod_mem_edges D nb T e).mpr (Or.inl he),fun hh => ?_⟩
  obtain ⟨e,he,_⟩ := (T.arm 0).initial_incident
  have he' := (tripod_mem_edges D nb T e).mpr (Or.inr ⟨0,he⟩)
  rw [← hh] at he'
  obtain ⟨j,hj⟩ := (Subdivision.mem_edges D e).mp he'
  exact (Finset.disjoint_left.mp (T.outside_edges 0 j)) he hj

theorem tripod_keep_branch (D : Subdivision H G) (nb : Fin 3 ↪ U)
    (T : TripodAttach D nb) (j : L) :
    ((tripodSubdivision D nb T).wire (Sum.inl j)).edges=(D.wire j).edges := rfl

#print axioms insert_old_strict
#print axioms tripodSubdivision
#print axioms tripod_strict

end Kuratowski.UnitRouting.Stage
