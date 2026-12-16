import Kuratowski.PhysicalTripod
namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
open BinaryCycles
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable (K : TripodView D D')

def TripodView.reindex (π : Fin 3 ≃ Fin 3) : TripodView D D' where
  old := K.old
  key := (Equiv.sumCongr π (Equiv.refl _)).trans K.key
  old_one := K.old_one
  center := K.center
  center_new i := K.center_new (π i)
  center_old := K.center_old

namespace PhysicalTripod
variable [Fintype (E ⊕ F)] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))]
variable {K} (P : PhysicalTripod K)

def reindex (π : Fin 3 ≃ Fin 3) : PhysicalTripod (K.reindex π) where
  oldFull := P.oldFull
  label := P.label
  labels_fixed := P.labels_fixed
  labels_onto := P.labels_onto
  branches_match := P.branches_match
  wire_match := P.wire_match
  full_one := P.full_one
  full_center_fresh := P.full_center_fresh
  merged_center_fresh := P.merged_center_fresh
  full_spoke_fresh i := P.full_spoke_fresh (π i)
  ends := π.toEmbedding.trans P.ends
  spoke i := P.spoke (π i)

omit [LinearOrder C] [Fintype (E ⊕ F)] [Fintype (FullEdge (C:=C) (E:=E) (F:=F))] in
private theorem real_foot_of_label_incident (x : E' ⊕ F') (c : C')
    (h : (full D').Incident (expandMerged x) (.inr c)) :
    ∃ f : F', x=.inr f ∧ (D'.foot f).2=c := by
  cases x with
  | inl e =>
    rcases h with h|h
    · change (.inl (D'.inside.ends e).1 : U' ⊕ C')=.inr c at h
      contradiction
    · change (.inl (D'.inside.ends e).2 : U' ⊕ C')=.inr c at h
      contradiction
  | inr f =>
    rcases h with h|h
    · change (.inl (D'.foot f).1 : U' ⊕ C')=.inr c at h
      contradiction
    · exact ⟨f,rfl,Sum.inr.inj h⟩

omit [Fintype (E ⊕ F)] in
theorem old_foot_mark (f : F) :
    ∃ j : F',K.key (.inr (.inr f))=.inr j ∧ (D'.foot j).2=P.label (D.foot f).2 := by
  let Q := P.oldFull.wire (expandMerged (C:=C) (.inr f))
  have hQ : Q.edges={expandMerged (C:=C') (K.key (.inr (.inr f)))} := by
    change (P.oldFull.wire (expandMerged (C:=C) (.inr f))).edges=_
    rw [P.wire_match,K.old_one,Finset.map_singleton]
  obtain ⟨e,he,hI⟩ := Q.terminal_incident
  have he' : e=expandMerged (C:=C') (K.key (.inr (.inr f))) := by simpa [hQ] using he
  rw [he'] at hI
  change (full D').Incident (expandMerged (K.key (.inr (.inr f))))
    (P.oldFull.branch (.inr (D.foot f).2)) at hI
  rw [P.labels_fixed] at hI
  exact real_foot_of_label_incident _ _ hI

omit [Fintype (E ⊕ F)] in
include P in
theorem old_bad_preserved (x y : E ⊕ F) (h : sameLabelOff D x y) :
    sameLabelOff D' (K.key (.inr x)) (K.key (.inr y)) := by
  obtain ⟨i,j,rfl,rfl,hij,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := P.old_foot_mark i
  obtain ⟨b,hb,hb'⟩ := P.old_foot_mark j
  have hn : a≠b := fun h =>
    hij (Sum.inr.inj (Sum.inr.inj (K.key.injective (ha.trans ((congrArg Sum.inr h).trans hb.symm)))))
  exact ⟨a,b,ha,hb,hn,ha'.trans ((congrArg P.label he).trans hb'.symm)⟩

omit [Fintype (E ⊕ F)] in
theorem new_foot_mark (i : Fin 3) (c : C) (h : P.ends i=.inr c) :
    ∃ j : F',K.key (.inl i)=.inr j ∧ (D'.foot j).2=P.label c := by
  have hh := (P.spoke i).incident_left
  rw [h,P.labels_fixed] at hh
  exact real_foot_of_label_incident _ _ hh

include P in
theorem old_clean_transport : ∀ z∈CleanTrace D,K.old.copyEdges z∈CleanTrace D' :=
  clean_trace_lift_of_full_subdivision D D' P.oldFull K.old P.label
    P.labels_fixed P.labels_onto P.wire_match

end PhysicalTripod
end
end Kuratowski.LabelContraction

#print axioms Kuratowski.LabelContraction.PhysicalTripod.old_bad_preserved
#print axioms Kuratowski.LabelContraction.PhysicalTripod.new_foot_mark
#print axioms Kuratowski.LabelContraction.PhysicalTripod.old_clean_transport

