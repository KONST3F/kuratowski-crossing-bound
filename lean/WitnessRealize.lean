import WitnessCuts

/-! Native realization of two labelled parts.  A realization takes only
the old subdivision, cuts of actual carriers, exterior paths (or arms
sharing a center), and disjointness. An old support mask separates variants.
-/
namespace Kuratowski.FiniteWitness
open TwoPartWitness (OldVertex)
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v
variable {K : Kind} {m l c t : ℕ} {V : Type u} {E : Type v} {G : Graph V E}
    {D : Subdivision K.graph G} {C : Cut K m l}

def slots (M : Marks D C) (center : Fin c → V) : Slot K m c → V := Sum.elim M.place center

structure Placement (M : Marks D C) (F : Exterior K m c t) where
  center : Fin c ↪ V
  centerOut : ∀ k, ¬ OldVertex D (center k)
  wire : ∀ i, G.Path (slots M center (F i).1) (slots M center (F i).2)
  outside : ∀ i x, (wire i).Interior x → ¬ OldVertex D x
  avoids : ∀ i k, ¬ (wire i).Interior (center k)
  external : ∀ i, Disjoint D.edges (wire i).edges
  apart : ∀ i j, i ≠ j → ∀ x, (wire i).Interior x → ¬ (wire j).Interior x
  disjoint : ∀ i j, i ≠ j → Disjoint (wire i).edges (wire j).edges

abbrev Choice (C : Cut K m l) (F : Exterior K m c t) :=
  Σ k : Kind, Subdivision k.graph (graph C F)

def Covered {F : Exterior K m c t} (S : Choice C F) : Prop :=
  ∀ i : Fin t, Sum.inr i ∈ S.2.edges

def Distinguished {F : Exterior K m c t} (S T : Choice C F) : Prop :=
  ∃ i : Fin l, ¬ (Sum.inl i ∈ S.2.edges ↔ Sum.inl i ∈ T.2.edges)

structure Menu (C : Cut K m l) (F : Exterior K m c t) (n : ℕ) where
  ok : Valid C
  option : Fin n → Choice C F
  allOutside : ∀ j, Covered (option j)
  separate : ∀ i j, i≠j → Distinguished (option i) (option j)

namespace Placement
variable {M : Marks D C} {F : Exterior K m c t} (A : Placement M F)

theorem slots_inj : Function.Injective (slots M A.center) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (M.place_injective h)
  · change M.place i=A.center j at h
    exact (A.centerOut j (h ▸ M.place_old i)).elim
  · change A.center i=M.place j at h
    exact (A.centerOut i (h.symm ▸ M.place_old j)).elim
  · exact congrArg Sum.inr (A.center.injective h)

variable (vC : Valid C)
def route (j : Piece l t) :
    G.Path (slots M A.center ((graph C F).ends j).1) (slots M A.center ((graph C F).ends j).2) := by
  cases j with
  | inl j => exact M.oldWire vC j
  | inr j => exact A.wire j

def literal : Subdivision (graph C F) G where
  branch := ⟨slots M A.center,A.slots_inj⟩
  wire := A.route vC
  interior_avoids_branch := by
    intro j k h
    rcases j with j|j <;> rcases k with k|k
    · exact M.oldWire_avoid vC j k h
    · exact A.centerOut k (M.oldWire_internal vC j _ h)
    · exact A.outside j _ h (M.place_old k)
    · exact A.avoids j k h
  internal_disjoint := by
    intro j k hjk x hJ hK
    rcases j with j|j <;> rcases k with k|k
    · exact M.oldWire_apart vC j k (fun h => hjk (congrArg Sum.inl h)) x hJ hK
    · exact A.outside k x hK (M.oldWire_internal vC j x hJ)
    · exact A.outside j x hJ (M.oldWire_internal vC k x hK)
    · exact A.apart j k (fun h => hjk (congrArg Sum.inr h)) x hJ hK
  edge_disjoint := by
    intro j k hjk
    rcases j with j|j <;> rcases k with k|k
    · exact M.oldWire_disjoint vC j k (fun h => hjk (congrArg Sum.inl h))
    · exact (A.external k).mono (M.oldWire_inside vC j) (fun _ h => h)
    · exact (A.external j).symm.mono (fun _ h => h) (M.oldWire_inside vC k)
    · exact A.disjoint j k (fun h => hjk (congrArg Sum.inr h))

def output (S : Choice C F) : Finset E := ((A.literal vC).composeExact S.2).edges

theorem kuratowski (S : Choice C F) : IsKuratowski G (A.output vC S) :=
  ⟨S.1,(A.literal vC).composeExact S.2,rfl⟩

theorem exact_edge (S : Choice C F) (e : E) :
    e∈A.output vC S ↔ (∃ i : Fin l, Sum.inl i ∈ S.2.edges ∧ e∈(M.oldWire vC i).edges)
      ∨ (∃ i : Fin t, Sum.inr i ∈ S.2.edges ∧ e∈(A.wire i).edges) := by
  rw [output,Subdivision.composeExact_edge]
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | inl i => exact .inl ⟨i,hi,h⟩
    | inr i => exact .inr ⟨i,hi,h⟩
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨Sum.inl i,hi,h⟩
    · exact ⟨Sum.inr i,hi,h⟩

def trace : Finset E := Finset.univ.biUnion fun i => (A.wire i).edges

theorem trace_iff (e : E) : e∈A.trace ↔ ∃ i, e∈(A.wire i).edges := by
  simp only [trace,Finset.mem_biUnion,Finset.mem_univ,true_and]

theorem outside_exact (S : Choice C F) (hs : Covered S) :
    A.output vC S \ D.edges = A.trace := by
  ext e
  rw [Finset.mem_sdiff,A.trace_iff,A.exact_edge]
  constructor
  · rintro ⟨⟨i,_,h⟩|⟨i,_,h⟩,hno⟩
    · exact (hno (M.oldWire_inside vC i h)).elim
    · exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨.inr ⟨i,hs i,h⟩,fun he => Finset.disjoint_left.mp (A.external i) he h⟩

theorem detect (S : Choice C F) (i : Fin l) (e : E) (he : e ∈ (M.oldWire vC i).edges) :
    e∈A.output vC S ∩ D.edges ↔ Sum.inl i ∈ S.2.edges := by
  rw [Finset.mem_inter,and_iff_left (M.oldWire_inside vC i he)]
  exact (A.literal vC).composeExact_detect S.2 (Sum.inl i) e he

theorem variant_ne {S T : Choice C F} (h : Distinguished S T)
    {A' : Placement M F} : A.output vC S ∩ D.edges ≠ A'.output vC T ∩ D.edges := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨e,he,_⟩ := (M.oldWire vC i).initial_incident
  intro hh
  exact hi (((A.detect vC S i e he).symm.trans (by rw [hh])).trans (A'.detect vC T i e he))

variable {n : ℕ} (T : Menu C F n)

def results (j : Fin n) : Finset E := A.output T.ok (T.option j)
theorem results_kuratowski (j : Fin n) : IsKuratowski G (A.results T j) :=
  A.kuratowski T.ok (T.option j)
theorem results_trace (j : Fin n) : A.results T j \ D.edges = A.trace :=
  A.outside_exact T.ok (T.option j) (T.allOutside j)
theorem results_distinguish (i j : Fin n) (hne : i≠j) (A' : Placement M F) :
    A.results T i ∩ D.edges ≠ A'.results T j ∩ D.edges :=
  A.variant_ne T.ok (T.separate i j hne)
theorem results_inj : Function.Injective (A.results T) := by
  intro i j h
  by_contra he
  exact A.results_distinguish T i j he A (by rw [h])

include T in
theorem native :
    ∃ B : Fin n → Finset E, Function.Injective B ∧
      ∀ i, IsKuratowski G (B i) ∧ B i \ D.edges = A.trace := by
  exact ⟨A.results T,A.results_inj T,fun i => ⟨A.results_kuratowski T i,A.results_trace T i⟩⟩

#print axioms Placement.literal
#print axioms Placement.variant_ne
#print axioms Placement.native

end Placement
end
end Kuratowski.FiniteWitness
