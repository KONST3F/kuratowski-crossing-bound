import Kuratowski.BGFrame
import Mathlib.Tactic.FinCases

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section

def pairWire {U : Type u} {L : Type v} {H : Graph U L}
    {a b c : U} {e f : L}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hef : e≠f)
    (he : H.Joins e a b) (hf : H.Joins f b c) : H.Path a c where
  length := 2
  positive := by decide
  vertex := ⟨![a,b,c],by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all⟩
  edge := ⟨![e,f],by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all⟩
  first := rfl
  last := rfl
  adjacent := fun i => by fin_cases i; exact he; exact hf

theorem pairWire_interior {U : Type u} {L : Type v} {H : Graph U L}
    {a b c : U} {e f : L}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hef : e≠f)
    (he : H.Joins e a b) (hf : H.Joins f b c) (x : U) :
    (pairWire hab hac hbc hef he hf).Interior x ↔ x=b := by
  constructor
  · rintro ⟨i,h0,h1,hi⟩
    fin_cases i
    · exact (h0 rfl).elim
    · exact hi.symm
    · exact (h1 rfl).elim
  · rintro rfl
    refine ⟨(1 : Fin 3),?_,?_,rfl⟩
    · change (1 : Fin 3)≠0
      decide
    · change (1 : Fin 3)≠2
      decide

theorem pairWire_edges {U : Type u} {L : Type v} [DecidableEq L] {H : Graph U L}
    {a b c : U} {e f : L}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hef : e≠f)
    (he : H.Joins e a b) (hf : H.Joins f b c) :
    (pairWire hab hac hbc hef he hf).edges={e,f} := by
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi⟩ := ((pairWire hab hac hbc hef he hf).mem_edges j).mp hj
    fin_cases i
    · have h : e=j := hi
      simp [h]
    · have h : f=j := hi
      simp [h]
  · intro hj
    rcases Finset.mem_insert.mp hj with hh|hh
    · refine ((pairWire hab hac hbc hef he hf).mem_edges j).mpr ⟨(0 : Fin 2),?_⟩
      exact hh.symm
    · refine ((pairWire hab hac hbc hef he hf).mem_edges j).mpr ⟨(1 : Fin 2),?_⟩
      exact (Finset.mem_singleton.mp hh).symm

theorem unit_wire_exact {U : Type u} {L : Type v} {H : Graph U L}
    {a b : U} {e : L} (hn : a≠b) (hj : H.Joins e a b) : (oneWire hn hj).edges={e} := by
  classical
  ext f
  constructor
  · intro hf
    exact Finset.mem_singleton.mpr (oneWire_edge _ _ hf)
  · intro hf
    exact (Graph.Path.mem_edges _ _).mpr ⟨⟨0,by change 0<1; decide⟩,(Finset.mem_singleton.mp hf).symm⟩

/-- Subdivision of the old prototype, signed only by actual native edge IDs. -/
def unitEdgeSubdivision {U : Type u} {L : Type v} {U' : Type u} {L' : Type v}
    {H : Graph U L} {H' : Graph U' L'} (hH : H.Loopless) (b : U ↪ U') (e : L ↪ L')
    (hh : ∀ a, H'.Joins (e a) (b (H.ends a).1) (b (H.ends a).2)) : Subdivision H H' where
  branch := b
  wire a := oneWire (fun h => hH a (b.injective h)) (hh a)
  interior_avoids_branch a v := oneWire_interior_empty _ _ _
  internal_disjoint a z h v hx := (oneWire_interior_empty _ _ _ hx).elim
  edge_disjoint a z hn := by
    classical
    rw [unit_wire_exact,unit_wire_exact]
    exact Finset.disjoint_singleton.mpr (fun h => hn (e.injective h))

theorem unitEdgeSubdivision_wire {U : Type u} {L : Type v} {U' : Type u} {L' : Type v}
    {H : Graph U L} {H' : Graph U' L'} (hH : H.Loopless) (b : U ↪ U') (e : L ↪ L')
    (hh : ∀ a, H'.Joins (e a) (b (H.ends a).1) (b (H.ends a).2)) (a : L) :
    ((unitEdgeSubdivision hH b e hh).wire a).edges={e a} :=
  unit_wire_exact (fun x => hH a (b.injective x)) (hh a)

section Ear
variable {U : Type u} {L : Type v} [DecidableEq L] {H : Graph U L}
variable (hH : H.Loopless) {S : Finset L} (K : EarLink H S)

def earNativeWire (j : L) : (prototype H S K).Path
    (.inl (H.ends j).1) (.inl (H.ends j).2) :=
  if h : j∈S then
    pairWire (Sum.inl_ne_inr) (fun hh => hH j (Sum.inl.inj hh))
      Sum.inr_ne_inl (fun hh => Bool.false_ne_true (congrArg Prod.snd
        (Sum.inl.inj (Sum.inr.inj hh))))
      (e:=Half (⟨j,h⟩ : S) false) (f:=Half (⟨j,h⟩ : S) true) (Or.inl rfl) (Or.inl rfl)
  else oneWire (fun hh => hH j (Sum.inl.inj hh)) (e:=OldEdge S j h) (Or.inl rfl)

theorem earNativeWire_edges (j : L) :
    (earNativeWire hH K j).edges =
      if h : j∈S then {Half (⟨j,h⟩ : S) false,Half (⟨j,h⟩ : S) true} else {OldEdge S j h} := by
  unfold earNativeWire
  split
  · exact pairWire_edges _ _ _ _ _ _
  · exact unit_wire_exact _ _

private theorem earNativeWire_interior (j : L) (x : PrototypeVertex U S)
    (hx : (earNativeWire hH K j).Interior x) :
    ∃ h : j∈S, x = Sum.inr ⟨j,h⟩ := by
  unfold earNativeWire at hx
  split at hx
  · rename_i h
    exact ⟨h,(pairWire_interior _ _ _ _ _ _ x).mp hx⟩
  · exact (oneWire_interior_empty _ _ x hx).elim

def earOrigin (e : PrototypeEdge S) : Option L :=
  e.elim (fun f => some f.1) (Sum.elim (fun f => some f.1.1) fun _ => none)

theorem earNativeWire_origin (j : L) {e : PrototypeEdge S}
    (he : e∈(earNativeWire hH K j).edges) : earOrigin e=some j := by
  rw [earNativeWire_edges hH K] at he
  split at he
  · rcases Finset.mem_insert.mp he with h|h
    · subst e; rfl
    · have hh := Finset.mem_singleton.mp h
      subst e; rfl
  · have hh := Finset.mem_singleton.mp he
    subst e; rfl

def earNativeSubdivision : Subdivision H (prototype H S K) where
  branch := Function.Embedding.inl
  wire := earNativeWire hH K
  interior_avoids_branch j w h := by
    obtain ⟨_,h⟩ := earNativeWire_interior hH K j (.inl w) h
    exact Sum.inl_ne_inr h
  internal_disjoint j k h x hx hy := by
    obtain ⟨_,ha⟩ := earNativeWire_interior hH K j x hx
    obtain ⟨_,hb⟩ := earNativeWire_interior hH K k x hy
    exact h (congrArg Subtype.val (Sum.inr.inj (ha.symm.trans hb)))
  edge_disjoint j k h := Finset.disjoint_left.mpr fun e he hf => h
    (Option.some.inj ((earNativeWire_origin hH K j he).symm.trans (earNativeWire_origin hH K k hf)))

theorem earNativeSubdivision_fresh (e : PrototypeEdge S) (he : earOrigin e=none) :
    ∀ j, e∉((earNativeSubdivision hH K).wire j).edges :=
  fun j h => by
    have hh : (none : Option L)=some j := he.symm.trans (earNativeWire_origin hH K j h)
    cases hh

#print axioms earNativeSubdivision
#print axioms earNativeSubdivision_fresh
end Ear

variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))

structure NativeExtension (B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)) where
  native : Subdivision A.graph B.graph
  physical_branch : ∀ a, B.embed.branch (native.branch a)=A.embed.branch a

def BGStage.native_ear {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) : NativeExtension A (A.ear I K Q) where
  native := earNativeSubdivision A.simple.1 K
  physical_branch a := ear_keep_old_node I Q a

def BGStage.native_tripod (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb) :
    NativeExtension A (A.tripod nb T) where
  native := unitEdgeSubdivision A.simple.1 Function.Embedding.inl Function.Embedding.inl (fun _ => Or.inl rfl)
  physical_branch _ := rfl

def BGStage.native_insert (hG : G.IsSimple)
    (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support) (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
    NativeExtension A (A.insert hG hUnit he hab) where
  native := unitEdgeSubdivision A.simple.1 (Function.Embedding.refl _) ⟨some,Option.some_injective _⟩
    (fun _ => Or.inl rfl)
  physical_branch _ := rfl

theorem BGStep.native_extension {B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
    (h : BGStep A B) : Nonempty (NativeExtension A B) := by
  cases h with
  | ear I K Q => exact ⟨A.native_ear I K Q⟩
  | tripod nb T _ => exact ⟨A.native_tripod nb T⟩
  | insert hG hUnit he hab => exact ⟨A.native_insert hG hUnit he hab⟩

theorem NativeExtension.label_exact {B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
    (N : NativeExtension A B) (c : ↥R) : N.native.branch (A.label c)=B.label c := by
  apply B.embed.branch.injective
  rw [N.physical_branch,A.label_branch,B.label_branch]

#print axioms BGStep.native_extension
#print axioms NativeExtension.label_exact
end
end Kuratowski.UnitRouting.Stage
