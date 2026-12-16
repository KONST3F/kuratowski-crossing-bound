import Kuratowski.BGEarGram
import Kuratowski.BGFinalIso
import Kuratowski.FrameRelabel

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction BinaryCycles
open scoped Classical
universe u v p
noncomputable section
set_option maxHeartbeats 1300000
section Induction
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}

/-- Only the analytic tripod rank gate remains to be supplied: all structural
growth, base, ear and inserted-edge cases are native finite proofs. -/
def NativeTripodGramGate : Prop :=
  ∀ (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb),
    (∃ i, A.embed.branch (nb i)∈U₀) → A.InteriorConnected → A.GramReady →
    (A.tripod nb T).GramReady

theorem BGRun.gram_ready {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
    (h : BGRun A B) (hR : 3≤R.card) (hRU : Disjoint R U₀) (complete : CompleteTerminals G R)
    (tripods : @NativeTripodGramGate.{u,v,p} _ _ _ _ G R U₀)
    (hA : A.InteriorConnected) (hOld : A.GramReady) : B.InteriorConnected ∧ B.GramReady := by
  induction h with
  | start => exact ⟨hA,hOld⟩
  | @next B C hRun hStep ih =>
    refine ⟨hStep.preserves_interior hRU complete ih.1,?_⟩
    cases hStep with
    | ear I K Q => exact B.ear_gram complete hR ih.1 ih.2 I K Q
    | tripod nb T hi => exact tripods B nb T hi ih.1 ih.2
    | insert hG hUnit he hab => exact B.insert_gram complete hR ih.1 ih.2 hG hUnit he hab
end Induction

section Ambient
universe w z
variable {U : Type u} {C : Type v} {E : Type w} {F : Type z}
variable [LinearOrder C] [Fintype U] [Fintype C] [Fintype E] [Fintype F]
variable (D : Frame U C E F)
abbrev AmbientEdge := FullEdge (C:=C) (E:=E) (F:=F)
def ambientLabels : Finset (U⊕C) := Finset.univ.map Function.Embedding.inr
def ambientInterior : Finset (U⊕C) := Finset.univ.map Function.Embedding.inl

omit [LinearOrder C] [Fintype C] in
@[simp] theorem label_not_inside (c : C) : (.inr c : U⊕C)∉ambientInterior := by
  rintro h
  obtain ⟨b,_,h⟩ := Finset.mem_map.mp h
  cases h

omit [LinearOrder C] [Fintype U] in
@[simp] theorem inside_not_label (a : U) : (.inl a : U⊕C)∉ambientLabels := by
  rintro h
  obtain ⟨b,_,h⟩ := Finset.mem_map.mp h
  cases h

omit [LinearOrder C] in
theorem labelSet_disjoint : Disjoint (ambientLabels (U:=U) (C:=C)) ambientInterior :=
  Finset.disjoint_left.mpr fun x hx hx' => by
    rcases x with a|c
    · exact inside_not_label a hx
    · exact label_not_inside c hx'

omit [LinearOrder C] in
theorem labels_cover_nodes (x : U⊕C) : x∈ambientLabels ∨ x∈ambientInterior := by
  rcases x with x|x
  · exact Or.inr (Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ _))
  · exact Or.inl (Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ _))

def ambientLabelUp : C ↪ (↥(ambientLabels (U:=U) (C:=C))) :=
  ⟨fun c => ⟨.inr c,Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ _)⟩,
    fun _ _ h => Sum.inr.inj (congrArg Subtype.val h)⟩

def ambientLabelEquiv : (↥(ambientLabels (U:=U) (C:=C))) ≃ C :=
  (Equiv.ofBijective ambientLabelUp ⟨ambientLabelUp.injective,by
    intro x
    obtain ⟨c,_,hx⟩ := Finset.mem_map.mp x.2
    exact ⟨c,Subtype.ext hx⟩⟩).symm

omit [LinearOrder C] [Fintype U] in
theorem ambientLabel_pos (c : ↥(ambientLabels (U:=U) (C:=C))) :
    Sum.inr (ambientLabelEquiv c) = c.1 :=
  congrArg Subtype.val (ambientLabelEquiv.symm_apply_apply c)

omit [Fintype U] [Fintype E] [Fintype F] in
theorem ambient_complete :
    CompleteTerminals (full D) (ambientLabels (U:=U) (C:=C)) := by
  intro a ha b hb hn
  obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp hb
  rcases lt_or_gt_of_ne (fun h => hn (congrArg Sum.inr h)) with h|h
  · exact ⟨.inr (.inr ⟨(c,d),h⟩),Or.inl rfl⟩
  · exact ⟨.inr (.inr ⟨(d,c),h⟩),Or.inr rfl⟩

omit [Fintype U] [Fintype C] [Fintype E] [Fintype F] in
theorem ambient_connected (hc : FullConnection D) : ThreeConnectedOnDeletion (full D) := by
  intro X hx a b ha hb
  by_cases hab : a=b
  · exact Or.inl ⟨hab,ha⟩
  · exact Or.inr (hc.avoiding X (by omega) a b hab ha hb)

def ambientInsidePath {a b : U} (P : D.inside.Path a b) :
    (full D).Path (.inl a) (.inl b) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans Function.Embedding.inl
  edge := P.edge.trans Function.Embedding.inl
  first := congrArg Sum.inl P.first
  last := congrArg Sum.inl P.last
  adjacent := fun i => by
    rcases P.adjacent i with h|h
    · exact Or.inl (congrArg (Prod.map Sum.inl Sum.inl) h)
    · exact Or.inr (congrArg (Prod.map Sum.inl Sum.inl) h)

omit [Fintype C] [Fintype E] [Fintype F] in
theorem ambient_interior_connected
    (hu : ∀ a b : U,a≠b → Nonempty (D.inside.Path a b)) : InteriorConnected (full D) ambientInterior := by
  intro a ha b hb
  rcases a with a|a <;> rcases b with b|b
  · by_cases h : a=b
    · subst b
      refine ⟨.nil _,fun v hv => ?_⟩
      have hh : v=(Sum.inl a : U⊕C) := by simpa [Walk.vertices] using hv
      exact hh.symm ▸ ha
    · obtain ⟨P⟩ := hu a b h
      let Q := ambientInsidePath D P
      refine ⟨ofGraphPath Q,?_⟩
      intro v hv
      rw [ofGraphPath_vertices] at hv
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
      change Sum.inl (P.vertex i)=v at hi
      exact hi ▸ Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ _)
  · exact (label_not_inside b hb).elim
  · exact (label_not_inside a ha).elim
  · exact (label_not_inside a ha).elim

-- An arbitrary order on interior vertices is only used to order the
-- canonically paired terminal clique in the intermediate frames.
variable [ambientOrder : LinearOrder (U⊕C)]
variable (hG : (full D).IsSimple) (hc : FullConnection D)
variable (hu : ∀ a b : U,a≠b → Nonempty (D.inside.Path a b))
variable (r : U) (hR : 3≤Fintype.card C)
variable [ambientEdgeFinite : Fintype (AmbientEdge (C:=C) (E:=E) (F:=F))]

abbrev AmbientStage :=
  BGStage.{max u v,max w (max z v),max (max u v) (max w (max z v))}
    (full D) (ambientLabels (U:=U) (C:=C)) ambientInterior
    (@terminalEdges _ _ ambientOrder.toDecidableEq ambientEdgeFinite (full D) ambientLabels)

def ambientStageIso (B : AmbientStage D)
    (hE : B.support=Finset.univ) (hV : ∀ v,subdividedUses B.embed v) :
    FrameRelabel B.frame D where
  fullIso := B.finalFrameRelabel (ambient_connected D hc) hE hV (ambient_complete D)
  label := ambientLabelEquiv
  mark c := (B.finalFrame_label (ambient_connected D hc) hE hV (ambient_complete D) c).trans
    (ambientLabel_pos c).symm

include hc in
theorem ambientStage_gram (B : AmbientStage D) (hB : B.GramReady)
    (hE : B.support=Finset.univ) (hV : ∀ v,subdividedUses B.embed v) :
    C3Gram D = C3Target D := by
  let := B.nodeFinite
  let := B.edgeFinite
  let : Fintype B.RealId := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Interior B.label) := Fintype.ofFinite _
  exact (ambientStageIso D hc B hE hV).gram_exact_forward hB

include hG hc hu r hR in
theorem ambient_gram_from_tripods
    (tripods : @NativeTripodGramGate.{max u v,max w (max z v),max (max u v) (max w (max z v))}
      _ _ _ _ (full D) (ambientLabels (U:=U) (C:=C)) ambientInterior) :
    C3Gram D = C3Target D := by
  let : DecidableEq (U⊕C) := ambientOrder.toDecidableEq
  have hr₀ : (.inl r : U⊕C)∉ambientLabels := inside_not_label r
  have hr₁ : (.inl r : U⊕C)∈ambientInterior :=
    Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ _)
  have hc₀ : 3≤(ambientLabels (U:=U) (C:=C)).card := by
    rw [ambientLabels,Finset.card_map,Finset.card_univ]
    exact hR
  obtain ⟨fan,B,run,hE,hV⟩ := rooted_seed_spanning (full D) ambientLabels ambientInterior
    (.inl r) hr₀ hr₁ hc₀ hG (ambient_connected D hc) (ambient_complete D) labels_cover_nodes
    (ambient_interior_connected D hu)
  have hStart := BGSeed.frame_gram hr₀ hr₁ hc₀ hG (ambient_complete D) fan
  have hDone := run.gram_ready hc₀ labelSet_disjoint (ambient_complete D) tripods
    (seed_interior_connected hr₀ hr₁ hc₀ hG (ambient_complete D) fan) hStart
  exact ambientStage_gram D hc B hDone.2 hE hV

#print axioms ambient_gram_from_tripods
end Ambient
end
end Kuratowski.UnitRouting.Stage
