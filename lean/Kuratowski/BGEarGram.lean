import Kuratowski.BGEarSlots
import Kuratowski.BGSeedGram

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}

def BGStage.GramReady (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R)) : Prop :=
  let := A.edgeFinite
  let : Fintype A.RealId := Fintype.ofFinite _
  C3Gram A.frame = C3Target A.frame

theorem BGStage.frame_inside_simple (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R)) :
    A.frame.inside.IsSimple := by
  constructor
  · intro j h
    exact A.simple.1 j.1 (congrArg Subtype.val h)
  · intro j k h
    apply Subtype.ext
    apply A.simple.2
    rcases h with h | h
    · exact Or.inl (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))
    · exact Or.inr (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))

variable (N : NativeExtension A B) (complete : CompleteTerminals G R)

theorem NativeExtension.one_slot_gram
    (hR : 3≤R.card) (hInt : B.InteriorConnected) (hOld : A.GramReady)
    [aFin : Fintype A.RealId] (a : B.RealId)
    (hNew : ∀ e : B.RealId,e∉(N.fused complete).edges → e=a) : B.GramReady := by
  let := A.nodeFinite
  let := A.edgeFinite
  let : Fintype (MarkedFrame.Interior A.label) := Fintype.ofFinite _
  let := B.nodeFinite
  let := B.edgeFinite
  let br : Fintype B.RealId := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Interior B.label) := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Internal B.graph B.label) := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Feet B.graph B.label) := Fintype.ofFinite _
  let S := N.fused complete
  have hc := B.frame_connectivity complete
  have hC : 3≤Fintype.card ↥R := by simpa only [Fintype.card_coe] using hR
  have hh : C3Gram A.frame = @C3Target _ _ _ _ A.frame (Classical.decEq _) aFin := by
    let ar : Fintype A.RealId := Fintype.ofFinite _
    change C3Gram A.frame = @C3Target _ _ _ _ A.frame _ ar at hOld
    exact hOld.trans (congrArg₂ (fun d q => @C3Target _ _ _ _ A.frame d q)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hgood : C3Gram B.frame = @C3Target _ _ _ _ B.frame (Classical.decEq _) br := by
    rcases a with f|f
    · exact c3_single_internal_ear A.frame B.frame S (N.pick complete) (N.pick_mem complete)
        (fun _ _ h => N.pick_label complete h) (fun _ h => N.clean (de:= @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)) complete h) hh f hNew
        B.frame_inside_simple hc hC (B.frame_interior_connected hInt)
    · obtain ⟨b,hb⟩ := some_surviving_label (U:=MarkedFrame.Interior B.label) hC
        {(Sum.inr (B.frame.foot f).2 : MarkedFrame.Interior B.label ⊕ ↥R)} (by simp)
      have hbn : b≠(B.frame.foot f).2 := fun h =>
        hb (h.symm ▸ Finset.mem_singleton_self _)
      exact c3_single_foot_ear A.frame B.frame S (N.pick complete) (N.pick_mem complete)
        (fun _ _ h => N.pick_label complete h) (fun _ h => N.clean (de:= @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)) complete h) hh f hNew
        B.frame_inside_simple.1 hc b hbn (B.frame_interior_connected hInt)
  exact hgood.trans (congrArg (fun d => @C3Target _ _ _ _ B.frame d br) (Subsingleton.elim _ _))

theorem BGStage.ear_gram (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (hR : 3≤R.card) (hA : A.InteriorConnected)
    (hOld : A.GramReady) {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) : (A.ear I K Q).GramReady := by
  let := A.edgeFinite
  let : Fintype A.RealId := Fintype.ofFinite _
  obtain ⟨f,_,hf⟩ := A.native_ear_one_slot complete I K Q
  exact (A.native_ear I K Q).one_slot_gram complete hR (ear_preserves_interior A I K Q complete hA)
    hOld f (fun e => (hf e).mp)

theorem BGStage.insert_gram (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (hR : 3≤R.card) (hA : A.InteriorConnected)
    (hOld : A.GramReady) (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support) (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
    (A.insert hG hUnit he hab).GramReady := by
  let := A.edgeFinite
  let : Fintype A.RealId := Fintype.ofFinite _
  obtain ⟨f,_,hf⟩ := A.native_insert_one_slot complete hG hUnit he hab
  exact (A.native_insert hG hUnit he hab).one_slot_gram complete hR
    (insert_preserves_interior A hG hUnit he hab hA) hOld f (fun e => (hf e).mp)

#print axioms BGStage.ear_gram
#print axioms BGStage.insert_gram
end
end Kuratowski.UnitRouting.Stage
