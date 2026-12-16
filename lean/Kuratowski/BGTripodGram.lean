import Kuratowski.BGAmbientGram
import Kuratowski.BGTripodPhysical
import Kuratowski.PhysicalTripodComplete

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction BinaryCycles
open scoped Classical
universe u v p
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}

theorem BGStage.tripod_gram (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (hR : 3≤R.card) (hRU : Disjoint R U₀)
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb)
    (attached : ∃ i,A.embed.branch (nb i)∈U₀)
    (hA : A.InteriorConnected) (hOld : A.GramReady) : (A.tripod nb T).GramReady := by
  let B := A.tripod nb T
  let := A.nodeFinite
  let := A.edgeFinite
  let := B.nodeFinite
  let := B.edgeFinite
  let ar : Fintype A.RealId := Fintype.ofFinite _
  let br : Fintype B.RealId := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Interior A.label) := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Internal A.graph A.label) := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Feet A.graph A.label) := Fintype.ofFinite _
  let P := A.physicalTripod complete nb T
  have hh : C3Gram A.frame = @C3Target _ _ _ _ A.frame (Classical.decEq _)
      (@instFintypeSum _ _ inferInstance inferInstance) := by
    change C3Gram A.frame = @C3Target _ _ _ _ A.frame _ ar at hOld
    exact hOld.trans (congrArg₂ (fun d q => @C3Target _ _ _ _ A.frame d q)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hC : 3≤Fintype.card ↥R := by simpa only [Fintype.card_coe] using hR
  have ha : ∃ (i : Fin 3) (a : MarkedFrame.Interior A.label),P.ends i=.inl a := by
    obtain ⟨i,hi⟩ := attached
    have hn : MarkedFrame.Ordinary A.label (nb i) := (A.ordinary_iff _).mpr
      (fun h => Finset.disjoint_left.mp hRU h hi)
    refine ⟨i,⟨nb i,hn⟩,?_⟩
    change (A.frameRelabel complete).node.symm (nb i)=.inl ⟨nb i,hn⟩
    exact (A.frameRelabel complete).node.symm_apply_apply (.inl ⟨nb i,hn⟩)
  have hc : C3Gram B.frame = @C3Target _ _ _ _ B.frame (Classical.decEq _) br :=
    PhysicalTripod.transition_arbitrary_order P (A.frame_simple complete) A.frame_inside_simple
      (A.frame_vertex_card complete) hC (A.frame_connectivity complete)
      (A.frame_interior_connected hA) hh ha
  exact hc.trans (congrArg (fun d => @C3Target _ _ _ _ B.frame d br) (Subsingleton.elim _ _))

theorem nativeTripodGramGate (complete : CompleteTerminals G R) (hR : 3≤R.card)
    (hRU : Disjoint R U₀) : @NativeTripodGramGate.{u,v,p} _ _ _ _ G R U₀ :=
  fun A nb T attached hA hOld => A.tripod_gram complete hR hRU nb T attached hA hOld

#print axioms BGStage.tripod_gram
#print axioms nativeTripodGramGate
end
end Kuratowski.UnitRouting.Stage
