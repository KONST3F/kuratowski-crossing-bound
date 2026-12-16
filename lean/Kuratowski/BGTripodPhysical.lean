import Kuratowski.BGTripodView
import Kuratowski.PhysicalTripod

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction BinaryCycles
open scoped Classical
universe u v p
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
variable (complete : CompleteTerminals G R)
variable (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb)
variable [Fintype A.RealId]

abbrev BGStage.TripodFull := (TripodN A nb T).fullSubdivision complete

def BGStage.tripodAttachment (i : Fin 3) : MarkedFrame.Interior A.label ⊕ ↥R :=
  (A.frameRelabel complete).node.symm (nb i)

omit [Fintype A.RealId] in
theorem BGStage.tripodAttachment_injective :
    Function.Injective (A.tripodAttachment complete nb) :=
  (A.frameRelabel complete).node.symm.injective.comp nb.injective

theorem BGStage.tripod_branch_agreement (x : MarkedFrame.Interior A.label ⊕ ↥R) :
    (A.tripodView complete nb T).old.branch (contract x) =
      contract ((A.TripodFull complete nb T).branch x) :=
  fusedBranch_contract _ _ x

theorem BGStage.tripod_wire_agreement (j : A.RealId) :
    ((A.TripodFull complete nb T).wire (expandMerged j)).edges =
      (((A.tripodView complete nb T).old.wire j).edges.map (expandMerged (C:=↥R))) :=
  (fusedWire_support _ _ j).symm

omit [Fintype A.RealId] in
theorem BGStage.tripod_full_wire_length (e : MarkedFrame.MarkEdge A.graph A.label) :
    ((A.TripodFull complete nb T).wire e).length=1 :=
  GraphRelabel.transportWire_length _ _ _ e

theorem BGStage.tripod_center_new (x : MarkedFrame.Interior A.label ⊕ ↥R) :
    (A.TripodFull complete nb T).branch x ≠
      Sum.inl (A.tripodView complete nb T).center := by
  intro hh
  let B := TripodB A nb T
  let z : B.Node := .inl ((A.frameRelabel complete).node x)
  let w : B.Node := .inr ()
  have he := congrArg (B.frameRelabel complete).node hh
  change (B.frameRelabel complete).node ((B.frameRelabel complete).node.symm z) = w at he
  rw [Equiv.apply_symm_apply] at he
  change (Sum.inl ((A.frameRelabel complete).node x) : A.Node ⊕ Unit)=Sum.inr () at he
  cases he

theorem BGStage.tripod_spoke_outside_wire (i : Fin 3) (e : MarkedFrame.MarkEdge A.graph A.label) :
    (expandMerged (C:=↥R) ((A.tripodView complete nb T).key (.inl i))) ∉
      ((A.TripodFull complete nb T).wire e).edges := by
  let B := TripodB A nb T
  intro hh
  rw [NativeExtension.full_edges] at hh
  obtain ⟨q,hq,hf⟩ := Finset.mem_map.mp hh
  have he := congrArg (B.frameRelabel complete).edge hf
  change (B.frameRelabel complete).edge ((B.frameRelabel complete).edge.symm q) =
    B.realNative complete ((A.tripodView complete nb T).key (.inl i)) at he
  rw [Equiv.apply_symm_apply,A.tripodView_new_id] at he
  have hs : q=.inl ((A.frameRelabel complete).edge e) := by
    have hu := A.tripod_native_old nb T ((A.frameRelabel complete).edge e)
    rw [hu] at hq
    exact Finset.mem_singleton.mp hq
  have hn := hs.symm.trans he
  cases hn

theorem BGStage.tripod_spoke_joins (i : Fin 3) :
    (full (TripodB A nb T).frame).Joins
      (expandMerged ((A.tripodView complete nb T).key (.inl i)))
      ((A.TripodFull complete nb T).branch (A.tripodAttachment complete nb i))
      (.inl ((A.tripodView complete nb T).center)) := by
  let B := TripodB A nb T
  apply ((B.frameRelabel complete).joins _ _ _).mpr
  let z : B.Node := .inl (nb i)
  let w : B.Node := .inr ()
  have hx : (A.frameRelabel complete).node (A.tripodAttachment complete nb i)=nb i :=
    (A.frameRelabel complete).node.apply_symm_apply _
  have hcmp : (TripodN A nb T).native.branch ((A.frameRelabel complete).node (A.tripodAttachment complete nb i)) = z := congrArg Sum.inl hx
  change B.graph.Joins (B.realNative complete ((A.tripodView complete nb T).key (.inl i)))
    ((B.frameRelabel complete).node ((B.frameRelabel complete).node.symm
      ((TripodN A nb T).native.branch ((A.frameRelabel complete).node (A.tripodAttachment complete nb i))))) w
  rw [Equiv.apply_symm_apply,hcmp,A.tripodView_new_id]
  exact Or.inr rfl

def BGStage.physicalTripod [Fintype (MarkedFrame.MarkEdge A.graph A.label)] :
    PhysicalTripod (A.tripodView complete nb T) where
  oldFull := A.TripodFull complete nb T
  label := id
  labels_fixed := (TripodN A nb T).full_label complete
  labels_onto := Function.surjective_id
  branches_match := A.tripod_branch_agreement complete nb T
  wire_match := A.tripod_wire_agreement complete nb T
  full_one := A.tripod_full_wire_length complete nb T
  full_center_fresh := A.tripod_center_new complete nb T
  merged_center_fresh := by
    rintro (a|a) h
    · change none=some _ at h
      cases h
    · have hh := A.tripod_branch_agreement complete nb T (.inl a)
      change (A.tripodView complete nb T).old.branch (some a) = _ at hh
      rw [h] at hh
      cases he : (A.TripodFull complete nb T).branch (.inl a) with
      | inl a' =>
        rw [he] at hh
        exact A.tripod_center_new complete nb T (.inl a) (he.trans (congrArg Sum.inl (Option.some.inj hh).symm))
      | inr c =>
        rw [he] at hh
        cases hh
  full_spoke_fresh := fun i h => by
    obtain ⟨e,he⟩ := (Subdivision.mem_edges _ _).mp h
    exact A.tripod_spoke_outside_wire complete nb T i e he
  ends := ⟨A.tripodAttachment complete nb,A.tripodAttachment_injective complete nb⟩
  spoke := A.tripod_spoke_joins complete nb T

#print axioms BGStage.physicalTripod

#print axioms BGStage.tripod_wire_agreement
#print axioms BGStage.tripod_full_wire_length
#print axioms BGStage.tripod_center_new
#print axioms BGStage.tripod_spoke_outside_wire
#print axioms BGStage.tripod_spoke_joins
end
end Kuratowski.UnitRouting.Stage
