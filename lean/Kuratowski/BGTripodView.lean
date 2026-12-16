import Kuratowski.BGFusedGrowth
import Kuratowski.NativeTripodTransition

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

section Evaluation

theorem BGStage.realNative_incident (j : A.RealId)
    (a : MarkedFrame.Interior A.label) :
    (merged A.frame).Incident j (some a) ↔ A.graph.Incident (A.realNative complete j) a.1 := by
  let I := A.frameRelabel complete
  let q := expandMerged (C:=↥R) j
  have hc (x : MarkedFrame.Interior A.label ⊕ ↥R) :
      contract x=some a ↔ I.node x=a.1 := by
    rcases x with b|c
    · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h),
        fun h => congrArg some (Subtype.ext h)⟩
    · constructor
      · intro h
        cases h
      · intro h
        exact (a.2 ⟨c,h⟩).elim
  have hM : (merged A.frame).ends j=Prod.map contract contract ((full A.frame).ends q) := by
    cases j <;> rfl
  have he := (I.joins q _ _).mp (Or.inl rfl : (full A.frame).Joins q _ _)
  change A.graph.Joins (A.realNative complete j) (I.node ((full A.frame).ends q).1)
    (I.node ((full A.frame).ends q).2) at he
  rw [Graph.Incident,Graph.Incident,hM]
  change contract _ = some a ∨ contract _ = some a ↔ _
  rw [hc,hc]
  rcases he with he|he
  · rw [he]
    rfl
  · rw [he]
    exact or_comm

theorem BGStage.frame_merged_loopless : (merged A.frame).Loopless := by
  intro j hj
  rcases j with e|f
  · have h : (A.graph.ends e.1).1=(A.graph.ends e.1).2 :=
      congrArg Subtype.val (Option.some.inj hj)
    exact A.simple.1 e.1 h
  · cases hj

theorem BGStage.realNative_edgeDir [de : DecidableEq (Option (MarkedFrame.Interior A.label))] (j : A.RealId)
    (a : MarkedFrame.Interior A.label) :
    edgeDir (merged A.frame) j (some a) = if A.graph.Incident (A.realNative complete j) a.1 then 1 else 0 := by
  have hi := A.realNative_incident complete j a
  by_cases h₀ : ((merged A.frame).ends j).1 = some a
  · have hh := hi.mp (Or.inl h₀)
    by_cases h₁ : ((merged A.frame).ends j).2 = some a
    · exact (A.frame_merged_loopless j (h₀.trans h₁.symm)).elim
    · simp [edgeDir,BinaryCycles.atom,hh,h₀,h₁]
  · by_cases h₁ : ((merged A.frame).ends j).2 = some a
    · have hh := hi.mp (Or.inr h₁)
      simp [edgeDir,BinaryCycles.atom,hh,h₀,h₁]
    · have hh : ¬A.graph.Incident (A.realNative complete j) a.1 := fun h =>
        (hi.mpr h).elim h₀ h₁
      simp [edgeDir,BinaryCycles.atom,hh,h₀,h₁]
end Evaluation

section Tripod
variable (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb)

abbrev TripodB := A.tripod nb T
abbrev TripodN := A.native_tripod nb T

def BGStage.tripodFrameCenter : MarkedFrame.Interior (TripodB A nb T).label :=
  ⟨.inr (),((TripodB A nb T).ordinary_iff _).mpr (by
    intro ht
    change T.center∈R at ht
    obtain ⟨a,ha⟩ := A.terminals _ ht
    exact T.center_fresh (Or.inl ⟨a,ha⟩))⟩

theorem BGStage.tripod_newOrdinary (i : Fin 3) :
    MarkedFrame.Ordinary (TripodB A nb T).label ((TripodB A nb T).graph.ends (.inr i)).1 :=
  (A.tripodFrameCenter nb T).2

def BGStage.tripodNewKey (i : Fin 3) : (TripodB A nb T).RealId :=
  Classical.choose ((TripodB A nb T).realNative_surj_ordinary complete (.inr i)
    (Or.inl (A.tripod_newOrdinary nb T i)))

theorem BGStage.tripodNewKey_exact (i : Fin 3) :
    (TripodB A nb T).realNative complete (A.tripodNewKey complete nb T i)=.inr i :=
  Classical.choose_spec ((TripodB A nb T).realNative_surj_ordinary complete (.inr i)
    (Or.inl (A.tripod_newOrdinary nb T i)))

theorem BGStage.tripod_native_old (i : A.Edge) :
    ((TripodN A nb T).native.wire i).edges={Sum.inl i} :=
  unitEdgeSubdivision_wire A.simple.1 Function.Embedding.inl Function.Embedding.inl
    (fun _ => Or.inl rfl) i

theorem BGStage.tripod_old_key_exact (i : A.RealId) :
    (TripodB A nb T).realNative complete ((TripodN A nb T).pick complete i)=
      .inl (A.realNative complete i) := by
  have h := ((TripodN A nb T).wire_support_exact complete i _).mp ((TripodN A nb T).pick_mem complete i)
  rw [A.tripod_native_old nb T] at h
  exact Finset.mem_singleton.mp h

theorem BGStage.tripod_old_one (i : A.RealId) :
    ((TripodN A nb T).fused complete |>.wire i).edges = {(TripodN A nb T).pick complete i} := by
  let N := TripodN A nb T
  let B := TripodB A nb T
  ext j
  constructor
  · intro hj
    have hh := (N.wire_support_exact complete i j).mp hj
    rw [A.tripod_native_old nb T] at hh
    exact Finset.mem_singleton.mpr (B.realNative complete |>.injective
      ((Finset.mem_singleton.mp hh).trans (A.tripod_old_key_exact complete nb T i).symm))
  · intro h
    exact (Finset.mem_singleton.mp h).symm ▸ N.pick_mem complete i

theorem BGStage.tripod_native_old_mem {j : (TripodB A nb T).Edge} :
    let := A.edgeFinite
    j∈(TripodN A nb T).native.edges ↔ ∃ k : A.Edge,j=Sum.inl k := by
  let := A.edgeFinite
  let S₀ : Subdivision A.graph (tripodPrototype A.graph nb) :=
    unitEdgeSubdivision A.simple.1 Function.Embedding.inl Function.Embedding.inl (fun _ => Or.inl rfl)
  let j' : A.Edge ⊕ Fin 3 := j
  change j'∈S₀.edges ↔ ∃ k : A.Edge,j'=.inl k
  rw [Subdivision.mem_edges]
  have hw (k : A.Edge) : (S₀.wire k).edges = {(Sum.inl k : A.Edge ⊕ Fin 3)} :=
    unitEdgeSubdivision_wire A.simple.1 _ _ _ k
  simp_rw [hw,Finset.mem_singleton]

def BGStage.tripodView [Fintype A.RealId] : TripodView A.frame (TripodB A nb T).frame where
  old := (TripodN A nb T).fused complete
  key := Equiv.ofBijective (Sum.elim (A.tripodNewKey complete nb T) ((TripodN A nb T).pick complete)) (by
    let B := TripodB A nb T
    let N := TripodN A nb T
    constructor
    · rintro (a|a) (b|b) hh
      all_goals have h := congrArg ((TripodB A nb T).realNative complete) hh
      · simp only [Sum.elim_inl,A.tripodNewKey_exact] at h
        exact congrArg Sum.inl (Sum.inr.inj h)
      · simp only [Sum.elim_inl,Sum.elim_inr,A.tripodNewKey_exact,A.tripod_old_key_exact] at h
        cases h
      · simp only [Sum.elim_inl,Sum.elim_inr,A.tripodNewKey_exact,A.tripod_old_key_exact] at h
        cases h
      · simp only [Sum.elim_inr,A.tripod_old_key_exact] at h
        exact congrArg Sum.inr ((A.realNative complete).injective (Sum.inl.inj h))
    · intro j
      cases h : B.realNative complete j with
      | inr i => exact ⟨.inl i,(B.realNative complete).injective ((A.tripodNewKey_exact complete nb T i).trans h.symm)⟩
      | inl k =>
        let := A.edgeFinite
        have hm : B.realNative complete j∈N.native.edges :=
          (A.tripod_native_old_mem nb T).mpr ⟨k,h⟩
        have hf := (N.fused_support_exact complete (A.native_tripod_clique_unsplit nb T) j).mpr hm
        obtain ⟨i,hi⟩ := (Subdivision.mem_edges _ _).mp hf
        rw [A.tripod_old_one complete nb T] at hi
        exact ⟨.inr i,(Finset.mem_singleton.mp hi).symm⟩)
  old_one := A.tripod_old_one complete nb T
  center := A.tripodFrameCenter nb T
  center_new := fun i => by
    let B := TripodB A nb T
    change @edgeDir _ _ (@Option.instDecidableEq _ (Classical.decEq _)) (merged B.frame) (A.tripodNewKey complete nb T i) (some (A.tripodFrameCenter nb T))=1
    rw [B.realNative_edgeDir (de:= @Option.instDecidableEq _ (Classical.decEq _)) complete,A.tripodNewKey_exact]
    exact ite_eq_left (Or.inl rfl)
  center_old := fun e => by
    let B := TripodB A nb T
    change @edgeDir _ _ (@Option.instDecidableEq _ (Classical.decEq _)) (merged B.frame) ((TripodN A nb T).pick complete e) (some (A.tripodFrameCenter nb T))=0
    rw [B.realNative_edgeDir (de:= @Option.instDecidableEq _ (Classical.decEq _)) complete,A.tripod_old_key_exact]
    apply ite_eq_right
    rintro (h|h) <;> cases h

theorem BGStage.tripodView_new_id [Fintype A.RealId] (i : Fin 3) :
    (TripodB A nb T).realNative complete ((A.tripodView complete nb T).key (.inl i))=.inr i :=
  A.tripodNewKey_exact complete nb T i

theorem BGStage.tripodView_old_id [Fintype A.RealId] (i : A.RealId) :
    (TripodB A nb T).realNative complete ((A.tripodView complete nb T).key (.inr i))=.inl (A.realNative complete i) :=
  A.tripod_old_key_exact complete nb T i

#print axioms BGStage.realNative_edgeDir
#print axioms BGStage.tripodView
#print axioms BGStage.tripodView_new_id
end Tripod

end
end Kuratowski.UnitRouting.Stage
