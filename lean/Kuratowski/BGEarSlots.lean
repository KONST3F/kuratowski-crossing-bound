import Kuratowski.BGFusedGrowth
import Kuratowski.SubdivisionTraceKernel

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
variable (complete : CompleteTerminals G R)

section Ear
variable [Fintype A.RealId]
variable {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
variable (Q : EarAttach I K)

omit [Fintype A.RealId] in
theorem BGStage.native_ear_image (j : (A.ear I K Q).Edge) :
    let := A.edgeFinite
    j∈(A.native_ear I K Q).native.edges ↔ j≠NewLink S := by
  let := A.edgeFinite
  change j∈(A.native_ear I K Q).native.edges ↔ _
  rw [Subdivision.mem_edges]
  constructor
  · intro h eq
    obtain ⟨e,he⟩ := h
    exact earNativeSubdivision_fresh A.simple.1 K j (eq.symm ▸ (rfl : earOrigin (NewLink S)=none)) e he
  · intro h
    rcases j with j|j
    · refine ⟨j.1,?_⟩
      change OldEdge S j.1 j.2∈(earNativeWire A.simple.1 K j.1).edges
      rw [earNativeWire_edges]
      simp [j.2]
    · rcases j with ⟨j,b⟩|j
      · refine ⟨j.1,?_⟩
        change Half j b∈(earNativeWire A.simple.1 K j.1).edges
        rw [earNativeWire_edges]
        have hj := j.2
        cases b <;> simp [hj]
      · exact (h (by cases j; rfl)).elim

omit [Fintype A.RealId] in
theorem BGStage.native_ear_new_ordinary :
    MarkedFrame.Ordinary (A.ear I K Q).label ((A.ear I K Q).graph.ends (NewLink S)).1 := by
  rcases K with ⟨pivot,y,hd,hq⟩|⟨pivot,q,hd,hq⟩
  all_goals
    apply ((A.ear I _ Q).ordinary_iff _).mpr
    intro ht
    exact ear_new_not_terminal A I _ Q pivot (((A.ear I _ Q).mem_terminalPositions _).mpr ht)

theorem BGStage.native_ear_one_slot :
    ∃ j : (A.ear I K Q).RealId,
      (A.ear I K Q).realNative complete j=NewLink S ∧
      ∀ e : (A.ear I K Q).RealId, e∉((A.native_ear I K Q).fused complete).edges ↔ e=j := by
  let B := A.ear I K Q
  let N := A.native_ear I K Q
  obtain ⟨j,hj⟩ := B.realNative_surj_ordinary complete (NewLink S)
    (Or.inl (A.native_ear_new_ordinary I K Q))
  refine ⟨j,hj,?_⟩
  intro e
  have hEval := N.fused_support_exact complete (A.native_ear_clique_unsplit complete I K Q) e
  have hi := A.native_ear_image I K Q (B.realNative complete e)
  dsimp only at hEval hi
  rw [hEval,hi,not_not,←hj]
  exact ⟨fun h => (B.realNative complete).injective h,congrArg (B.realNative complete)⟩

#print axioms BGStage.native_ear_one_slot
end Ear

section Insert
variable [Fintype A.RealId]
variable (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support) (hab : G.Joins e (A.embed.branch a) (A.embed.branch b))

omit [Fintype A.RealId] in
theorem BGStage.native_insert_image (j : (A.insert hG hUnit he hab).Edge) :
    let := A.edgeFinite
    j∈(A.native_insert hG hUnit he hab).native.edges ↔ j≠none := by
  let := A.edgeFinite
  let S₀ : Subdivision A.graph (A.graph.addVirtual a b) :=
    unitEdgeSubdivision A.simple.1 (Function.Embedding.refl _) ⟨some,Option.some_injective _⟩
      (fun _ => Or.inl rfl)
  let j' : Option A.Edge := j
  change j'∈S₀.edges ↔ j'≠none
  rw [Subdivision.mem_edges]
  have hw (k : A.Edge) : (S₀.wire k).edges = {(some k : Option A.Edge)} :=
    unitEdgeSubdivision_wire A.simple.1 _ _ _ k
  simp_rw [hw,Finset.mem_singleton]
  constructor
  · rintro ⟨k,hk⟩ h
    exact Option.some_ne_none k (hk.symm.trans h)
  · intro hn
    cases hj : j' with
    | none => exact (hn hj).elim
    | some k => exact ⟨k,rfl⟩

omit [Fintype A.RealId] in
theorem BGStage.native_insert_new_ordinary :
    MarkedFrame.Ordinary (A.insert hG hUnit he hab).label ((A.insert hG hUnit he hab).graph.ends none).1 ∨
    MarkedFrame.Ordinary (A.insert hG hUnit he hab).label ((A.insert hG hUnit he hab).graph.ends none).2 := by
  let B := A.insert hG hUnit he hab
  by_contra hn
  have ha : A.embed.branch a∈R := Classical.not_not.mp (fun h => hn
    (Or.inl ((B.ordinary_iff a).mpr h)))
  have hb : A.embed.branch b∈R := Classical.not_not.mp (fun h => hn
    (Or.inr ((B.ordinary_iff b).mpr h)))
  have ht : e∈terminalEdges G R := by
    rw [mem_terminalEdges]
    rcases hab with h|h
    · exact ⟨congrArg Prod.fst h ▸ ha,congrArg Prod.snd h ▸ hb⟩
    · exact ⟨congrArg Prod.fst h ▸ hb,congrArg Prod.snd h ▸ ha⟩
  obtain ⟨j,hj⟩ := A.unit_protected e ht
  let := A.edgeFinite
  exact he ((Subdivision.mem_edges A.embed e).mpr ⟨j,hj.symm ▸ Finset.mem_singleton_self _⟩)

theorem BGStage.native_insert_one_slot :
    ∃ j : (A.insert hG hUnit he hab).RealId,
      (A.insert hG hUnit he hab).realNative complete j=none ∧
      ∀ e : (A.insert hG hUnit he hab).RealId, e∉((A.native_insert hG hUnit he hab).fused complete).edges ↔ e=j := by
  let B := A.insert hG hUnit he hab
  let N := A.native_insert hG hUnit he hab
  obtain ⟨j,hj⟩ := B.realNative_surj_ordinary complete none
    (A.native_insert_new_ordinary hG hUnit he hab)
  refine ⟨j,hj,?_⟩
  intro e
  have hEval := N.fused_support_exact complete (A.native_insert_clique_unsplit hG hUnit he hab) e
  have hi := A.native_insert_image hG hUnit he hab (B.realNative complete e)
  dsimp only at hEval hi
  rw [hEval,hi,not_not,←hj]
  exact ⟨fun h => (B.realNative complete).injective h,congrArg (B.realNative complete)⟩

#print axioms BGStage.native_insert_one_slot
end Insert
end
end Kuratowski.UnitRouting.Stage
