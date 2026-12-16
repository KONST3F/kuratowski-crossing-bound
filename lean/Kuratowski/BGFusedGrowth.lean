import Kuratowski.BGRelabelSubdivision
import Kuratowski.FusedSubdivision

set_option maxHeartbeats 1300000

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}

abbrev BGStage.RealId (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R)) :=
  MarkedFrame.Internal A.graph A.label ⊕ MarkedFrame.Feet A.graph A.label

def BGStage.realNative (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) : A.RealId ↪ A.Edge :=
  (expandMerged (C:=↥R)).trans (A.frameRelabel complete).edge.toEmbedding

theorem BGStage.realNative_ordinary (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (j : A.RealId) :
    MarkedFrame.Ordinary A.label (A.graph.ends (A.realNative complete j)).1 ∨
    MarkedFrame.Ordinary A.label (A.graph.ends (A.realNative complete j)).2 := by
  rcases j with j|j
  · exact Or.inl j.2.1
  · exact j.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

theorem BGStage.clique_native_marked (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (q : MarkedFrame.Pair (C:=↥R)) :
    let j := (A.frameRelabel complete).edge (.inr (.inr q))
    (A.graph.ends j).1∈A.terminalPositions ∧ (A.graph.ends j).2∈A.terminalPositions := by
  change _ ∧ _
  have hx : ∀ c : ↥R, A.label c∈A.terminalPositions :=
    fun c => (A.mem_terminalPositions _).mpr (by rw [A.label_branch]; exact c.2)
  have he := (A.frameRelabel complete).joins (.inr (.inr q)) (.inr q.1.1) (.inr q.1.2) |>.mp (Or.inl rfl)
  rcases he with he|he
  · rw [he]; exact ⟨hx _,hx _⟩
  · rw [he]; exact ⟨hx _,hx _⟩

theorem BGStage.realNative_surj_ordinary (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (j : A.Edge)
    (hj : MarkedFrame.Ordinary A.label (A.graph.ends j).1 ∨
      MarkedFrame.Ordinary A.label (A.graph.ends j).2) :
    ∃ r : A.RealId,A.realNative complete r=j := by
  let I := A.frameRelabel complete
  have he : I.edge (I.edge.symm j)=j := I.edge.apply_symm_apply _
  cases h : I.edge.symm j with
  | inl e => exact ⟨.inl e,(congrArg I.edge h).symm.trans he⟩
  | inr e =>
    rcases e with f|q
    · exact ⟨.inr f,(congrArg I.edge h).symm.trans he⟩
    · have hq : I.edge (.inr (.inr q))=j := (congrArg I.edge h).symm.trans he
      have hh := A.clique_native_marked complete q
      change _ ∧ _ at hh
      rw [hq] at hh
      exact False.elim (hj.elim
        (fun h => (A.ordinary_iff _).mp h ((A.mem_terminalPositions _).mp hh.1))
        (fun h => (A.ordinary_iff _).mp h ((A.mem_terminalPositions _).mp hh.2)))

variable (N : NativeExtension A B) (complete : CompleteTerminals G R)

def NativeExtension.fused : Subdivision (merged A.frame) (merged B.frame) :=
  fusedSubdivision (N.fullSubdivision complete) (N.full_label complete)

def NativeExtension.pick : A.RealId → B.RealId :=
  fusedPick (N.fullSubdivision complete) (N.full_label complete)

theorem NativeExtension.pick_mem (j : A.RealId) :
    N.pick complete j∈((N.fused complete).wire j).edges :=
  fusedPick_mem (N.fullSubdivision complete) (N.full_label complete) j

theorem NativeExtension.pick_label {i j : A.RealId} (h : sameLabelOff A.frame i j) :
    sameLabelOff B.frame (N.pick complete i) (N.pick complete j) :=
  fusedPick_same_label (N.fullSubdivision complete) (N.full_label complete) h

theorem NativeExtension.clean [Fintype A.RealId] [de : DecidableEq B.RealId] {z : A.RealId → BinaryCycles.F₂}
    (h : z∈CleanTrace A.frame) :
    (N.fused complete).copyEdges z ∈ CleanTrace B.frame := by
  have he : de = @instDecidableEqSum (MarkedFrame.Internal B.graph B.label) (MarkedFrame.Feet B.graph B.label)
      (Classical.decEq _) (Classical.decEq _) := Subsingleton.elim _ _
  subst de
  exact fusedSubdivision_clean (N.fullSubdivision complete) (N.full_label complete) h

theorem NativeExtension.wire_support_exact (i : A.RealId) (j : B.RealId) :
    j∈((N.fused complete).wire i).edges ↔
      B.realNative complete j∈(N.native.wire (A.realNative complete i)).edges := by
  let S := N.fullSubdivision complete
  have hf := (fusedWire_support S (N.full_label complete) i).trans (N.full_edges complete (expandMerged i))
  change ((N.fused complete).wire i).edges.map (expandMerged (C:=↥R)) =
    (N.native.wire (A.realNative complete i)).edges.map (B.frameRelabel complete).edge.symm.toEmbedding at hf
  have h₀ : expandMerged (C:=↥R) j ∈ ((N.fused complete).wire i).edges.map (expandMerged (C:=↥R)) ↔
      j∈((N.fused complete).wire i).edges := Finset.mem_map' _
  rw [←h₀]
  change expandMerged (C:=↥R) j ∈ _ ↔ _
  rw [hf]
  constructor
  · rintro hh
    obtain ⟨q,hq,hn⟩ := Finset.mem_map.mp hh
    have hh := congrArg (B.frameRelabel complete).edge hn
    change (B.frameRelabel complete).edge ((B.frameRelabel complete).edge.symm q) = _ at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh ▸ hq
  · intro hh
    exact Finset.mem_map.mpr ⟨B.realNative complete j,hh,
      (B.frameRelabel complete).edge.symm_apply_apply _⟩

def NativeExtension.CliqueUnsplit : Prop :=
  ∀ j : A.Edge, (A.graph.ends j).1∈A.terminalPositions →
    (A.graph.ends j).2∈A.terminalPositions → (N.native.wire j).length=1

private theorem NativeExtension.unit_clique_has_no_real (hU : N.CliqueUnsplit)
    (q : MarkedFrame.Pair (C:=↥R)) (j : B.RealId) :
    B.realNative complete j ∉
      (N.native.wire ((A.frameRelabel complete).edge (.inr (.inr q)))).edges := by
  let f := (A.frameRelabel complete).edge (.inr (.inr q))
  have hf := A.clique_native_marked complete q
  let P := N.native.wire f
  have hlen : P.length=1 := hU f hf.1 hf.2
  have hm (w : A.Node) (h : w∈A.terminalPositions) :
      ¬MarkedFrame.Ordinary B.label (N.native.branch w) := by
    intro hn
    have h' := (B.ordinary_iff _).mp hn
    rw [N.physical_branch] at h'
    exact h' ((A.mem_terminalPositions _).mp h)
  intro he
  obtain ⟨i,hi⟩ := (P.mem_edges _).mp he
  have hi₀ : i.castSucc=0 := Fin.ext (by have hp := i.isLt; change i.val=0; omega)
  have hi₁ : i.succ=Fin.last P.length := Fin.ext (by have hp := i.isLt; change i.val+1=P.length; omega)
  have hj := P.adjacent i
  rw [hi,hi₀,hi₁,P.first,P.last] at hj
  have hg := B.realNative_ordinary complete j
  rcases hj with hj|hj
  · rw [hj] at hg
    exact hg.elim (hm _ hf.1) (hm _ hf.2)
  · rw [hj] at hg
    exact hg.elim (hm _ hf.2) (hm _ hf.1)

theorem NativeExtension.fused_support_exact [Fintype A.RealId]
    (hU : N.CliqueUnsplit) (j : B.RealId) :
    let := A.edgeFinite
    j∈(N.fused complete).edges ↔ B.realNative complete j∈N.native.edges := by
  let := A.edgeFinite
  change j∈(N.fused complete).edges ↔ B.realNative complete j∈N.native.edges
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨A.realNative complete i,(N.wire_support_exact complete i j).mp hi⟩
  · rintro ⟨k,hk⟩
    let I := A.frameRelabel complete
    have he : I.edge (I.edge.symm k)=k := I.edge.apply_symm_apply _
    cases h : I.edge.symm k with
    | inl i =>
      have hh : A.realNative complete (.inl i)=k := (congrArg I.edge h).symm.trans he
      exact ⟨.inl i,(N.wire_support_exact complete _ _).mpr (hh.symm ▸ hk)⟩
    | inr i =>
      rcases i with f|q
      · have hh : A.realNative complete (.inr f)=k := (congrArg I.edge h).symm.trans he
        exact ⟨.inr f,(N.wire_support_exact complete _ _).mpr (hh.symm ▸ hk)⟩
      · have hh : I.edge (.inr (.inr q))=k := (congrArg I.edge h).symm.trans he
        exact (N.unit_clique_has_no_real complete hU q j (hh.symm ▸ hk)).elim

theorem BGStage.native_ear_clique_unsplit (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) : (A.native_ear I K Q).CliqueUnsplit := by
  intro j hj₁ hj₂
  have h := terminal_terminal_wire_unit A complete j hj₁ hj₂
  have hn := unit_wire_not_split A.embed I j h
  change (earNativeWire A.simple.1 K j).length=1
  simp [earNativeWire,hn,oneWire]

theorem BGStage.native_tripod_clique_unsplit (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb) : (A.native_tripod nb T).CliqueUnsplit :=
  fun _ _ _ => rfl

theorem BGStage.native_insert_clique_unsplit (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support) (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) :
    (A.native_insert hG hUnit he hab).CliqueUnsplit :=
  fun _ _ _ => rfl

#print axioms NativeExtension.wire_support_exact
#print axioms NativeExtension.fused_support_exact
#print axioms BGStage.native_ear_clique_unsplit
end
end Kuratowski.UnitRouting.Stage
