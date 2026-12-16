import Kuratowski.BGFrame

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} {U L : Type p}
variable {G : Graph V E} {H : Graph U L}

private theorem ambient_escape_two [Fintype V]
    (hsize : 4≤Fintype.card V) (hc : ThreeConnectedOnDeletion G)
    {a b c : V} (hab : a≠b) (hac : a≠c) :
    ∃ (e : E) (x : V), G.Joins e a x ∧ x≠a ∧ x≠b ∧ x≠c := by
  let Z : Finset V := {b,c}
  have hz : Z.card≤2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have han : a∉Z := by simp [Z,hab,hac]
  obtain ⟨y,hy⟩ : ∃ y : V,y∉insert a Z := by
    by_contra hn
    have hu : (Finset.univ : Finset V)⊆insert a Z := fun x _ =>
      Classical.not_not.mp (fun h => hn ⟨x,h⟩)
    have hcard := Finset.card_le_card hu
    have h₀ := Finset.card_insert_le a Z
    rw [Finset.card_univ] at hcard
    omega
  have hn : y≠a := fun h => hy (h.symm ▸ Finset.mem_insert_self _ _)
  have hy' : y∉Z := fun h => hy (Finset.mem_insert_of_mem h)
  obtain he | ⟨P,hP⟩ := hc Z (by omega) a y han hy'
  · exact (hn he.1.symm).elim
  · let i : Fin P.length := ⟨0,P.positive⟩
    let x := P.vertex i.succ
    have hi : i.castSucc=0 := Fin.ext rfl
    have hj := P.adjacent i
    rw [hi,P.first] at hj
    have hxa : x≠a := by
      intro hh
      have h := P.vertex.injective (hh.trans P.first.symm)
      have he := congrArg Fin.val h
      change 1=0 at he
      omega
    have hbZ : b∈Z := Finset.mem_insert_self _ _
    have hcZ : c∈Z := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨P.edge i,x,hj,hxa,fun h => hP _ (h.symm ▸ hbZ),fun h => hP _ (h.symm ▸ hcZ)⟩

theorem all_wires_unit_of_spanning [Fintype V] [Fintype L]
    (S : Subdivision H G) (hsize : 4≤Fintype.card V) (hc : ThreeConnectedOnDeletion G)
    (hcover : ∀ e : E,e∈S.edges) : ∀ j : L,(S.wire j).length=1 := by
  intro j
  let P := S.wire j
  have hp := P.positive
  by_contra hn
  have hL : 2≤P.length := by simpa only [] using (show 2≤(S.wire j).length from by
    have hh := (S.wire j).positive
    omega)
  let i : Fin (P.length+1) := ⟨1,by omega⟩
  let i₀ : Fin (P.length+1) := 0
  let i₂ : Fin (P.length+1) := ⟨2,by omega⟩
  let a := P.vertex i
  let b := P.vertex i₀
  let c := P.vertex i₂
  have hi₀ : i≠0 := by
    intro h
    have hh := congrArg Fin.val h
    change 1=0 at hh
    omega
  have hi₁ : i≠Fin.last P.length := by
    intro h
    have hh := congrArg Fin.val h
    change 1=P.length at hh
    omega
  have ha : P.Interior a := ⟨i,hi₀,hi₁,rfl⟩
  have hab : a≠b := by
    intro h
    have hh := congrArg Fin.val (P.vertex.injective h)
    change 1=0 at hh
    omega
  have hac : a≠c := by
    intro h
    have hh := congrArg Fin.val (P.vertex.injective h)
    change 1=2 at hh
    omega
  obtain ⟨e,x,he,hxa,hxb,hxc⟩ := ambient_escape_two hsize hc hab hac
  obtain ⟨k,hk⟩ := (Subdivision.mem_edges S e).mp (hcover e)
  have hkj : k=j := by
    by_contra hn
    obtain ⟨l,hl⟩ := (S.wire k).incident_vertex hk he.incident_left
    by_cases h0 : l=0
    · rw [h0,(S.wire k).first] at hl
      exact S.interior_avoids_branch j _ (hl.symm ▸ ha)
    by_cases h1 : l=Fin.last (S.wire k).length
    · rw [h1,(S.wire k).last] at hl
      exact S.interior_avoids_branch j _ (hl.symm ▸ ha)
    · exact S.internal_disjoint j k (fun h => hn h.symm) a ha ⟨l,h0,h1,hl⟩
  subst k
  obtain ⟨l,hl⟩ := (P.mem_edges e).mp hk
  have hleft := P.incident_at (hl.symm ▸ he.incident_left)
  have hright := P.incident_at (hl.symm ▸ he.incident_right)
  rcases hleft with hleft|hleft
  · have hli : l.castSucc=i := P.vertex.injective hleft
    have hli' : l.succ=i₂ := Fin.ext (by
      have hh := congrArg Fin.val hli
      change l.val=1 at hh
      change l.val+1=2
      omega)
    rw [hli,hli'] at hright
    exact hright.elim (fun h => hxa h.symm) (fun h => hxc h.symm)
  · have hli : l.succ=i := P.vertex.injective hleft
    have hli' : l.castSucc=i₀ := Fin.ext (by
      have hh := congrArg Fin.val hli
      change l.val+1=1 at hh
      change l.val=0
      omega)
    rw [hli,hli'] at hright
    exact hright.elim (fun h => hxb h.symm) (fun h => hxa h.symm)

def uniqueWireEdge (S : Subdivision H G) (j : L) : E :=
  (S.wire j).edge ⟨0,(S.wire j).positive⟩

theorem uniqueWire_membership (S : Subdivision H G)
    (hu : ∀ j : L,(S.wire j).length=1) (j : L) :
    (S.wire j).edges={uniqueWireEdge S j} := by
  ext e
  constructor
  · intro hm
    obtain ⟨i,hi⟩ := ((S.wire j).mem_edges e).mp hm
    have hzero : i=⟨0,(S.wire j).positive⟩ := Fin.ext (by
      have hh := i.isLt
      have hlen := hu j
      change i.val=0
      omega)
    rw [hzero] at hi
    exact Finset.mem_singleton.mpr hi.symm
  · intro hm
    exact ((S.wire j).mem_edges e).mpr ⟨⟨0,(S.wire j).positive⟩,(Finset.mem_singleton.mp hm).symm⟩

theorem uniqueWire_joins (S : Subdivision H G)
    (hu : ∀ j : L,(S.wire j).length=1) (j : L) :
    G.Joins (uniqueWireEdge S j) (S.branch (H.ends j).1) (S.branch (H.ends j).2) := by
  let P := S.wire j
  let i : Fin P.length := ⟨0,P.positive⟩
  have h₀ : i.castSucc=0 := Fin.ext rfl
  have h₁ : i.succ=Fin.last P.length := Fin.ext (by
    change 1=(S.wire j).length
    exact (hu j).symm)
  have h := P.adjacent i
  rw [h₀,h₁,P.first,P.last] at h
  exact h

def unitSubdivisionIso [Fintype L] (S : Subdivision H G)
    (hu : ∀ j : L,(S.wire j).length=1) (hE : ∀ e : E,e∈S.edges)
    (hV : ∀ v : V,subdividedUses S v) : GraphRelabel H G where
  node := Equiv.ofBijective S.branch ⟨S.branch.injective,fun v => by
    rcases hV v with h | ⟨e,h⟩
    · exact h
    · obtain ⟨i,h0,h1,hi⟩ := h
      have hi' := i.isLt
      change i.val < (S.wire e).length+1 at hi'
      have hlen := hu e
      by_cases hh : i.val=0
      · exact (h0 (Fin.ext hh)).elim
      · apply False.elim
        apply h1 (Fin.ext ?_)
        change i.val=(S.wire e).length
        omega⟩
  edge := Equiv.ofBijective (uniqueWireEdge S) (by
    constructor
    · intro a b hh
      by_contra hn
      have h := S.edge_disjoint a b hn
      rw [uniqueWire_membership S hu a,uniqueWire_membership S hu b,hh] at h
      exact Finset.disjoint_left.mp h (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    · intro e
      obtain ⟨a,ha⟩ := (Subdivision.mem_edges S e).mp (hE e)
      rw [uniqueWire_membership S hu] at ha
      exact ⟨a,(Finset.mem_singleton.mp ha).symm⟩)
  joins j a b := by
    have hW := uniqueWire_joins S hu j
    constructor
    · intro h
      change G.Joins (uniqueWireEdge S j) (S.branch a) (S.branch b)
      rcases h with h | h
      · rwa [h] at hW
      · rw [h] at hW
        exact hW.symm
    · intro h
      change G.Joins (uniqueWireEdge S j) (S.branch a) (S.branch b) at h
      rcases hW with hw|hw <;> rcases h with h|h
      · exact Or.inl (Prod.ext (S.branch.injective (congrArg Prod.fst (hw.symm.trans h)))
                              (S.branch.injective (congrArg Prod.snd (hw.symm.trans h))))
      · exact Or.inr (Prod.ext (S.branch.injective (congrArg Prod.fst (hw.symm.trans h)))
                              (S.branch.injective (congrArg Prod.snd (hw.symm.trans h))))
      · exact Or.inr (Prod.ext (S.branch.injective (congrArg Prod.snd (hw.symm.trans h)))
                              (S.branch.injective (congrArg Prod.fst (hw.symm.trans h))))
      · exact Or.inl (Prod.ext (S.branch.injective (congrArg Prod.snd (hw.symm.trans h)))
                              (S.branch.injective (congrArg Prod.fst (hw.symm.trans h))))

section Stage
variable [LinearOrder V] [Fintype E] [Fintype V] {R U₀ : Finset V}
variable (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
variable (hc : ThreeConnectedOnDeletion G)
variable (hE : A.support=Finset.univ) (hV : ∀ v,subdividedUses A.embed v)

include hc hE in
theorem BGStage.final_all_unit : ∀ j : A.Edge,(A.embed.wire j).length=1 := by
  let := A.edgeFinite
  let := A.nodeFinite
  have hh := Fintype.card_le_of_injective A.embed.branch A.embed.branch.injective
  exact all_wires_unit_of_spanning A.embed (A.size.trans hh) hc
    (fun e => by change e∈A.support; rw [hE]; exact Finset.mem_univ e)

def BGStage.finalNativeRelabel : GraphRelabel A.graph G :=
  let := A.edgeFinite
  unitSubdivisionIso A.embed (A.final_all_unit hc hE) (fun e => by change e∈A.support; rw [hE]; exact Finset.mem_univ e) hV

theorem BGStage.final_label (c : ↥R) : (A.finalNativeRelabel hc hE hV).node (A.label c)=c.1 :=
  A.label_branch c

def BGStage.finalFrameRelabel (complete : CompleteTerminals G R) : GraphRelabel (full A.frame) G where
  node := (A.frameRelabel complete).node.trans (A.finalNativeRelabel hc hE hV).node
  edge := (A.frameRelabel complete).edge.trans (A.finalNativeRelabel hc hE hV).edge
  joins e a b := ((A.frameRelabel complete).joins e a b).trans ((A.finalNativeRelabel hc hE hV).joins _ _ _)

theorem BGStage.finalFrame_label (complete : CompleteTerminals G R) (c : ↥R) :
    (A.finalFrameRelabel hc hE hV complete).node (.inr c)=c.1 := A.label_branch c

#print axioms BGStage.finalFrameRelabel
end Stage

#print axioms all_wires_unit_of_spanning
#print axioms unitSubdivisionIso
end
end Kuratowski.UnitRouting.Stage
