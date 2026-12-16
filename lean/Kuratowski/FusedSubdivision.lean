import Kuratowski.SubdivisionTraceLift

/-! Fuse the label clique without fusing distinct actual real wires. A wire
joining an old leaf ends at precisely that label, and no label is internal. -/
namespace Kuratowski.LabelContraction
open scoped Classical
universe u v e w u' e' w'
noncomputable section
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] {D : Frame U C E F} {D' : Frame U' C E' F'}
variable (S : Subdivision (full D) (full D'))
variable (hLabel : ∀ c : C,S.branch (.inr c)=.inr c)

include hLabel in
private theorem ordinary_branch (i : U) : ∃ j : U', S.branch (.inl i)=.inl j := by
  cases h : S.branch (.inl i) with
  | inl j => exact ⟨j,rfl⟩
  | inr c =>
    have hh := S.branch.injective (h.trans (hLabel c).symm)
    cases hh

def ordinaryImage (i : U) : U' := Classical.choose (ordinary_branch S hLabel i)
theorem ordinaryImage_spec (i : U) : S.branch (.inl i)=.inl (ordinaryImage S hLabel i) :=
  Classical.choose_spec (ordinary_branch S hLabel i)

def fusedBranch : Option U ↪ Option U' where
  toFun := Option.map (ordinaryImage S hLabel)
  inj' := by
    rintro (a|a) (b|b) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (Sum.inl.inj (S.branch.injective
        ((ordinaryImage_spec S hLabel a).trans ((congrArg Sum.inl (Option.some.inj h)).trans
          (ordinaryImage_spec S hLabel b).symm))))

include hLabel in
theorem fusedBranch_contract (i : U ⊕ C) :
    fusedBranch S hLabel (contract i)=contract (S.branch i) := by
  rcases i with i|i
  · rw [ordinaryImage_spec S hLabel]
    rfl
  · rw [hLabel]
    rfl

private abbrev P (j : E ⊕ F) := S.wire (expandMerged (C:=C) j)

private theorem left_real (j : E ⊕ F) :
    ∃ i : U, ((full D).ends (expandMerged (C:=C) j)).1=.inl i := by
  rcases j with e|f
  · exact ⟨(D.inside.ends e).1,rfl⟩
  · exact ⟨(D.foot f).1,rfl⟩

include hLabel in
private theorem wire_label_last (j : E ⊕ F) (i : Fin ((P S j).length+1)) (c : C)
    (hi : (P S j).vertex i=.inr c) : i=Fin.last (P S j).length := by
  by_contra hn
  have h0 : i≠0 := by
    intro hh
    obtain ⟨u,hu⟩ := left_real (D:=D) j
    rw [hh,(P S j).first,hu,ordinaryImage_spec S hLabel] at hi
    cases hi
  have hh := S.interior_avoids_branch (expandMerged (C:=C) j) (.inr c)
  rw [hLabel] at hh
  exact hh ⟨i,h0,hn,hi⟩

include hLabel in
private theorem fused_wire_vertex_injective (j : E ⊕ F) :
    Function.Injective (fun i => contract ((P S j).vertex i)) := by
  intro i k hh
  change contract ((P S j).vertex i) = contract ((P S j).vertex k) at hh
  cases hi : (P S j).vertex i with
  | inl a =>
    cases hk : (P S j).vertex k with
    | inl b =>
      rw [hi,hk] at hh
      exact (P S j).vertex.injective (hi.trans ((congrArg Sum.inl (Option.some.inj hh)).trans hk.symm))
    | inr c => rw [hi,hk] at hh; cases hh
  | inr a =>
    cases hk : (P S j).vertex k with
    | inl b => rw [hi,hk] at hh; cases hh
    | inr b => exact (wire_label_last S hLabel j i a hi).trans (wire_label_last S hLabel j k b hk).symm

include hLabel in
private theorem fused_wire_edge_real (j : E ⊕ F) (i : Fin (P S j).length) :
    ∃ e : E' ⊕ F', expandMerged (C:=C) e=(P S j).edge i := by
  cases hh : (P S j).edge i with
  | inl e => exact ⟨.inl e,rfl⟩
  | inr e =>
    rcases e with e|e
    · exact ⟨.inr e,rfl⟩
    · exfalso
      have ha := (P S j).adjacent i
      rw [hh] at ha
      have impossible {a b : C}
          (ha : (P S j).vertex i.castSucc=.inr a) (hb : (P S j).vertex i.succ=.inr b) : False :=
        (ne_of_lt Fin.castSucc_lt_succ)
          ((wire_label_last S hLabel j _ _ ha).trans (wire_label_last S hLabel j _ _ hb).symm)
      rcases ha with ha|ha
      · exact impossible (congrArg Prod.fst ha).symm (congrArg Prod.snd ha).symm
      · exact impossible (congrArg Prod.snd ha).symm (congrArg Prod.fst ha).symm

def fusedWireEdge (j : E ⊕ F) (i : Fin (P S j).length) : E' ⊕ F' :=
  Classical.choose (fused_wire_edge_real S hLabel j i)

theorem fusedWireEdge_spec (j : E ⊕ F) (i : Fin (P S j).length) :
    expandMerged (C:=C) (fusedWireEdge S hLabel j i)=(P S j).edge i :=
  Classical.choose_spec (fused_wire_edge_real S hLabel j i)

private theorem contract_merged (e : E ⊕ F) :
    (merged D).ends e = Prod.map contract contract ((full D).ends (expandMerged (C:=C) e)) := by
  cases e <;> rfl

private theorem contract_real_join (e : E' ⊕ F') {a b : U' ⊕ C}
    (h : (full D').Joins (expandMerged (C:=C) e) a b) :
    (merged D').Joins e (contract a) (contract b) := by
  rw [Graph.Joins,contract_merged]
  rcases h with h|h
  · exact Or.inl (congrArg (Prod.map contract contract) h)
  · exact Or.inr (congrArg (Prod.map contract contract) h)

def fusedWire (j : E ⊕ F) : (merged D').Path
    (fusedBranch S hLabel (merged D |>.ends j).1) (fusedBranch S hLabel (merged D |>.ends j).2) where
  length := (P S j).length
  positive := (P S j).positive
  vertex := ⟨fun i => contract ((P S j).vertex i),fused_wire_vertex_injective S hLabel j⟩
  edge := ⟨fusedWireEdge S hLabel j,fun i k hh => (P S j).edge.injective
    ((fusedWireEdge_spec S hLabel j i).symm.trans ((congrArg (expandMerged (C:=C)) hh).trans
      (fusedWireEdge_spec S hLabel j k)))⟩
  first := by
    rw [contract_merged]
    change contract ((P S j).vertex 0) = fusedBranch S hLabel (contract ((full D).ends (expandMerged j)).1)
    rw [fusedBranch_contract]
    exact congrArg contract (P S j).first
  last := by
    rw [contract_merged]
    change contract ((P S j).vertex _) = fusedBranch S hLabel (contract ((full D).ends (expandMerged j)).2)
    rw [fusedBranch_contract]
    exact congrArg contract (P S j).last
  adjacent := fun i => contract_real_join (fusedWireEdge S hLabel j i)
    ((fusedWireEdge_spec S hLabel j i).symm ▸ (P S j).adjacent i)

theorem fusedWire_support (j : E ⊕ F) :
    (fusedWire S hLabel j).edges.map (expandMerged (C:=C))=(P S j).edges := by
  rw [Graph.Path.edges,Graph.Path.edges,Finset.map_map]
  congr 1
  ext i
  exact fusedWireEdge_spec S hLabel j i

theorem fusedWire_interior_some (j : E ⊕ F) (a : U') :
    (fusedWire S hLabel j).Interior (some a) ↔ (P S j).Interior (.inl a) := by
  constructor
  · rintro ⟨i,h0,h1,hi⟩
    change contract ((P S j).vertex i)=some a at hi
    cases hh : (P S j).vertex i with
    | inl b =>
      rw [hh] at hi
      exact ⟨i,h0,h1,hh.trans (congrArg Sum.inl (Option.some.inj hi))⟩
    | inr b => rw [hh] at hi; cases hi
  · rintro ⟨i,h0,h1,hi⟩
    exact ⟨i,h0,h1,congrArg contract hi⟩

theorem fusedWire_interior_none (j : E ⊕ F) :
    ¬(fusedWire S hLabel j).Interior none := by
  rintro ⟨i,h0,h1,hi⟩
  change contract ((P S j).vertex i)=none at hi
  cases hh : (P S j).vertex i with
  | inl b => rw [hh] at hi; cases hi
  | inr c => exact h1 (wire_label_last S hLabel j i c hh)

def fusedSubdivision : Subdivision (merged D) (merged D') where
  branch := fusedBranch S hLabel
  wire := fusedWire S hLabel
  interior_avoids_branch j v h := by
    rcases v with v|v
    · exact fusedWire_interior_none S hLabel j h
    · change (fusedWire S hLabel j).Interior (some (ordinaryImage S hLabel v)) at h
      have hh := (fusedWire_interior_some S hLabel j _).mp h
      exact S.interior_avoids_branch _ (.inl v) (ordinaryImage_spec S hLabel v ▸ hh)
  internal_disjoint j k h a :=
    match a with
    | none => fun hj => (fusedWire_interior_none S hLabel j hj).elim
    | some a => fun hj hk =>
      S.internal_disjoint _ _ (fun h' => h ((expandMerged (C:=C)).injective h')) _
        ((fusedWire_interior_some S hLabel j a).mp hj) ((fusedWire_interior_some S hLabel k a).mp hk)
  edge_disjoint j k h := by
    have hh := S.edge_disjoint (expandMerged (C:=C) j) (expandMerged (C:=C) k)
      (fun h' => h ((expandMerged (C:=C)).injective h'))
    rw [←fusedWire_support S hLabel j,←fusedWire_support S hLabel k,Finset.disjoint_map] at hh
    exact hh

def fusedPick (j : E ⊕ F) : E' ⊕ F' :=
  fusedWireEdge S hLabel j ⟨(P S j).length-1,by have hp := (P S j).positive; omega⟩

theorem fusedPick_mem (j : E ⊕ F) :
    fusedPick S hLabel j ∈ ((fusedSubdivision S hLabel).wire j).edges :=
  ((fusedWire S hLabel j).mem_edges _).mpr ⟨⟨(P S j).length-1,by
    change (P S j).length-1 < (P S j).length
    have hp := (P S j).positive
    omega⟩,rfl⟩

theorem fusedPick_injective : Function.Injective (fusedPick S hLabel) := by
  intro i j h
  by_contra h'
  exact Finset.disjoint_left.mp ((fusedSubdivision S hLabel).edge_disjoint i j h')
    (fusedPick_mem S hLabel i) (h.symm ▸ fusedPick_mem S hLabel j)

theorem fusedPick_foot (a : F) :
    ∃ b : F', fusedPick S hLabel (.inr a)=.inr b ∧ (D'.foot b).2=(D.foot a).2 := by
  let j : E ⊕ F := .inr a
  let i : Fin (P S j).length := ⟨(P S j).length-1,by have hp := (P S j).positive; omega⟩
  have hi : i.succ=Fin.last (P S j).length := Fin.ext (by
    change (P S j).length-1+1=(P S j).length
    have hp := (P S j).positive
    omega)
  have he : (full D').Incident (expandMerged (C:=C) (fusedPick S hLabel j)) (.inr (D.foot a).2) := by
    have hh := ((P S j).adjacent i).incident_right
    rw [hi,(P S j).last] at hh
    change (full D').Incident ((P S j).edge i) (S.branch (.inr (D.foot a).2)) at hh
    rw [hLabel,←fusedWireEdge_spec S hLabel j i] at hh
    exact hh
  cases h : fusedPick S hLabel j with
  | inl e =>
    rw [h] at he
    rcases he with he|he <;> cases he
  | inr b =>
    refine ⟨b,rfl,?_⟩
    rw [h] at he
    rcases he with he|he
    · cases he
    · exact Sum.inr.inj he

theorem fusedPick_same_label {i j : E ⊕ F} (h : sameLabelOff D i j) :
    sameLabelOff D' (fusedPick S hLabel i) (fusedPick S hLabel j) := by
  obtain ⟨a,b,rfl,rfl,hab,hc⟩ := h
  obtain ⟨a',ha,ha'⟩ := fusedPick_foot S hLabel a
  obtain ⟨b',hb,hb'⟩ := fusedPick_foot S hLabel b
  refine ⟨a',b',ha,hb,?_,ha'.trans (hc.trans hb'.symm)⟩
  intro h
  exact hab (Sum.inr.inj (fusedPick_injective S hLabel (ha.trans (h ▸ hb.symm))))

theorem fusedSubdivision_clean [Fintype (E ⊕ F)] {z : (E ⊕ F) → BinaryCycles.F₂}
    (hz : z∈CleanTrace D) : (fusedSubdivision S hLabel).copyEdges z ∈ CleanTrace D' :=
  clean_trace_lift_of_full_subdivision D D' S (fusedSubdivision S hLabel) id hLabel
    (Function.surjective_id) (fun j => (fusedWire_support S hLabel j).symm) z hz

#print axioms fusedSubdivision
#print axioms fusedPick_same_label
#print axioms fusedSubdivision_clean
end
end Kuratowski.LabelContraction
