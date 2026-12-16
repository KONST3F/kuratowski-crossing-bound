import Kuratowski.MarkedFrame
import Kuratowski.SubdivisionTraceKernel

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
open BinaryCycles
noncomputable section
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}

/-- Labels are preserved bijectively and all edge IDs are retained exactly. -/
structure FrameRelabel (D : Frame U C E F) (D' : Frame U' C' E' F') where
  fullIso : GraphRelabel (full D) (full D')
  label : C ≃ C'
  mark : ∀ c,fullIso.node (.inr c)=.inr (label c)

namespace FrameRelabel
variable (I : FrameRelabel D D')

def symm : FrameRelabel D' D where
  fullIso := I.fullIso.symm
  label := I.label.symm
  mark c := I.fullIso.node.symm_apply_eq.mpr (by rw [I.mark,I.label.apply_symm_apply])

private theorem inside_exists (a : U) : ∃ b : U',I.fullIso.node (.inl a)=.inl b := by
  cases h : I.fullIso.node (.inl a) with
  | inl b => exact ⟨b,rfl⟩
  | inr c =>
    have hh := I.fullIso.node.injective (h.trans ((I.mark (I.label.symm c)).trans
      (congrArg Sum.inr (I.label.apply_symm_apply c))).symm)
    cases hh

def insideMap (a : U) : U' := Classical.choose (I.inside_exists a)
theorem inside_spec (a : U) : I.fullIso.node (.inl a)=.inl (I.insideMap a) :=
  Classical.choose_spec (I.inside_exists a)

def insideEquiv : U ≃ U' := Equiv.ofBijective I.insideMap ⟨
  fun a b h => Sum.inl.inj (I.fullIso.node.injective ((I.inside_spec a).trans
    ((congrArg Sum.inl h).trans (I.inside_spec b).symm))),
  fun b => by
    let a := I.symm.insideMap b
    have h := I.symm.inside_spec b
    change I.fullIso.node.symm (.inl b) = .inl a at h
    have hh := congrArg I.fullIso.node h
    rw [Equiv.apply_symm_apply,I.inside_spec] at hh
    exact ⟨a,(Sum.inl.inj hh).symm⟩⟩

def fusedNode : Option U ≃ Option U' := Equiv.optionCongr I.insideEquiv

theorem fusedNode_commute (a : U ⊕ C) :
    I.fusedNode (contract a)=contract (I.fullIso.node a) := by
  rcases a with a|c
  · rw [I.inside_spec]
    rfl
  · rw [I.mark]
    rfl

private theorem real_iff_inside_incident (e : FullEdge (C:=C) (E:=E) (F:=F)) :
    (∃ i : E ⊕ F, expandMerged (C:=C) i=e) ↔ ∃ a : U,(full D).Incident e (.inl a) := by
  rcases e with e|e
  · exact ⟨fun _ => ⟨(D.inside.ends e).1,Or.inl rfl⟩,fun _ => ⟨.inl e,rfl⟩⟩
  rcases e with f|q
  · exact ⟨fun _ => ⟨(D.foot f).1,Or.inl rfl⟩,fun _ => ⟨.inr f,rfl⟩⟩
  · constructor
    · rintro ⟨i,h⟩
      rcases i with i|i <;> cases h
    · rintro ⟨a,h⟩
      rcases h with h|h <;> cases h

private theorem real_exists (e : E ⊕ F) :
    ∃ i : E' ⊕ F',expandMerged (C:=C') i=I.fullIso.edge (expandMerged (C:=C) e) := by
  have hh : ∃ a : U,(full D).Incident ((expandMerged (C:=C)) e) (.inl a) :=
    (real_iff_inside_incident ((expandMerged (C:=C)) e)).mp ⟨e,rfl⟩
  obtain ⟨a,ha⟩ := hh
  let j := expandMerged (C:=C) e
  have hj : (full D).Joins j (.inl a) ((full D).ends j).2 ∨
      (full D).Joins j (.inl a) ((full D).ends j).1 := by
    rcases ha with ha|ha
    · exact Or.inl (Or.inl (Prod.ext ha rfl))
    · exact Or.inr (Or.inr (Prod.ext rfl ha))
  apply (real_iff_inside_incident (I.fullIso.edge j)).mpr
  refine ⟨I.insideMap a,?_⟩
  rcases hj with hj|hj
  · have h := (I.fullIso.joins _ _ _).mp hj |>.incident_left
    rw [I.inside_spec] at h
    exact h
  · have h := (I.fullIso.joins _ _ _).mp hj |>.incident_left
    rw [I.inside_spec] at h
    exact h

def realMap (e : E ⊕ F) : E' ⊕ F' := Classical.choose (I.real_exists e)
theorem real_spec (e : E ⊕ F) :
    expandMerged (C:=C') (I.realMap e)=I.fullIso.edge (expandMerged (C:=C) e) :=
  Classical.choose_spec (I.real_exists e)

def real : (E ⊕ F) ≃ (E' ⊕ F') := Equiv.ofBijective I.realMap ⟨
  fun a b h => expandMerged.injective (I.fullIso.edge.injective
    ((I.real_spec a).symm.trans ((congrArg expandMerged h).trans (I.real_spec b)))),
  fun b => by
    let a := I.symm.realMap b
    have h := I.symm.real_spec b
    change expandMerged (C:=C) a=I.fullIso.edge.symm (expandMerged (C:=C') b) at h
    have hh := congrArg I.fullIso.edge h
    rw [Equiv.apply_symm_apply] at hh
    exact ⟨a,expandMerged.injective ((I.real_spec a).trans hh)⟩⟩

theorem real_commute (j : E ⊕ F) :
    expandMerged (C:=C') (I.real j) = I.fullIso.edge (expandMerged (C:=C) j) := I.real_spec j

private theorem merged_ends {U C E F : Type*} (D : Frame U C E F) [LinearOrder C] (j : E ⊕ F) :
    (merged D).ends j = Prod.map contract contract ((full D).ends (expandMerged (C:=C) j)) := by
  cases j <;> rfl

def fused : GraphRelabel (merged D) (merged D') where
  node := I.fusedNode
  edge := I.real
  joins j a b := by
    let e := expandMerged (C:=C) j
    have hp := (I.fullIso.joins e _ _).mp (Or.inl rfl : (full D).Joins e _ _)
    rw [← I.real_commute j] at hp
    have hc : (merged D').Joins (I.real j) (I.fusedNode (merged D |>.ends j).1) (I.fusedNode (merged D |>.ends j).2) := by
      rw [Graph.Joins,merged_ends D',merged_ends D]
      change _ = (I.fusedNode (contract _),I.fusedNode (contract _)) ∨
        _ = (I.fusedNode (contract _),I.fusedNode (contract _))
      simp only [I.fusedNode_commute]
      rcases hp with h|h
      · exact Or.inl (congrArg (Prod.map contract contract) h)
      · exact Or.inr (congrArg (Prod.map contract contract) h)
    constructor
    · intro h
      rcases h with h|h
      · rwa [h] at hc
      · rw [h] at hc
        exact hc.symm
    · intro h
      rcases hc with hc|hc <;> rcases h with h|h
      · exact Or.inl (Prod.ext (I.fusedNode.injective (congrArg Prod.fst (hc.symm.trans h)))
                              (I.fusedNode.injective (congrArg Prod.snd (hc.symm.trans h))))
      · exact Or.inr (Prod.ext (I.fusedNode.injective (congrArg Prod.fst (hc.symm.trans h)))
                              (I.fusedNode.injective (congrArg Prod.snd (hc.symm.trans h))))
      · exact Or.inr (Prod.ext (I.fusedNode.injective (congrArg Prod.snd (hc.symm.trans h)))
                              (I.fusedNode.injective (congrArg Prod.fst (hc.symm.trans h))))
      · exact Or.inl (Prod.ext (I.fusedNode.injective (congrArg Prod.snd (hc.symm.trans h)))
                              (I.fusedNode.injective (congrArg Prod.fst (hc.symm.trans h))))

theorem real_foot (f : F) :
    ∃ f' : F',I.real (.inr f)=.inr f' ∧ (D'.foot f').2=I.label (D.foot f).2 := by
  have h := (I.fullIso.joins (.inr (.inl f)) (.inl (D.foot f).1) (.inr (D.foot f).2)).mp (Or.inl rfl)
  change (full D').Joins (I.fullIso.edge (expandMerged (C:=C) (.inr f))) _ _ at h
  rw [←I.real_commute (.inr f),I.inside_spec,I.mark] at h
  cases hh : I.real (.inr f) with
  | inl e =>
    rw [hh] at h
    rcases h with h|h
    · have h' := congrArg Prod.snd h
      cases h'
    · have h' := congrArg Prod.fst h
      cases h'
  | inr f' =>
    refine ⟨f',rfl,?_⟩
    rw [hh] at h
    rcases h with h|h
    · exact Sum.inr.inj (congrArg Prod.snd h)
    · have h' := congrArg Prod.fst h
      cases h'

theorem real_same_label {i j : E ⊕ F} (h : sameLabelOff D i j) :
    sameLabelOff D' (I.real i) (I.real j) := by
  obtain ⟨f,g,rfl,rfl,hfg,hl⟩ := h
  obtain ⟨f',hf,hf'⟩ := I.real_foot f
  obtain ⟨g',hg,hg'⟩ := I.real_foot g
  refine ⟨f',g',hf,hg,?_,hf'.trans ((congrArg I.label hl).trans hg'.symm)⟩
  intro h
  exact hfg (Sum.inr.inj (I.real.injective (hf.trans ((congrArg Sum.inr h).trans hg.symm))))

theorem real_symm (e : E' ⊕ F') : I.symm.real e = I.real.symm e := by
  apply I.real.injective
  apply (expandMerged (C:=C')).injective
  rw [I.real_commute,Equiv.apply_symm_apply]
  have h := I.symm.real_commute e
  change expandMerged (C:=C) (I.symm.real e)=I.fullIso.edge.symm (expandMerged (C:=C') e) at h
  rw [h,Equiv.apply_symm_apply]

def vector (z : (E ⊕ F) → F₂) : (E' ⊕ F') → F₂ :=
  fun j => z (I.real.symm j)

def matrices : GramMat (E ⊕ F) →ₗ[F₂] GramMat (E' ⊕ F') where
  toFun M i j := M (I.real.symm i) (I.real.symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem clean (z : (E ⊕ F) → F₂) (hz : z∈CleanTrace D) :
    I.vector z∈CleanTrace D' := by
  obtain ⟨c,d,P,S,hP,hS,rfl⟩ := hz
  let Q := I.fullIso.path P
  let Q' := Q.adjust (I.mark c) (I.mark d)
  refine ⟨I.label c,I.label d,Q',S.map I.real.toEmbedding,?_,?_,?_⟩
  · intro x hx
    have hx' := ((Graph.Path.adjust_interior _ _ _ _).mp hx)
    obtain ⟨u,hu⟩ := hP _ ((I.fullIso.path_interior P x).mp hx')
    exact ⟨I.insideMap u,
      ((I.fullIso.node.apply_symm_apply x).symm.trans (congrArg I.fullIso.node hu)).trans (I.inside_spec u)⟩
  · rw [Graph.Path.adjust_edges,GraphRelabel.path_edges,hS,Finset.map_map,Finset.map_map]
    congr 1
    ext j
    exact (I.real_commute j).symm
  · funext j
    have h : I.real.symm j∈S ↔ j∈S.map I.real.toEmbedding := (Finset.mem_map_equiv).symm
    unfold vector indicator
    by_cases hj : I.real.symm j∈S
    · rw [ite_eq_left hj,ite_eq_left (h.mp hj)]
    · rw [ite_eq_right hj,ite_eq_right (fun k => hj (h.mpr k))]

theorem gram_forward {M : GramMat (E ⊕ F)} (hM : M∈C3Gram D) : I.matrices M∈C3Gram D' := by
  have h : (C3Gram D).map I.matrices ≤ C3Gram D' := by
    unfold C3Gram
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨I.vector z,I.clean z hz,rfl⟩
  exact h ⟨M,hM,rfl⟩

section Target
variable [DecidableEq U] [DecidableEq U'] [Fintype U] [Fintype U'] [Fintype (E ⊕ F)] [Fintype (E' ⊕ F')]

omit [Fintype U'] in
theorem cycle_forward {z : (E ⊕ F) → F₂} (h : z∈cycle (merged D)) :
    I.vector z∈cycle (merged D') := by
  let J := I.fused
  let L : Option U → Option U' → F₂ := fun a => BinaryCycles.atom (J.node a)
  have he (j : E ⊕ F) : potential L (edgeDir (merged D) j)=edgeDir (merged D') (I.real j) := by
    have hh := edgeDir_joins (merged D') (I.real j)
      ((J.joins j _ _).mp (Or.inl rfl : (merged D).Joins j _ _))
    calc
      _ = BinaryCycles.atom (J.node ((merged D).ends j).1) +
          BinaryCycles.atom (J.node ((merged D).ends j).2) := by simp only [edgeDir,map_add,potential_atom,L]
      _ = _ := hh.symm
  have hc : boundary (merged D) z=0 := h
  have hh := congrArg (potential L) hc
  change potential L (∑ e : E ⊕ F,z e • edgeDir (merged D) e)=potential L 0 at hh
  simp only [map_sum,map_smul,he,map_zero] at hh
  change (∑ e : E' ⊕ F',I.vector z e • edgeDir (merged D') e)=0
  rw [← Equiv.sum_comp I.real]
  simpa only [vector,Equiv.symm_apply_apply] using hh

omit [Fintype U'] in
theorem target_forward {M : GramMat (E ⊕ F)} (hM : M∈C3Target D) :
    I.matrices M∈C3Target D' := by
  refine ⟨fun _ _ => hM.1 _ _,fun j => I.cycle_forward (hM.2.1 (I.real.symm j)),?_⟩
  intro i j h
  have hh := I.symm.real_same_label h
  rw [I.real_symm i,I.real_symm j] at hh
  exact hM.2.2 _ _ hh

omit [DecidableEq U] [DecidableEq U'] [Fintype U] [Fintype U'] [Fintype (E ⊕ F)] [Fintype (E' ⊕ F')] in
theorem matrices_inverse (M : GramMat (E' ⊕ F')) : I.matrices (I.symm.matrices M)=M := by
  have hh : I.symm.real=I.real.symm := Equiv.ext (I.real_symm)
  funext a b
  change M (I.symm.real.symm (I.real.symm a)) (I.symm.real.symm (I.real.symm b))=M a b
  rw [hh,Equiv.symm_symm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [Fintype U] in
include I in
theorem gram_exact_forward (h : C3Gram D = C3Target D) : C3Gram D' = C3Target D' := by
  apply le_antisymm (gram_subset_target D')
  intro M hm
  have hp := target_forward (I.symm) hm
  rw [←h] at hp
  have hq := I.gram_forward hp
  rw [I.matrices_inverse] at hq
  exact hq

include I in
theorem gram_exact_iff : C3Gram D = C3Target D ↔ C3Gram D' = C3Target D' :=
  ⟨gram_exact_forward I,gram_exact_forward (I.symm)⟩

#print axioms gram_exact_iff
end Target

#print axioms fused
#print axioms real_same_label
#print axioms gram_forward
end FrameRelabel
end
end Kuratowski.LabelContraction
