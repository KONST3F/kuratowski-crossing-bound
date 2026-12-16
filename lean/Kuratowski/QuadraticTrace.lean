import Kuratowski.FixedEdgeGeneral
import Kuratowski.PortCoordinates

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
noncomputable section
universe u v e w i
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

abbrev GramMat (I : Type i) := I → I → F₂

/-- All actual different-label paths, with no auxiliary clique edge or label
in the interior, as indicators on the originally identified edge space. -/
def CleanTrace : Set ((E ⊕ F) → F₂) :=
  {z | ∃ (c d : C) (Q : (full D).Path (.inr c) (.inr d)) (S : Finset (E ⊕ F)),
    (∀ x,Q.Interior x → ∃ u : U,x=.inl u) ∧ Q.edges=S.map (expandMerged (C:=C)) ∧ z=indicator S}

def sameLabelOff (x y : E ⊕ F) : Prop :=
  ∃ i j : F, x=.inr i ∧ y=.inr j ∧ i≠j ∧ (D.foot i).2=(D.foot j).2

def C3Target [DecidableEq U] [Fintype (E ⊕ F)] : Submodule F₂ (GramMat (E ⊕ F)) where
  carrier := {A | (∀ x y,A x y=A y x) ∧
    (∀ y,(fun x => A x y)∈cycle (merged D)) ∧
    (∀ x y,sameLabelOff D x y → A x y=0)}
  zero_mem' := ⟨fun _ _ => rfl,fun _ => (cycle (merged D)).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    intro A B hA hB
    refine ⟨?_,?_,?_⟩
    · intro x y
      change A x y + B x y = A y x + B y x
      rw [hA.1,hB.1]
    · intro y
      exact (cycle (merged D)).add_mem (hA.2.1 y) (hB.2.1 y)
    · intro x y h
      change A x y+B x y=0
      rw [hA.2.2 x y h,hB.2.2 x y h,add_zero]
  smul_mem' c A hA := by
    refine ⟨?_,?_,?_⟩
    · intro x y
      change c • A x y = c • A y x
      rw [hA.1]
    · intro y
      exact (cycle (merged D)).smul_mem c (hA.2.1 y)
    · intro x y h
      change c • A x y=0
      rw [hA.2.2 x y h,smul_zero]

def C3Gram : Submodule F₂ (GramMat (E ⊕ F)) :=
  Submodule.span F₂ (PortCoordinates.square '' CleanTrace D)

theorem cleanTrace_cycle [DecidableEq U] [Fintype (E ⊕ F)] {z : (E ⊕ F) → F₂}
    (h : z∈CleanTrace D) : z∈cycle (merged D) := by
  obtain ⟨c,d,Q,S,hQ,hEq,rfl⟩ := h
  change boundary (merged D) (indicator S)=0
  rw [boundary_indicator]
  calc
    _ = ∑ e∈Q.edges,mappedDir D e := by
      rw [hEq,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      exact (mappedDir_of_merged D e).symm
    _ = ∑ i : Fin Q.length, (atom (contract (Q.vertex i.castSucc)) +
          atom (contract (Q.vertex i.succ))) := by
      rw [Graph.Path.edges,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      exact mappedDir_joins D _ (Q.adjacent e)
    _ = 0 := by
      have hh := sum_path_endpoints
        (W := Option U → F₂) TripodRank.add_self_char_two
        (fun i : Fin (Q.length+1) => atom (contract (Q.vertex i)))
      rw [Q.first,Q.last] at hh
      exact hh.trans (TripodRank.add_self_char_two _)

theorem cleanTrace_no_same_label_pair {z : (E ⊕ F) → F₂} (h : z∈CleanTrace D)
    {x y : E ⊕ F} (hbad : sameLabelOff D x y) : z x*z y=0 := by
  obtain ⟨i,j,rfl,rfl,hij,he⟩ := hbad
  obtain ⟨c,d,Q,S,hQ,hEq,rfl⟩ := h
  by_cases hi : (.inr i : E ⊕ F)∈S <;> by_cases hj : (.inr j : E ⊕ F)∈S
  · have hI : (.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges :=
      hEq.symm ▸ Finset.mem_map.mpr ⟨_,hi,rfl⟩
    have hJ : (.inr (.inl j) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges :=
      hEq.symm ▸ Finset.mem_map.mpr ⟨_,hj,rfl⟩
    have hincI : (full D).Incident (.inr (.inl i)) (.inr (D.foot i).2) := Or.inr rfl
    have hincJ : (full D).Incident (.inr (.inl j)) (.inr (D.foot i).2) := he.symm ▸ Or.inr rfl
    rcases Q.visits_cases (Q.incident_vertex hI hincI) with hh|hh|hh
    · exact (hij (Sum.inl.inj (Sum.inr.inj
        (Q.initial_incident_unique hI hJ (hh ▸ hincI) (hh ▸ hincJ))))).elim
    · exact (hij (Sum.inl.inj (Sum.inr.inj
        (Q.terminal_incident_unique hI hJ (hh ▸ hincI) (hh ▸ hincJ))))).elim
    · obtain ⟨u,hu⟩ := hQ _ hh
      contradiction
  all_goals simp [indicator,hi,hj]

theorem gram_subset_target [DecidableEq U] [Fintype (E ⊕ F)] : C3Gram D ≤ C3Target D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨fun _ _ => mul_comm _ _,?_,fun _ _ => cleanTrace_no_same_label_pair D hz⟩
  intro y
  have he : (fun x => PortCoordinates.square z x y) = z y • z := by
    funext x
    exact mul_comm _ _
  rw [he]
  exact (cycle (merged D)).smul_mem _ (cleanTrace_cycle D hz)

theorem internal_trace_clean (f : E) {z : (E ⊕ F) → F₂} (hz : z∈InternalTrace D f) :
    z∈CleanTrace D ∧ z (.inl f)=1 := by
  obtain ⟨c,d,Q,hQ,hf,rfl⟩ := hz
  have hEq := realPart_map Q.edges (external_edge_real D Q hQ f hf)
  refine ⟨⟨c,d,Q,realPart Q.edges,hQ,hEq.symm,rfl⟩,?_⟩
  rw [realPart_indicator]
  change indicator Q.edges (.inl f : FullEdge (C:=C) (E:=E) (F:=F)) = 1
  simp [indicator,hf]

theorem label_trace_clean [de : DecidableEq (E ⊕ F)] (f : F) {z : (E ⊕ F) → F₂} (hz : z∈LabelTrace D f) :
    z∈CleanTrace D ∧ z (.inr f)=1 := by
  have hd : de = @instDecidableEqSum E F (Classical.decEq E) (Classical.decEq F) := Subsingleton.elim _ _
  subst de
  obtain ⟨l,Q,S,_,hQ,hf,hEq,rfl⟩ := hz
  exact ⟨⟨_,_,Q,S,hQ,hEq,rfl⟩,by simp [indicator,hf]⟩

def rowMap (t : E ⊕ F) : GramMat (E ⊕ F) →ₗ[F₂] ((E ⊕ F) → F₂) where
  toFun A x := A x t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem internal_projection_surj [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ x y,x≠y → Nonempty (D.inside.Path x y)) (f : E) :
    cycle (merged D) ≤ (C3Gram D).map (rowMap (.inl f)) := by
  rw [← c3_1_general D hG conn hC hu f]
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨h,hf⟩ := internal_trace_clean D f hz
  exact ⟨PortCoordinates.square z,Submodule.subset_span ⟨z,h,rfl⟩,
    funext (fun x => by change z x*z (.inl f)=z x; rw [hf,mul_one])⟩

theorem foot_projection_surj [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C]
    [DecidableEq (E ⊕ F)] [Fintype (E ⊕ F)]
    (hG : D.inside.Loopless) (conn : FullConnection D) (f : F)
    [DecidableEq (Kept D f)] [Fintype (Kept D f)]
    (b : C) (hb : b≠(D.foot f).2)
    (hu : ∀ x y,x≠y → Nonempty (D.inside.Path x y)) :
    cycle (merged D) ⊓ zeroDeleted D f ≤ (C3Gram D).map (rowMap (.inr f)) := by
  rw [← c3_2_external_span_eq D f hG conn b hb hu]
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨h,hf⟩ := label_trace_clean D f hz
  exact ⟨PortCoordinates.square z,Submodule.subset_span ⟨z,h,rfl⟩,
    funext (fun x => by change z x*z (.inr f)=z x; rw [hf,mul_one])⟩

/-- The actual new-row projection of every admissible matrix can be reproduced
by native path squares when the selected edge is internal. -/
theorem c3_ear_internal_projection [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ x y,x≠y → Nonempty (D.inside.Path x y)) (f : E) :
    (C3Target D).map (rowMap (.inl f)) ≤ (C3Gram D).map (rowMap (.inl f)) := by
  rintro _ ⟨A,hA,rfl⟩
  exact internal_projection_surj D hG conn hC hu f (hA.2.1 _)

/-- The foot-row containment is exact with the same-label deletions, not the
whole cycle space. The diagonal entry of the chosen foot remains free. -/
theorem c3_ear_foot_projection [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C]
    [DecidableEq (E ⊕ F)] [Fintype (E ⊕ F)]
    (hG : D.inside.Loopless) (conn : FullConnection D) (f : F)
    [DecidableEq (Kept D f)] [Fintype (Kept D f)]
    (b : C) (hb : b≠(D.foot f).2)
    (hu : ∀ x y,x≠y → Nonempty (D.inside.Path x y)) :
    (C3Target D).map (rowMap (.inr f)) ≤ (C3Gram D).map (rowMap (.inr f)) := by
  rintro _ ⟨A,hA,rfl⟩
  apply foot_projection_surj D hG conn f b hb hu
  refine ⟨hA.2.1 _,?_⟩
  intro i hi
  cases i with
  | inl i => exact (hi trivial).elim
  | inr i =>
    have hn : i≠f := fun he => hi (Or.inr he)
    have hL : (D.foot i).2=(D.foot f).2 := not_not.mp (fun h => hi (Or.inl h))
    exact hA.2.2 _ _ ⟨i,f,rfl,rfl,hn,hL⟩

end
end Kuratowski.LabelContraction

namespace Kuratowski.TripodRank
noncomputable section
universe u v x y
variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {X : Type x} [AddCommGroup X] [Module K X]
variable {Y : Type y} [AddCommGroup Y] [Module K Y]

/-- Projection and kernel compose exact span, independent of dimension counts. -/
theorem exact_of_projection (M T : Submodule K V) (p : V →ₗ[K] X)
    (hMT : M ≤ T) (hker : T ⊓ LinearMap.ker p ≤ M) (him : T.map p ≤ M.map p) : M=T := by
  apply le_antisymm hMT
  intro x hx
  obtain ⟨y,hy,he⟩ : p x∈M.map p := him ⟨x,hx,rfl⟩
  have hh : x-y∈T ⊓ LinearMap.ker p :=
    ⟨T.sub_mem hx (hMT hy),by change p (x-y)=0; rw [map_sub,he,sub_self]⟩
  have heq : x-y+y=x := sub_add_cancel x y
  exact heq ▸ M.add_mem (hker hh) hy

/-- Two nested projections, with the old stage precisely in both kernels. -/
theorem exact_of_two_projections (M T : Submodule K V) (p : V →ₗ[K] X) (q : V →ₗ[K] Y)
    (hMT : M≤T) (hker : (T ⊓ LinearMap.ker q) ⊓ LinearMap.ker p ≤ M)
    (hrect : (T ⊓ LinearMap.ker q).map p ≤ (M ⊓ LinearMap.ker q).map p)
    (hdiag : T.map q ≤ M.map q) : M=T := by
  have hm : M ⊓ LinearMap.ker q ≤ T ⊓ LinearMap.ker q := inf_le_inf_right _ hMT
  have hk : (T ⊓ LinearMap.ker q) ⊓ LinearMap.ker p ≤ M ⊓ LinearMap.ker q :=
    le_inf hker (fun _ hx => hx.1.2)
  have he := exact_of_projection _ _ p hm hk hrect
  exact exact_of_projection M T q hMT (he ▸ inf_le_left) hdiag

end
end Kuratowski.TripodRank
#print axioms Kuratowski.LabelContraction.gram_subset_target
#print axioms Kuratowski.LabelContraction.c3_ear_internal_projection
#print axioms Kuratowski.LabelContraction.c3_ear_foot_projection
#print axioms Kuratowski.TripodRank.exact_of_two_projections

