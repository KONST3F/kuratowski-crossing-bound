import Kuratowski.SubdivisionTraceLift

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
open BinaryCycles
noncomputable section
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable (D : Frame U C E F) (D' : Frame U' C' E' F')
variable [Fintype (E ⊕ F)] [Fintype (E' ⊕ F')] [Fintype U]
open TripodRank.Gram
abbrev SplitTripodMat := Mat F₂ (E ⊕ F)

/-- Actual old edge copies and the three genuine new edge IDs at one center.
The incidence coefficients in the last two fields are read on the real merged
graph, not imposed on a purported path span. -/
structure TripodView where
  old : Subdivision (merged D) (merged D')
  key : (Fin 3 ⊕ (E ⊕ F)) ≃ (E' ⊕ F')
  old_one : ∀ e,(old.wire e).edges={key (.inr e)}
  center : U'
  center_new : ∀ i, edgeDir (merged D') (key (.inl i)) (some center)=1
  center_old : ∀ e, edgeDir (merged D') (key (.inr e)) (some center)=0

namespace TripodView
variable {D D'} (K : TripodView D D')

def readMat : GramMat (E' ⊕ F') →ₗ[F₂] SplitTripodMat (E:=E) (F:=F) where
  toFun A i j := A (K.key i) (K.key j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder C] [LinearOrder C'] [Fintype (E ⊕ F)] [Fintype (E' ⊕ F')] [Fintype U] in
theorem readMat_injective : Function.Injective K.readMat := by
  intro A B he
  funext x y
  obtain ⟨i,rfl⟩ := K.key.surjective x
  obtain ⟨j,rfl⟩ := K.key.surjective y
  exact congrFun (congrFun he i) j

def ok (g : Fin 3) (x : (E ⊕ F) → F₂) : Prop :=
  ∃ z∈CleanTrace D', (∀ i,z (K.key (.inl i))=pattern g i) ∧ (∀ e,z (K.key (.inr e))=x e)

omit [LinearOrder C] [Fintype (E ⊕ F)] [Fintype (E' ⊕ F')] [Fintype U] in
theorem ok_square (g : Fin 3) (x : (E ⊕ F) → F₂) (hx : K.ok g x) :
    rank1 (pattern g) x ∈ (C3Gram D').map K.readMat := by
  obtain ⟨z,hz,hnew,hold⟩ := hx
  refine ⟨PortCoordinates.square z,Submodule.subset_span ⟨z,hz,rfl⟩,?_⟩
  have he (i : Fin 3 ⊕ (E ⊕ F)) : z (K.key i)=Sum.elim (pattern g) x i := by
    cases i with
    | inl i => exact hnew i
    | inr i => exact hold i
  funext i j
  change z (K.key i)*z (K.key j)=_
  rw [he,he]
  rfl

omit [LinearOrder C] [LinearOrder C'] [Fintype U] in
theorem center_sum (z : (E' ⊕ F') → F₂) (hz : z∈cycle (merged D')) :
    z (K.key (.inl 0))+z (K.key (.inl 1))+z (K.key (.inl 2))=0 := by
  have h := congrFun (show boundary (merged D') z=0 from hz) (.some K.center)
  change (∑ e,z e • edgeDir (merged D') e) (.some K.center)=0 at h
  rw [Finset.sum_apply] at h
  change (∑ e,z e * edgeDir (merged D') e (.some K.center))=0 at h
  rw [← Equiv.sum_comp K.key, Fintype.sum_sum_type] at h
  simpa [K.center_new,K.center_old,Fin.sum_univ_three] using h

omit [LinearOrder C] [LinearOrder C'] [Fintype U] in
theorem new_square_zero (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D')
    (hd : diagonal (K.readMat A)=0) (i j : Fin 3) : A (K.key (.inl i)) (K.key (.inl j))=0 := by
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  have h2 := congrFun hd 2
  change A (K.key (.inl 1)) (K.key (.inl 2))=0 at h0
  change A (K.key (.inl 0)) (K.key (.inl 2))=0 at h1
  change A (K.key (.inl 0)) (K.key (.inl 1))=0 at h2
  have h0' := (hA.1 (K.key (.inl 2)) (K.key (.inl 1))).trans h0
  have h1' := (hA.1 (K.key (.inl 2)) (K.key (.inl 0))).trans h1
  have h2' := (hA.1 (K.key (.inl 1)) (K.key (.inl 0))).trans h2
  have hd0 := K.center_sum (fun e => A e (K.key (.inl 0))) (hA.2.1 _)
  have hd1 := K.center_sum (fun e => A e (K.key (.inl 1))) (hA.2.1 _)
  have hd2 := K.center_sum (fun e => A e (K.key (.inl 2))) (hA.2.1 _)
  rw [h2',h1',add_zero,add_zero] at hd0
  rw [h2,h0',zero_add,add_zero] at hd1
  rw [h1,h0,zero_add,zero_add] at hd2
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h0' | exact h1' | exact h2' | exact hd0 | exact hd1 | exact hd2

omit [LinearOrder C] [LinearOrder C'] in
theorem old_column_at_new (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D')
    (hd : diagonal (K.readMat A)=0) (j : Fin 3) :
    (fun e => A (K.key (.inl j)) (K.key (.inr e)))∈cycle (merged D) := by
  have oldPick (e : E ⊕ F) : K.key (.inr e)∈(K.old.wire e).edges := by rw [K.old_one]; simp
  have hz (e : E' ⊕ F') (he : e∉K.old.edges) : A (K.key (.inl j)) e=0 := by
    obtain ⟨i,rfl⟩ := K.key.surjective e
    cases i with
    | inl i => exact K.new_square_zero A hA hd j i
    | inr i => exact (he ((K.old.mem_edges _).mpr ⟨i,oldPick i⟩)).elim
  have hc : (fun e => A (K.key (.inl j)) e) ∈ cycle (merged D') :=
    (funext (fun e => hA.1 e (K.key (.inl j)))) ▸ hA.2.1 _
  exact K.old.compress_cycle (fun e => K.key (.inr e)) oldPick (fun e => A (K.key (.inl j)) e) hc hz

omit [LinearOrder C] [LinearOrder C'] [Fintype U] in
theorem rect_sum_zero (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D') :
    (rect (K.readMat A)).1 + (rect (K.readMat A)).2.1 + (rect (K.readMat A)).2.2 = 0 := by
  funext e
  exact K.center_sum (fun t => A t (K.key (.inr e))) (hA.2.1 _)

omit [LinearOrder C] [LinearOrder C'] [Fintype U] in
theorem zero_new_rows (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D')
    (hd : diagonal (K.readMat A)=0) (hr : rect (K.readMat A)=0) :
    ∀ e∉K.old.edges,∀ y,A e y=0 := by
  intro e he y
  obtain ⟨i,rfl⟩ := K.key.surjective e
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := K.key.surjective y
    cases j with
    | inl j => exact K.new_square_zero A hA hd i j
    | inr j =>
      have hr0 := congrFun (congrArg Prod.fst hr) j
      have hr1 := congrFun (congrArg (fun x : RectVec (E ⊕ F) => x.2.1) hr) j
      have hr2 := congrFun (congrArg (fun x : RectVec (E ⊕ F) => x.2.2) hr) j
      fin_cases i <;> first | exact hr0 | exact hr1 | exact hr2
  | inr i =>
    exact (he ((K.old.mem_edges _).mpr ⟨i,by rw [K.old_one]; simp⟩)).elim

omit [LinearOrder C] [LinearOrder C'] [Fintype (E ⊕ F)] [Fintype U] in
theorem foot_row_zero_old_label (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D')
    (i : Fin 3) (new : F') (hn : K.key (.inl i)=.inr new)
    (label : C → C') (c : C) (hc : (D'.foot new).2=label c)
    (hfoot : ∀ (l : F),∃ j : F',K.key (.inr (.inr l))=.inr j ∧ (D'.foot j).2=label (D.foot l).2) :
    ∀ l : F,(D.foot l).2=c → A (K.key (.inl i)) (K.key (.inr (.inr l)))=0 := by
  intro l hl
  obtain ⟨j,hj,hj'⟩ := hfoot l
  have hne : new≠j := by
    intro he
    have hh := K.key.injective (hn.trans ((congrArg Sum.inr he).trans hj.symm))
    contradiction
  exact hA.2.2 _ _ ⟨new,j,hn,hj,hne,hc.trans ((congrArg label hl.symm).trans hj'.symm)⟩

/-- Exact tripod transition with actual new-edge incidence and the three
native path families. The mixer receives the original native admissible matrix,
after removal of its new-new off-diagonal entries. -/
theorem native_tripod_transition
    (hbad : ∀ x y,sameLabelOff D x y →
      sameLabelOff D' (K.key (.inr x)) (K.key (.inr y)))
    (hClean : ∀ z∈CleanTrace D,K.old.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (hNonempty : ∀ g,∃ x,K.ok g x)
    (A B C : Submodule F₂ ((E ⊕ F) → F₂))
    (ha : A ≤ differenceSpan K.ok 2) (hb : B ≤ differenceSpan K.ok 1)
    (hc : C ≤ differenceSpan K.ok 0)
    (hMix : ∀ T∈C3Target D',diagonal (K.readMat T)=0 →
      rect (K.readMat T) ∈ LinearMap.range (TripodRank.mixing A B C)) :
    C3Gram D' = C3Target D' := by
  let M := (C3Gram D').map K.readMat
  let T := (C3Target D').map K.readMat
  have hMT : M≤T := Submodule.map_mono (gram_subset_target D')
  have hh : M=T := by
    apply tripod_exact_transition K.ok M T K.ok_square hNonempty A B C ha hb hc hMT
    · rintro X ⟨⟨⟨Y,hY,rfl⟩,hDiag⟩,hRect⟩
      have hDiag' : diagonal (K.readMat Y)=0 := hDiag
      have hRect' : rect (K.readMat Y)=0 := hRect
      have hpick (e : E ⊕ F) : K.key (.inr e)∈(K.old.wire e).edges := by rw [K.old_one]; simp
      exact ⟨Y,c3_subdivision_zero_kernel D D' K.old (fun e => K.key (.inr e)) hpick hbad hClean
        hOld Y hY (K.zero_new_rows Y hY hDiag' hRect'),rfl⟩
    · rintro X ⟨⟨Y,hY,rfl⟩,hDiag⟩
      exact hMix Y hY hDiag
  apply le_antisymm (gram_subset_target D')
  intro X hx
  obtain ⟨Y,hY,hXY⟩ : K.readMat X∈M := hh.symm ▸ (show K.readMat X∈T from ⟨X,hx,rfl⟩)
  exact (K.readMat_injective hXY) ▸ hY

variable (D) in
/-- The subspace with every foot of a fixed old label zero. -/
def zeroLabel (c : C) : Submodule F₂ ((E ⊕ F) → F₂) where
  carrier := {z | ∀ l : F,(D.foot l).2=c → z (.inr l)=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy l h
    change x (.inr l)+y (.inr l)=0
    rw [hx l h,hy l h,add_zero]
  smul_mem' := by
    intro c x hx l h
    change c • x (.inr l)=0
    rw [hx l h,smul_zero]

def optionalEval (e : Option E) : ((E ⊕ F) → F₂) →ₗ[F₂] F₂ :=
  e.elim 0 (fun e => LinearMap.proj (.inl e))

theorem native_three_internal_transition
    (hbad : ∀ x y,sameLabelOff D x y →
      sameLabelOff D' (K.key (.inr x)) (K.key (.inr y)))
    (hClean : ∀ z∈CleanTrace D,K.old.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (hNonempty : ∀ g,∃ x,K.ok g x)
    (es : Fin 3 → Option E)
    (hEval : ∀ c : Fin 3 → F₂,(∀ i,es i=none → c i=0) →
      ∃ z∈cycle (merged D),∀ i,optionalEval (F:=F) (es i) z=c i)
    (hFamily : ∀ i,cycle (merged D) ⊓ LinearMap.ker (optionalEval (F:=F) (es i)) ≤
      differenceSpan K.ok i) :
    C3Gram D' = C3Target D' := by
  apply K.native_tripod_transition hbad hClean hOld hNonempty _ _ _
    (hFamily 2) (hFamily 1) (hFamily 0)
  intro Q hQ hd
  refine TripodRank.rect_three_internal (cycle (merged D)) (fun i => optionalEval (F:=F) (es i))
    (fun i => es i≠none) ?_ ?_ _ _ _ (K.old_column_at_new Q hQ hd 0)
      (K.old_column_at_new Q hQ hd 1) (K.rect_sum_zero Q hQ)
  · intro i hi
    simp [optionalEval,not_not.mp hi]
  · intro c hc
    exact hEval c (fun i hi => hc i (fun hn => hn hi))

theorem native_two_internal_transition
    (hbad : ∀ x y,sameLabelOff D x y →
      sameLabelOff D' (K.key (.inr x)) (K.key (.inr y)))
    (hClean : ∀ z∈CleanTrace D,K.old.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (hNonempty : ∀ g,∃ x,K.ok g x)
    (e : Option E) (c : C) (new : F') (hn : K.key (.inl 2)=.inr new)
    (label : C → C') (hc : (D'.foot new).2=label c)
    (hfoot : ∀ (l : F),∃ j : F',K.key (.inr (.inr l))=.inr j ∧ (D'.foot j).2=label (D.foot l).2)
    (hEval : ∀ i : E,e=some i →
      ∃ z∈cycle (merged D) ⊓ zeroLabel D c,z (.inl i)=1)
    (hFamily₂ : cycle (merged D) ⊓ LinearMap.ker (optionalEval (F:=F) e) ≤ differenceSpan K.ok 2)
    (hFamily₁ : cycle (merged D) ⊓ zeroLabel D c ≤ differenceSpan K.ok 1)
    (hFamily₀ : cycle (merged D) ⊓ zeroLabel D c ≤ differenceSpan K.ok 0) :
    C3Gram D' = C3Target D' := by
  apply K.native_tripod_transition hbad hClean hOld hNonempty _ _ _ hFamily₂ hFamily₁ hFamily₀
  intro Q hQ hd
  let p := (rect (K.readMat Q)).1
  apply TripodRank.rect_two_internal (cycle (merged D)) (cycle (merged D) ⊓ zeroLabel D c)
    (optionalEval (F:=F) e) inf_le_left p _ _
      (K.old_column_at_new Q hQ hd 0)
      ⟨K.old_column_at_new Q hQ hd 2,K.foot_row_zero_old_label Q hQ 2 new hn label c hc hfoot⟩
      (K.rect_sum_zero Q hQ)
  by_cases he : optionalEval (F:=F) e p=0
  · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans he.symm⟩
  cases h : e with
  | none => exact (he (by simp [h,optionalEval])).elim
  | some i =>
    obtain ⟨z,hz,hz'⟩ := hEval i h
    have hp : p (.inl i) ≠ 0 := by simpa [h,optionalEval] using he
    exact ⟨z,hz,hz'.trans (f2_ne_zero_is_one _ hp).symm⟩

theorem native_one_internal_transition
    (hbad : ∀ x y,sameLabelOff D x y →
      sameLabelOff D' (K.key (.inr x)) (K.key (.inr y)))
    (hClean : ∀ z∈CleanTrace D,K.old.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (hNonempty : ∀ g,∃ x,K.ok g x)
    (c d : C) (f g : F') (hf : K.key (.inl 1)=.inr f) (hg : K.key (.inl 2)=.inr g)
    (label : C → C') (hc : (D'.foot f).2=label c) (hd : (D'.foot g).2=label d)
    (hfoot : ∀ (l : F),∃ j : F',K.key (.inr (.inr l))=.inr j ∧ (D'.foot j).2=label (D.foot l).2)
    (hFamily₂ : cycle (merged D) ⊓ zeroLabel D c ≤ differenceSpan K.ok 2)
    (hFamily₁ : cycle (merged D) ⊓ zeroLabel D d ≤ differenceSpan K.ok 1) :
    C3Gram D' = C3Target D' := by
  apply K.native_tripod_transition hbad hClean hOld hNonempty _ _ ⊥ hFamily₂ hFamily₁ bot_le
  intro Q hQ hd'
  exact TripodRank.rect_one_internal (cycle (merged D) ⊓ zeroLabel D c) (cycle (merged D) ⊓ zeroLabel D d)
    _ _ _
      ⟨K.old_column_at_new Q hQ hd' 1,K.foot_row_zero_old_label Q hQ 1 f hf label c hc hfoot⟩
      ⟨K.old_column_at_new Q hQ hd' 2,K.foot_row_zero_old_label Q hQ 2 g hg label d hd hfoot⟩
      (K.rect_sum_zero Q hQ)

end TripodView
end
end Kuratowski.LabelContraction

#print axioms Kuratowski.LabelContraction.TripodView.new_square_zero
#print axioms Kuratowski.LabelContraction.TripodView.old_column_at_new
#print axioms Kuratowski.LabelContraction.TripodView.native_tripod_transition
#print axioms Kuratowski.LabelContraction.TripodView.native_three_internal_transition
#print axioms Kuratowski.LabelContraction.TripodView.native_two_internal_transition
#print axioms Kuratowski.LabelContraction.TripodView.native_one_internal_transition

