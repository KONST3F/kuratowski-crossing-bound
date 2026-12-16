import Kuratowski.PhysicalTripodFamilies
import Kuratowski.SmallCutEvaluations
import Kuratowski.TripodMarks

namespace Kuratowski.LabelContraction.PhysicalTripod
open scoped Classical
noncomputable section
open BinaryCycles TripodRank.Gram
open UnitRouting.Stage
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable {K : TripodView D D'}
variable [Fintype U] [Fintype C] [Fintype E] [Fintype F]
variable [Fintype (E' ⊕ F')]
variable (P : PhysicalTripod K)

def pairLeft (g : Fin 3) : Fin 3 := triLeft g.rev
def pairRight (g : Fin 3) : Fin 3 := triRight g.rev

private theorem pair_inj_left (g : Fin 3) : pairLeft g≠g := by fin_cases g <;> decide
private theorem pair_inj_right (g : Fin 3) : pairRight g≠g := by fin_cases g <;> decide
private theorem pair_neq (g : Fin 3) : pairLeft g≠pairRight g := by fin_cases g <;> decide

omit [LinearOrder C] [Fintype U] [Fintype C] [Fintype E] [Fintype F] in
private theorem triangle_side_single (x : Fin 3 → U) (hx : Function.Injective x) (e : E)
    (i j : Fin 3)
    (hi : D.inside.Joins e (x (triLeft i)) (x (triRight i)))
    (hj : D.inside.Joins e (x (triLeft j)) (x (triRight j))) : i=j := by
  have hFin : ∀ i j : Fin 3,
      (triLeft i=triLeft j ∧ triRight i=triRight j) ∨
      (triLeft i=triRight j ∧ triRight i=triLeft j) → i=j := by decide
  apply hFin
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · have hh := hi.symm.trans hj
    exact Or.inl ⟨hx (congrArg Prod.fst hh),hx (congrArg Prod.snd hh)⟩
  · have hh := hi.symm.trans hj
    exact Or.inr ⟨hx (congrArg Prod.fst hh),hx (congrArg Prod.snd hh)⟩
  · have hh := hi.symm.trans hj
    exact Or.inr ⟨hx (congrArg Prod.snd hh),hx (congrArg Prod.fst hh)⟩
  · have hh := hi.symm.trans hj
    exact Or.inl ⟨hx (congrArg Prod.snd hh),hx (congrArg Prod.fst hh)⟩

/-- All three actual tripod attachments are internal. No projected family or cut
surjectivity is assumed. The only possible deleted coordinates are the actual
old edges of the indicated triangle. -/
theorem transition_three_internal
    (hG : (full D).IsSimple) (hiG : D.inside.IsSimple)
    (hsize : 4 ≤ Fintype.card (U ⊕ C)) (hC : 3 ≤ Fintype.card C)
    (conn : FullConnection D) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOld : C3Gram D = C3Target D)
    (x : Fin 3 → U) (hx : ∀ i,P.ends i=.inl (x i)) :
    C3Gram D' = C3Target D' := by
  have hx' : Function.Injective x := fun i j h =>
    P.ends.injective ((hx i).trans ((congrArg Sum.inl h).trans (hx j).symm))
  let fam (g : Fin 3) := P.internal_pair_family (pairLeft g) (pairRight g) g
    (pair_inj_left g) (pair_inj_right g) (pair_neq g) hiG conn hC hu _
    _ (hx _) (hx _)
  let es (g : Fin 3) : Option E := Classical.choose (fam g)
  have he (g : Fin 3) := Classical.choose_spec (fam g)
  apply K.native_three_internal_transition P.old_bad_preserved P.old_clean_transport hOld
    (fun g => (he g).2.1) es ?_ (fun g => (he g).2.2)
  intro c hc
  let keys (i : Fin 3) : Option E := es i.rev
  have hEnds (k : Fin 3) (e : E) (hk : keys k=some e) :
      D.inside.Joins e (x (triLeft k)) (x (triRight k)) := by
    have hh := (he k.rev).1 e hk
    simpa [pairLeft,pairRight] using hh
  have hOnce (i j : Fin 3) (e : E) (hi : keys i=some e) (hj : keys j=some e) : i=j :=
    triangle_side_single x hx' e i j (hEnds i e hi) (hEnds j e hj)
  obtain ⟨z,hz,hEval⟩ := triangle_eval_option_keys D hG hsize conn keys x hEnds hOnce (fun k => c k.rev)
  refine ⟨z,hz,?_⟩
  intro k
  cases h : es k with
  | none => exact (hc k h).symm
  | some e =>
    have hh : keys k.rev=some e := by simpa [keys] using h
    simpa [TripodView.optionalEval] using hEval k.rev e hh

/-- Attachments 0 and 1 are interior, 2 is a genuine terminal. -/
theorem transition_two_internal
    (hG : (full D).IsSimple) (hiG : D.inside.IsSimple)
    (hsize : 4 ≤ Fintype.card (U ⊕ C)) (hC : 3 ≤ Fintype.card C)
    (conn : FullConnection D) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOld : C3Gram D = C3Target D)
    (a b : U) (c : C)
    (ha : P.ends 0=.inl a) (hb : P.ends 1=.inl b) (hc : P.ends 2=.inr c) :
    C3Gram D' = C3Target D' := by
  obtain ⟨s,_,hn₂,h₂⟩ := P.internal_pair_family 0 1 2 (by decide) (by decide) (by decide) hiG conn hC hu a b ha hb
  obtain ⟨hn₁,h₁⟩ := P.mixed_pair_family 0 2 1 (by decide) (by decide) (by decide) hiG.1 conn hC hu a c ha hc
  obtain ⟨hn₀,h₀⟩ := P.mixed_pair_family 1 2 0 (by decide) (by decide) (by decide) hiG.1 conn hC hu b c hb hc
  obtain ⟨l,hl,hl'⟩ := P.new_foot_mark 2 c hc
  have hN (g : Fin 3) : ∃ x,K.ok g x := by fin_cases g <;> first | exact hn₀ | exact hn₁ | exact hn₂
  apply K.native_two_internal_transition P.old_bad_preserved P.old_clean_transport hOld hN s c l hl
    P.label hl' P.old_foot_mark _ h₂ h₁ h₀
  intro e _
  obtain ⟨z,hz,hzLabel,hze⟩ := internal_eval_without_label D hG.1 hsize conn c e
  exact ⟨z,⟨hz,hzLabel⟩,hze⟩

/-- The two terminal-terminal spokes themselves give the remaining family in the
one-interior case. -/
theorem transition_one_internal
    (hiG : D.inside.Loopless) (hC : 3 ≤ Fintype.card C)
    (conn : FullConnection D) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOld : C3Gram D = C3Target D)
    (a : U) (c d : C)
    (ha : P.ends 0=.inl a) (hc : P.ends 1=.inr c) (hd : P.ends 2=.inr d) :
    C3Gram D' = C3Target D' := by
  obtain ⟨hn₂,h₂⟩ := P.mixed_pair_family 0 1 2 (by decide) (by decide) (by decide) hiG conn hC hu a c ha hc
  obtain ⟨hn₁,h₁⟩ := P.mixed_pair_family 0 2 1 (by decide) (by decide) (by decide) hiG conn hC hu a d ha hd
  have hn₀ : ∃ x,K.ok 0 x := ⟨0,P.label_label_mode 1 2 0 (by decide) (by decide) (by decide) c d hc hd⟩
  obtain ⟨f,hf,hf'⟩ := P.new_foot_mark 1 c hc
  obtain ⟨g,hg,hg'⟩ := P.new_foot_mark 2 d hd
  have hN (g : Fin 3) : ∃ x,K.ok g x := by fin_cases g <;> first | exact hn₀ | exact hn₁ | exact hn₂
  exact K.native_one_internal_transition P.old_bad_preserved P.old_clean_transport hOld hN c d f g hf hg
    P.label hf' hg' P.old_foot_mark h₂ h₁

/-- Every legal native BG tripod has at least one interior attachment. Reorder
its actual spoke IDs only for the local calculation; the final span statement
remains in the original coordinates. -/
theorem transition_arbitrary_order
    (hG : (full D).IsSimple) (hiG : D.inside.IsSimple)
    (hsize : 4 ≤ Fintype.card (U ⊕ C)) (hC : 3 ≤ Fintype.card C)
    (conn : FullConnection D) (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (hOld : C3Gram D = C3Target D)
    (someInterior : ∃ (i : Fin 3) (a : U),P.ends i=.inl a) :
    C3Gram D' = C3Target D' := by
  obtain ⟨i,a,ha⟩ := someInterior
  let Q := P.reindex (Equiv.swap 0 i)
  have h0 : Q.ends 0=.inl a := by
    change P.ends (Equiv.swap 0 i 0)=.inl a
    rwa [Equiv.swap_apply_left]
  cases h1 : Q.ends 1 with
  | inl b =>
    cases h2 : Q.ends 2 with
    | inl c =>
      let x : Fin 3 → U := Fin.cases a (Fin.cases b (fun _ => c))
      have hx (i : Fin 3) : Q.ends i=.inl (x i) := by
        fin_cases i <;> first | exact h0 | exact h1 | exact h2
      exact Q.transition_three_internal hG hiG hsize hC conn hu hOld x hx
    | inr c =>
      exact Q.transition_two_internal hG hiG hsize hC conn hu hOld a b c h0 h1 h2
  | inr c =>
    cases h2 : Q.ends 2 with
    | inl b =>
      let R := Q.reindex (Equiv.swap 1 2)
      have hr0 : R.ends 0=.inl a := by
        change Q.ends (Equiv.swap 1 2 0)=.inl a
        rwa [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2)]
      have hr1 : R.ends 1=.inl b := by
        change Q.ends (Equiv.swap 1 2 1)=.inl b
        rwa [Equiv.swap_apply_left]
      have hr2 : R.ends 2=.inr c := by
        change Q.ends (Equiv.swap 1 2 2)=.inr c
        rwa [Equiv.swap_apply_right]
      exact R.transition_two_internal hG hiG hsize hC conn hu hOld a b c hr0 hr1 hr2
    | inr d =>
      exact Q.transition_one_internal hiG.1 hC conn hu hOld a c d h0 h1 h2

end
end Kuratowski.LabelContraction.PhysicalTripod

#print axioms Kuratowski.LabelContraction.PhysicalTripod.transition_three_internal
#print axioms Kuratowski.LabelContraction.PhysicalTripod.transition_two_internal
#print axioms Kuratowski.LabelContraction.PhysicalTripod.transition_one_internal
#print axioms Kuratowski.LabelContraction.PhysicalTripod.transition_arbitrary_order

