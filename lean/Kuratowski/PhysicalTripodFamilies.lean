import Kuratowski.PhysicalTripodPairs

namespace Kuratowski.LabelContraction.PhysicalTripod
open scoped Classical
noncomputable section
open BinaryCycles TripodRank.Gram
universe u v e w u' v' e' w' e₀ w₀
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable {K : TripodView D D'}
variable [Fintype (FullEdge (C:=C) (E:=E) (F:=F))]
variable (P : PhysicalTripod K)


omit [Fintype (FullEdge (C:=C) (E:=E) (F:=F))] in
private theorem full_inner_joins {e : E} {u v : U} (h : D.inside.Joins e u v) :
    (full D).Joins (.inl e) (.inl u) (.inl v) := by
  rcases h with h|h
  · exact Or.inl (congrArg (Prod.map Sum.inl Sum.inl) h)
  · exact Or.inr (congrArg (Prod.map Sum.inl Sum.inl) h)

variable [Fintype U] [Fintype C] [Fintype E] [Fintype F]

set_option maxHeartbeats 500000 in
/-- An actual internal pair chooses its old edge if present, or a fresh virtual
chord if absent, and gives precisely the required old-cycle kernel inclusion. -/
theorem internal_pair_family (i j g : Fin 3)
    (hi : i≠g) (hj : j≠g) (hij : i≠j)
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (u v : U) (hau : P.ends i=.inl u) (hbv : P.ends j=.inl v) :
    ∃ k : Option E, (∀ e,k=some e → D.inside.Joins e u v) ∧ (∃ x,K.ok g x) ∧
      cycle (merged D) ⊓ LinearMap.ker (TripodView.optionalEval (F:=F) k) ≤ differenceSpan K.ok g := by
  have huv : u≠v := fun h => hij (P.ends.injective
    (hau.trans ((congrArg Sum.inl h).trans hbv.symm)))
  have hn : contract (P.ends i)≠contract (P.ends j) := by
    rw [hau,hbv]
    exact fun h => huv (Option.some.inj h)
  by_cases h : ∃ e : E, D.inside.Joins e u v
  · obtain ⟨e,he⟩ := h
    have hh : (full D).Joins (expandMerged (.inl e)) (P.ends i) (P.ends j) := by
      rw [hau,hbv]
      exact full_inner_joins he
    obtain ⟨PL,hs,hf⟩ := P.present_pair (.inl e) i j g hi hj hij hh hn
    obtain ⟨hne,hSpan⟩ := PL.present_internal_family e hG conn hC hu hs hf
    exact ⟨some e,fun f h => (Option.some.inj h) ▸ he,hne,hSpan⟩
  · let B := addInternal D u v
    have hh : (full B).Joins (expandMerged (.inl none)) (P.ends i) (P.ends j) := by
      rw [hau,hbv]
      exact Or.inl rfl
    obtain ⟨PL,hs⟩ := P.absent_pair B (.inl none) (internalChordLayout D u v) i j g hi hj hij hh hn
    obtain ⟨hne,hSpan⟩ := PL.absent_internal_family hG conn hC hu huv
      (fun e he => h ⟨e,he⟩) hs
    refine ⟨none,?_,hne,le_trans inf_le_left hSpan⟩
    intro e he
    cases he

set_option maxHeartbeats 500000 in
/-- An interior-label pair uses an actual old foot when present and a fresh
virtual foot otherwise. In either case all old feet of that label vanish in the
difference space supplied to C3. -/
theorem mixed_pair_family (i j g : Fin 3)
    (hi : i≠g) (hj : j≠g) (hij : i≠j)
    (hG : D.inside.Loopless) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hu : ∀ a b,a≠b → Nonempty (D.inside.Path a b))
    (u : U) (c : C) (hau : P.ends i=.inl u) (hbc : P.ends j=.inr c) :
    (∃ x,K.ok g x) ∧ cycle (merged D) ⊓ TripodView.zeroLabel D c ≤ differenceSpan K.ok g := by
  obtain ⟨b,hb⟩ := some_surviving_label (U:=U) hC {(.inr c : U ⊕ C)} (by simp)
  have hbc' : b≠c := by simpa using hb
  have hn : contract (P.ends i)≠contract (P.ends j) := by rw [hau,hbc]; simp [contract]
  by_cases h : ∃ e : F, D.foot e=(u,c)
  · obtain ⟨e,he⟩ := h
    have hh : (full D).Joins (expandMerged (.inr e)) (P.ends i) (P.ends j) := by
      rw [hau,hbc]
      exact Or.inl (congrArg (Prod.map Sum.inl Sum.inr) he)
    obtain ⟨PL,hs,hf⟩ := P.present_pair (.inr e) i j g hi hj hij hh hn
    have hCe : (D.foot e).2=c := congrArg Prod.snd he
    have hFam := PL.present_foot_family e hG conn b (hCe.symm ▸ hbc') hu hs hf
    rwa [hCe] at hFam
  · let B := addFoot D u c
    have hh : (full B).Joins (expandMerged (.inr none)) (P.ends i) (P.ends j) := by
      rw [hau,hbc]
      exact Or.inl rfl
    obtain ⟨PL,hs⟩ := P.absent_pair B (.inr none) (footChordLayout D u c) i j g hi hj hij hh hn
    exact PL.absent_foot_family hG conn b hbc' hu hs

end
end Kuratowski.LabelContraction.PhysicalTripod

#print axioms Kuratowski.LabelContraction.PhysicalTripod.internal_pair_family
#print axioms Kuratowski.LabelContraction.PhysicalTripod.mixed_pair_family

