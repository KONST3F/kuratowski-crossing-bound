import Kuratowski.NativeTripodTransition

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
open BinaryCycles TripodRank TripodRank.Gram
universe u v e w u' v' e' w' u₀ v₀ e₀ w₀
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable {U₀ : Type u₀} {C₀ : Type v₀} {E₀ : Type e₀} {F₀ : Type w₀}
variable [LinearOrder C] [LinearOrder C'] [LinearOrder C₀]
variable {D : Frame U C E F} {D' : Frame U' C' E' F'}
variable (K : TripodView D D') (B : Frame U₀ C₀ E₀ F₀)
variable [finB : Fintype (E₀ ⊕ F₀)]

/-- A real subdivision implementing use of one chord as two particular tripod
spokes. The third spoke is not in this subgraph. -/
structure PairLift (f : E₀ ⊕ F₀) (g : Fin 3) where
  wire : Subdivision (merged B) (merged D')
  clean : ∀ z∈CleanTrace B,wire.copyEdges z∈CleanTrace D'
  mode_on : ∀ i,i≠g → K.key (.inl i)∈(wire.wire f).edges
  mode_off : K.key (.inl g)∉wire.edges

namespace PairLift
variable {K B} {f : E₀ ⊕ F₀} {g : Fin 3} (P : PairLift K B f g)

def oldProjection : ((E₀ ⊕ F₀) → F₂) →ₗ[F₂] ((E ⊕ F) → F₂) where
  toFun z e := P.wire.copyEdges z (K.key (.inr e))
  map_add' _ _ := by funext e; simp
  map_smul' _ _ := by funext e; simp

omit [LinearOrder C] in
theorem produces_mode (z : (E₀ ⊕ F₀) → F₂) (hz : z∈CleanTrace B) (hf : z f=1) :
    K.ok g (P.oldProjection z) := by
  refine ⟨P.wire.copyEdges z,P.clean z hz,?_ ,fun _ => rfl⟩
  intro i
  by_cases h : i=g
  · subst i
    rw [P.wire.copyEdges_outside _ P.mode_off]
    simp [pattern]
  · rw [P.wire.copyEdges_at _ (P.mode_on i h),hf]
    simp [pattern,h]

omit [LinearOrder C] in
theorem projected_fold (T : Set ((E₀ ⊕ F₀) → F₂)) (base : (E₀ ⊕ F₀) → F₂)
    (hb : base∈T) (hClean : T⊆CleanTrace B) (hf : ∀ z∈T,z f=1) :
    ((Submodule.span F₂ T) ⊓ LinearMap.ker (LinearMap.proj f)).map P.oldProjection ≤
      differenceSpan K.ok g := by
  have hh (z : (E₀ ⊕ F₀) → F₂) (hz : z∈T) : K.ok g (P.oldProjection z) :=
    P.produces_mode z (hClean hz) (hf z hz)
  rw [← affine_fiber_differences T (LinearMap.proj f) base hb hf]
  unfold fixedFiberDelta differenceSpan
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
  rw [map_sub]
  exact Submodule.subset_span ⟨_,_,hh x hx,hh y hy,rfl⟩

private theorem affine_nonempty {I : Type*} (T : Set (I → F₂)) (f : I)
    (z : I → F₂) (hz : z∈Submodule.span F₂ T) (hf : z f=1) : ∃ t,t∈T := by
  by_contra hn
  have h : Submodule.span F₂ T ≤ LinearMap.ker (LinearMap.proj f : (I → F₂) →ₗ[F₂] F₂) :=
    Submodule.span_le.mpr (fun x hx => (hn ⟨x,hx⟩).elim)
  exact one_ne_zero (hf.symm.trans (h hz))

omit [LinearOrder C] in
theorem lifted_internal_pair {i : E₀} (P : PairLift K B (.inl i) g)
    [Fintype U₀] [Fintype C₀] [Fintype E₀] [Fintype F₀]
    (hG : B.inside.IsSimple) (conn : FullConnection B) (hC : 3 ≤ Fintype.card C₀)
    (hu : ∀ x y,x≠y → Nonempty (B.inside.Path x y))
    (zWitness : (E₀ ⊕ F₀) → F₂) (hW : zWitness∈cycle (merged B)) (hWf : zWitness (.inl i)=1) :
    (∃ x,K.ok g x) ∧
      (cycle (merged B) ⊓ LinearMap.ker (LinearMap.proj (.inl i))).map P.oldProjection ≤
        differenceSpan K.ok g := by
  have hF : finB=instFintypeSum E₀ F₀ := Subsingleton.elim _ _
  subst finB
  have hEq := c3_1_general B hG conn hC hu i
  have hz : zWitness∈Submodule.span F₂ (InternalTrace B i) := hEq.symm ▸ hW
  obtain ⟨base,hbase⟩ := affine_nonempty (InternalTrace B i) (.inl i) zWitness hz hWf
  have hc : InternalTrace B i ⊆ CleanTrace B := fun _ h => (internal_trace_clean B i h).1
  have hf (z : (E₀ ⊕ F₀) → F₂) (h : z∈InternalTrace B i) : z (.inl i)=1 :=
    (internal_trace_clean B i h).2
  refine ⟨⟨_,P.produces_mode base (hc hbase) (hf _ hbase)⟩,?_⟩
  rw [← hEq]
  exact P.projected_fold (InternalTrace B i) base hbase hc hf

omit [LinearOrder C] in
theorem lifted_foot_pair {i : F₀} (P : PairLift K B (.inr i) g)
    [DecidableEq U₀] [DecidableEq C₀] [Fintype U₀] [Fintype C₀]
    [DecidableEq (E₀ ⊕ F₀)] [DecidableEq (Kept B i)] [Fintype (Kept B i)]
    (hG : B.inside.Loopless) (conn : FullConnection B)
    (b : C₀) (hb : b≠(B.foot i).2)
    (hu : ∀ x y,x≠y → Nonempty (B.inside.Path x y))
    (zWitness : (E₀ ⊕ F₀) → F₂) (hW : zWitness∈cycle (merged B) ⊓ zeroDeleted B i)
    (hWf : zWitness (.inr i)=1) :
    (∃ x,K.ok g x) ∧
      ((cycle (merged B) ⊓ zeroDeleted B i) ⊓ LinearMap.ker (LinearMap.proj (.inr i))).map
        P.oldProjection ≤ differenceSpan K.ok g := by
  have hEq := c3_2_external_span_eq B i hG conn b hb hu
  have hz : zWitness∈Submodule.span F₂ (LabelTrace B i) := hEq.symm ▸ hW
  obtain ⟨base,hbase⟩ := affine_nonempty (LabelTrace B i) (.inr i) zWitness hz hWf
  have hc : LabelTrace B i ⊆ CleanTrace B := fun _ h => (label_trace_clean B i h).1
  have hf (z : (E₀ ⊕ F₀) → F₂) (h : z∈LabelTrace B i) : z (.inr i)=1 :=
    (label_trace_clean B i h).2
  refine ⟨⟨_,P.produces_mode base (hc hbase) (hf _ hbase)⟩,?_⟩
  rw [← hEq]
  exact P.projected_fold (LabelTrace B i) base hbase hc hf

omit [LinearOrder C] in
/-- Extending an old cycle by a zero chord lifts the full required difference
space; this helper does not identify any artificially supplied path. -/
theorem pullback_difference
    (Z : Submodule F₂ ((E ⊕ F) → F₂))
    (W : Submodule F₂ ((E₀ ⊕ F₀) → F₂))
    (hpair : (W ⊓ LinearMap.ker (LinearMap.proj f)).map P.oldProjection ≤ differenceSpan K.ok g)
    (lift : ((E ⊕ F) → F₂) →ₗ[F₂] ((E₀ ⊕ F₀) → F₂))
    (hW : ∀ z∈Z,lift z∈W)
    (hzero : ∀ z∈Z,lift z f=0)
    (hrestore : ∀ z∈Z,P.oldProjection (lift z)=z) : Z ≤ differenceSpan K.ok g := by
  intro z hz
  exact hpair ⟨lift z,⟨hW z hz,hzero z hz⟩,hrestore z hz⟩

omit [LinearOrder C] in
/-- In a virtual implementation the unmodified old wires copy identically. The
one replaced old edge, when present, stays outside this physical subgraph. -/
theorem project_matching_coordinates
    (inc : E ⊕ F → E₀ ⊕ F₀)
    (hon : ∀ e,inc e≠f → K.key (.inr e)∈(P.wire.wire (inc e)).edges)
    (hoff : ∀ e,inc e=f → K.key (.inr e)∉P.wire.edges)
    (z : (E₀ ⊕ F₀) → F₂) (hz : z f=0) :
    P.oldProjection z = z ∘ inc := by
  funext e
  change P.wire.copyEdges z (K.key (.inr e)) = z (inc e)
  by_cases he : inc e=f
  · rw [P.wire.copyEdges_outside _ (hoff e he),he,hz]
  · exact P.wire.copyEdges_at z (hon e he)

end PairLift
end
end Kuratowski.LabelContraction

#print axioms Kuratowski.LabelContraction.PairLift.lifted_internal_pair
#print axioms Kuratowski.LabelContraction.PairLift.lifted_foot_pair
#print axioms Kuratowski.LabelContraction.PairLift.project_matching_coordinates

