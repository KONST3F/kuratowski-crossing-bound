import Kuratowski.QuadraticTrace

namespace Kuratowski.TripodRank
open scoped Classical
noncomputable section
universe u v
open BinaryCycles
variable {V : Type v} [AddCommGroup V] [Module F₂ V]

def fixedFiberDelta (T : Set V) : Submodule F₂ V :=
  Submodule.span F₂ {x | ∃ u v, u∈T ∧ v∈T ∧ x=u-v}

def fiberGauge (read : V →ₗ[F₂] F₂) (base : V) : V →ₗ[F₂] V where
  toFun x := x - read x • base
  map_add' x y := by simp [add_smul,add_sub_add_comm]
  map_smul' c x := by simp [smul_sub,smul_smul]

/-- Difference span of a genuine affine fiber equals the zero-coordinate
slice of its linear span. This is a linear equation, not a rank assertion. -/
theorem affine_fiber_differences (T : Set V) (read : V →ₗ[F₂] F₂)
    (base : V) (hb : base∈T) (h : ∀ x∈T,read x=1) :
    fixedFiberDelta T = Submodule.span F₂ T ⊓ LinearMap.ker read := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,hy,rfl⟩
    refine ⟨(Submodule.span F₂ T).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy),?_⟩
    change read (x-y)=0
    rw [map_sub,h x hx,h y hy,sub_self]
  · intro x hx
    have hg : fiberGauge read base x=x := by
      change x-read x • base=x
      rw [show read x=0 from hx.2,zero_smul,sub_zero]
    have hm : (Submodule.span F₂ T).map (fiberGauge read base) ≤ fixedFiberDelta T := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      change y-read y • base ∈ fixedFiberDelta T
      rw [h y hy,one_smul]
      exact Submodule.subset_span ⟨y,base,hy,hb,rfl⟩
    exact hm ⟨x,hx.1,hg⟩

private theorem eq_of_sum_three_zero (p q r : V) (h : p+q+r=0) : p+q=r := by
  calc
    p+q = p+q+0 := by rw [add_zero]
    _ = p+q+(r+r) := by rw [add_self_char_two]
    _ = r := by rw [← add_assoc,h,zero_add]

/-- Three internal tripod ends. A missing triangle edge is modeled by its zero
functional, so simultaneous evaluations need only be supplied on actual edges. -/
theorem rect_three_internal (Z : Submodule F₂ V) (ev : Fin 3 → V →ₗ[F₂] F₂)
    (active : Fin 3 → Prop) (hzero : ∀ k, ¬ active k → ev k=0)
    (heval : ∀ c : Fin 3 → F₂,(∀ k,¬active k → c k=0) →
      ∃ x∈Z,∀ k,ev k x=c k)
    (p q r : V) (hp : p∈Z) (hq : q∈Z) (h : p+q+r=0) :
    (p,q,r) ∈ LinearMap.range (mixing (Z ⊓ LinearMap.ker (ev 2))
      (Z ⊓ LinearMap.ker (ev 1)) (Z ⊓ LinearMap.ker (ev 0))) := by
  let c : Fin 3 → F₂ := fun k => if k=0 then ev 0 q else if k=1 then ev 1 p else 0
  have hc : ∀ k, ¬active k → c k=0 := by
    intro k hk
    by_cases h₀ : k=0
    · subst k
      simp [c,hzero _ hk]
    · by_cases h₁ : k=1
      · subst k
        simp [c,hzero _ hk]
      · simp [c,h₀,h₁]
  obtain ⟨t,ht,hte⟩ := heval c hc
  have h0 : ev 0 t=ev 0 q := by simpa [c] using hte 0
  have h1 : ev 1 t=ev 1 p := by simpa [c] using hte 1
  have h2 : ev 2 t=0 := by simpa [c] using hte 2
  have hs : p+q=r := eq_of_sum_three_zero p q r h
  refine ⟨(⟨t,ht,h2⟩,⟨t+p,Z.add_mem ht hp,?_⟩,⟨t+q,Z.add_mem ht hq,?_⟩),?_⟩
  · change ev 1 (t+p)=0
    rw [map_add,h1,add_self_char_two]
  · change ev 0 (t+q)=0
    rw [map_add,h0,add_self_char_two]
  · change (t+(t+p),t+(t+q),(t+p)+(t+q))=(p,q,r)
    apply Prod.ext
    · rw [← add_assoc,add_self_char_two,zero_add]
    · apply Prod.ext
      · change t+(t+q)=q
        rw [← add_assoc,add_self_char_two,zero_add]
      · rw [show (t+p)+(t+q)=(t+t)+(p+q) by ac_rfl,add_self_char_two,zero_add,hs]

/-- Two internal ends and a terminal at new leg 2. Only the optional internal
old edge needs one available evaluation inside the old zero-label subspace. -/
theorem rect_two_internal (Z B : Submodule F₂ V) (ev : V →ₗ[F₂] F₂)
    (hB : B≤Z) (p q r : V) (hp : p∈Z) (hr : r∈B) (h : p+q+r=0)
    (heval : ∃ t∈B,ev t=ev p) :
    (p,q,r) ∈ LinearMap.range (mixing (Z ⊓ LinearMap.ker ev) B B) := by
  obtain ⟨t,ht,hte⟩ := heval
  have he : p+q=r := eq_of_sum_three_zero p q r h
  refine ⟨(⟨p+t,Z.add_mem hp (hB ht),?_⟩,⟨t,ht⟩,⟨r+t,B.add_mem hr ht⟩),?_⟩
  · change ev (p+t)=0
    rw [map_add,hte,add_self_char_two]
  · change ((p+t)+t,(p+t)+(r+t),t+(r+t))=(p,q,r)
    apply Prod.ext
    · rw [add_assoc,add_self_char_two,add_zero]
    · apply Prod.ext
      · rw [show (p+t)+(r+t)=(p+r)+(t+t) by ac_rfl,add_self_char_two,add_zero,←he,
          ← add_assoc,add_self_char_two,zero_add]
      · rw [show t+(r+t)=r+(t+t) by ac_rfl,add_self_char_two,add_zero]

/-- One internal and two terminal ends. The terminal-terminal pair has a unique
path, hence zero old-part difference. The two remaining rows specify the solution. -/
theorem rect_one_internal (B C : Submodule F₂ V)
    (p q r : V) (hq : q∈B) (hr : r∈C) (h : p+q+r=0) :
    (p,q,r) ∈ LinearMap.range (mixing B C (⊥ : Submodule F₂ V)) := by
  have he := eq_of_sum_three_zero p q r h
  refine ⟨(⟨q,hq⟩,⟨r,hr⟩,0),?_⟩
  change (q+r,q+0,r+0)=(p,q,r)
  rw [add_zero,add_zero,←he,show q+(p+q)=p+(q+q) by ac_rfl,add_self_char_two,add_zero]

end
end Kuratowski.TripodRank

namespace Kuratowski.TripodRank.Gram
open scoped Classical
noncomputable section
open BinaryCycles
universe v
variable {I : Type v}
abbrev RectVec (I : Type v) := (I → F₂) × (I → F₂) × (I → F₂)

theorem rectangle_of_mixer (ok : Fin 3 → (I → F₂) → Prop)
    (M : Submodule F₂ (Mat F₂ I))
    (hrow : ∀ g x,ok g x → rank1 (pattern g) x∈M)
    (A B C : Submodule F₂ (I → F₂))
    (ha : A ≤ differenceSpan ok 2) (hb : B ≤ differenceSpan ok 1) (hc : C ≤ differenceSpan ok 0) :
    LinearMap.range (mixing A B C) ≤ (M ⊓ LinearMap.ker diagonal).map rect := by
  apply mixing_range_le_of_pair_maps
  · intro a ha'
    have h := differenceSpan_rect ok M hrow 2 ⟨a,ha ha',rfl⟩
    have he : pairMap (pattern (2 : Fin 3)) a = (a,a,0) := by
      change ((if (0:Fin 3)=2 then (0:F₂) else 1) • a,
        (if (1:Fin 3)=2 then (0:F₂) else 1) • a,
        (if (2:Fin 3)=2 then (0:F₂) else 1) • a) = _
      simp [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]
    exact he ▸ h
  · intro b hb'
    have h := differenceSpan_rect ok M hrow 1 ⟨b,hb hb',rfl⟩
    have he : pairMap (pattern (1 : Fin 3)) b = (b,0,b) := by
      change ((if (0:Fin 3)=1 then (0:F₂) else 1) • b,
        (if (1:Fin 3)=1 then (0:F₂) else 1) • b,
        (if (2:Fin 3)=1 then (0:F₂) else 1) • b) = _
      simp [show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide]
    exact he ▸ h
  · intro c hc'
    have h := differenceSpan_rect ok M hrow 0 ⟨c,hc hc',rfl⟩
    have he : pairMap (pattern (0 : Fin 3)) c = (0,c,c) := by
      change ((if (0:Fin 3)=0 then (0:F₂) else 1) • c,
        (if (1:Fin 3)=0 then (0:F₂) else 1) • c,
        (if (2:Fin 3)=0 then (0:F₂) else 1) • c) = _
      simp [show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide]
    exact he ▸ h

theorem tripod_exact_transition (ok : Fin 3 → (I → F₂) → Prop)
    (M T : Submodule F₂ (Mat F₂ I))
    (hrow : ∀ g x,ok g x → rank1 (pattern g) x∈M)
    (hnonempty : ∀ g,∃ x,ok g x)
    (A B C : Submodule F₂ (I → F₂))
    (ha : A ≤ differenceSpan ok 2) (hb : B ≤ differenceSpan ok 1) (hc : C ≤ differenceSpan ok 0)
    (hMT : M≤T)
    (hzero : (T ⊓ LinearMap.ker diagonal) ⊓ LinearMap.ker rect ≤ M)
    (hT : ∀ x∈T ⊓ LinearMap.ker diagonal, rect x∈LinearMap.range (mixing A B C)) :
    M=T := by
  apply exact_of_two_projections M T rect diagonal hMT hzero
  · rintro _ ⟨x,hx,rfl⟩
    exact rectangle_of_mixer ok M hrow A B C ha hb hc (hT x hx)
  · have hh : (⊤ : Submodule F₂ (Fin 3 → F₂)) ≤ M.map diagonal := by
      rw [← (Pi.basisFun F₂ (Fin 3)).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨x,hx⟩ := hnonempty i
      exact ⟨rank1 (pattern i) x,hrow _ _ hx,by simpa [Pi.basisFun_apply] using diag_pattern i x⟩
    exact le_trans le_top hh

end
end Kuratowski.TripodRank.Gram

#print axioms Kuratowski.TripodRank.affine_fiber_differences
#print axioms Kuratowski.TripodRank.rect_three_internal
#print axioms Kuratowski.TripodRank.rect_two_internal
#print axioms Kuratowski.TripodRank.rect_one_internal
#print axioms Kuratowski.TripodRank.Gram.tripod_exact_transition

