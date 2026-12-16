import Kuratowski.C3SeedBase
import Mathlib.Tactic.FinCases

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
open BinaryCycles
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] [DecidableEq U] [IsEmpty E] [Fintype F]
variable (D : Frame U C E F) (feet : Fin 3 ≃ F) (center : U)
variable (atCenter : ∀ i,(D.foot (feet i)).1=center)
variable (sep : Function.Injective (fun i => (D.foot (feet i)).2))

def keyThree : C3Seed.Foot ≃ (E ⊕ F) :=
  Equiv.sumCongr (Equiv.equivOfIsEmpty Empty E) feet

def threeLabel : Fin 3 ↪ C :=
  ⟨fun i => (D.foot (feet i)).2,sep⟩

private abbrev N (i : Fin 3) : C := (D.foot (feet i)).2

def threeRank (i : Fin 3) : U ⊕ C → ℕ
  | .inl _ => 1
  | .inr c => if c=N D feet i then 0 else 2

def twoFeetRamp {i j : Fin 3} (hne : i≠j) :
    Graph.Ramp (full D) (threeRank D feet i) (.inr (N D feet i)) (.inr (N D feet j)) := by
  let e : FullEdge (C:=C) (E:=E) (F:=F) := .inr (.inl (feet i))
  let f : FullEdge (C:=C) (E:=E) (F:=F) := .inr (.inl (feet j))
  have he : (full D).Joins e (.inr (N D feet i)) (.inl center) := by
    exact Or.inr (Prod.ext (congrArg Sum.inl (atCenter i)) rfl)
  have hf : (full D).Joins f (.inl center) (.inr (N D feet j)) := by
    exact Or.inl (Prod.ext (congrArg Sum.inl (atCenter j)) rfl)
  refine .cons e he (by simp [threeRank]) (.cons f hf ?_ (.nil _))
  have hh : N D feet j≠N D feet i := fun h => hne (sep h.symm)
  simp [threeRank,hh]

def twoFeetPath {i j : Fin 3} (hne : i≠j) :
    (full D).Path (.inr (N D feet i)) (.inr (N D feet j)) :=
  (twoFeetRamp D feet center atCenter sep hne).toPath (fun h => hne (sep (Sum.inr.inj h)))

omit [DecidableEq U] [Fintype F] in
include center atCenter sep in
theorem twoFeet_clean {i j : Fin 3} (hne : i≠j) :
    (fun e => C3Seed.pairVec i j ((keyThree (E:=E) feet).symm e))∈CleanTrace D := by
  let P := twoFeetPath D feet center atCenter sep hne
  let s : Finset (E ⊕ F) := {Sum.inr (feet i),Sum.inr (feet j)}
  have hs : P.edges=s.map (expandMerged (C:=C)) := by
    change (twoFeetPath D feet center atCenter sep hne).edges=s.map _
    rw [twoFeetPath,Graph.Ramp.path_edges,Finset.map_insert,Finset.map_singleton]
    simp only [twoFeetRamp,Graph.Ramp.support,Graph.Ramp.edgesList,List.toFinset_cons,List.toFinset_nil]
    rfl
  refine ⟨N D feet i,N D feet j,P,s,?_,hs,?_⟩
  · intro x hx
    obtain ⟨k,hk₀,hk₁,hv⟩ := hx
    have hk : k.val=1 := by
      have hh := k.isLt
      have h₀ : k.val≠0 := fun h => hk₀ (Fin.ext h)
      have h₁ : k.val≠2 := fun h => hk₁ (Fin.ext h)
      change k.val<3 at hh
      omega
    have he : k=(1 : Fin 3) := Fin.ext hk
    subst k
    exact ⟨center,hv.symm⟩
  · funext e
    rcases e with e|f
    · exact isEmptyElim e
    · simp [C3Seed.pairVec,keyThree,s,indicator,Equiv.symm_apply_eq]

def threeMatrixLift : C3Seed.Mat →ₗ[F₂] GramMat (E ⊕ F) where
  toFun M i j := M ((keyThree (E:=E) feet).symm i) ((keyThree (E:=E) feet).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] in
include feet center atCenter sep in
theorem three_native_gram [Fintype (E ⊕ F)] :
    C3Gram D = C3Target D := by
  apply le_antisymm (gram_subset_target D)
  intro M hm
  let K := keyThree (E:=E) feet
  let T : C3Seed.Mat := fun i j => M (K i) (K j)
  have hT : T∈C3Seed.seedMatrices (threeLabel D feet sep) := by
    constructor
    · intro i j
      exact hm.1 _ _
    · intro j
      rw [C3Seed.cycle_iff_even,C3Seed.sumFeet_apply]
      have h : boundary (merged D) (fun x => M x (K j))=0 := hm.2.1 _
      have hh := congrFun h none
      change (∑ e : E ⊕ F, (M e (K j)) • edgeDir (merged D) e) none=0 at hh
      rw [Finset.sum_apply] at hh
      rw [← Equiv.sum_comp K,Fintype.sum_sum_type,Fintype.sum_empty,zero_add] at hh
      change (∑ i : Fin 3,(M (.inr (feet i)) (K j) • edgeDir (merged D) (.inr (feet i))) none)=0 at hh
      have hb (f : F) : edgeDir (merged D) (.inr f) none=1 := by
        change (BinaryCycles.atom (some (D.foot f).1) + BinaryCycles.atom (none : Option U)) none=1
        simp [BinaryCycles.atom]
      simp only [Pi.smul_apply,smul_eq_mul,hb,mul_one] at hh
      exact hh
  have ht : T∈Submodule.span F₂ C3Seed.threeSquares := by
    rw [C3Seed.three_squares_span (threeLabel D feet sep)]
    exact hT
  have hm' : M = threeMatrixLift (E:=E) feet T := by
    funext a b
    change M a b = M (K (K.symm a)) (K (K.symm b))
    rw [K.apply_symm_apply,K.apply_symm_apply]
  rw [hm']
  have hmLift : (Submodule.span F₂ C3Seed.threeSquares).map (threeMatrixLift (E:=E) feet) ≤ C3Gram D := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨S,⟨i,j,hij,rfl⟩,rfl⟩
    exact Submodule.subset_span
      ⟨fun e => C3Seed.pairVec i j (K.symm e),twoFeet_clean D feet center atCenter sep hij,rfl⟩
  exact hmLift ⟨T,ht,rfl⟩

#print axioms three_native_gram
end
end Kuratowski.LabelContraction
