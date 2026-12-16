import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-! Additive rank calculation for the two projections in the C3 tripod step. -/
namespace Kuratowski.TripodRank
open Module
open scoped BigOperators
noncomputable section
universe u v z r d
variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Row vectors in the three new-by-old rows:
the (12), (13), (23) families contribute exactly to the two indicated rows. -/
def mixing (A B C : Submodule K V) : (A × B × C) →ₗ[K] (V × V × V) where
  toFun x := (x.1.val + x.2.1.val, x.1.val + x.2.2.val, x.2.1.val + x.2.2.val)
  map_add' x y := by
    apply Prod.ext
    · simp [add_left_comm,add_comm]
    · apply Prod.ext <;> simp [add_left_comm,add_comm]
  map_smul' c x := by
    apply Prod.ext
    · simp [smul_add]
    · apply Prod.ext <;> simp [smul_add]

/-- Over characteristic 2 the only relation between the three pair directions is the
common vector along all three pairs. This equivalence is the exact intersection term. -/
def mixingKernelEquiv (A B C : Submodule K V) (h₂ : ∀ x : V, x + x = 0) :
    (A ⊓ B ⊓ C : Submodule K V) ≃ₗ[K] LinearMap.ker (mixing A B C) := by
  let L : (A ⊓ B ⊓ C : Submodule K V) →ₗ[K] LinearMap.ker (mixing A B C) := {
    toFun x := ⟨(⟨x.val,x.property.1.1⟩,⟨x.val,x.property.1.2⟩,⟨x.val,x.property.2⟩),
      by change (x.val + x.val, x.val + x.val, x.val + x.val) = (0 : V × V × V); simp [h₂]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply LinearEquiv.ofBijective L
  constructor
  · intro x y he
    exact Subtype.ext (congrArg (fun z : LinearMap.ker (mixing A B C) => z.val.1.val) he)
  · intro x
    have hz : (x.val.1.val + x.val.2.1.val, x.val.1.val + x.val.2.2.val,
        x.val.2.1.val + x.val.2.2.val) = (0 : V × V × V) := x.property
    have hb : x.val.2.1.val = x.val.1.val :=
      add_left_cancel ((congrArg Prod.fst hz).trans (h₂ x.val.1.val).symm)
    have hc : x.val.2.2.val = x.val.1.val :=
      add_left_cancel ((congrArg (fun z : V × V × V => z.2.1) hz).trans (h₂ x.val.1.val).symm)
    have hmem : x.val.1.val ∈ (A ⊓ B ⊓ C : Submodule K V) :=
      ⟨⟨x.val.1.property,hb ▸ x.val.2.1.property⟩,hc ▸ x.val.2.2.property⟩
    refine ⟨⟨x.val.1.val,hmem⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Prod.ext
      · exact Subtype.ext hb.symm
      · exact Subtype.ext hc.symm

theorem mixing_rank [Module.Finite K V] (A B C : Submodule K V)
    (h₂ : ∀ x : V, x + x = 0) :
    finrank K (LinearMap.range (mixing A B C)) + finrank K (A ⊓ B ⊓ C : Submodule K V) =
      finrank K A + finrank K B + finrank K C := by
  rw [(mixingKernelEquiv A B C h₂).finrank_eq, LinearMap.finrank_range_add_finrank_ker]
  simp [Module.finrank_prod, add_assoc]

theorem add_self_char_two {V : Type v} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h,zero_smul]

variable {U : Type z} [AddCommGroup U] [Module K U]

/-- Rank-nullity after restricting the domain to an arbitrary subspace. -/
theorem rank_within [Module.Finite K V] (W : Submodule K V) (L : V →ₗ[K] U) :
    finrank K (W.map L) + finrank K (W ⊓ LinearMap.ker L : Submodule K V) = finrank K W := by
  let F := L.comp W.subtype
  have hr : LinearMap.range F = W.map L := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a.val,a.property,ha⟩
    · rintro ⟨a,ha,hx⟩
      exact ⟨⟨a,ha⟩,hx⟩
  have hk : LinearMap.ker F = Submodule.comap W.subtype (W ⊓ LinearMap.ker L) := by
    ext x
    constructor
    · intro h
      exact ⟨x.property,h⟩
    · intro h
      exact h.2
  have hd := LinearMap.finrank_range_add_finrank_ker F
  rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (inf_le_left :
    W ⊓ LinearMap.ker L ≤ W)).finrank_eq] at hd
  exact hd

variable {X : Type r} [AddCommGroup X] [Module K X]
variable {Y : Type d} [AddCommGroup Y] [Module K Y]

/-- The projections must be nested: the rectangular piece lives in the kernel of the
new-new projection, and the old span lives in both kernels. Thus no rank is counted twice. -/
theorem two_projection_growth [Module.Finite K V] [Module.Finite K X] [Module.Finite K Y]
    (old new : Submodule K V) (p : V →ₗ[K] X) (q : V →ₗ[K] Y)
    (rect : Submodule K X) (diag : Submodule K Y)
    (hold : old ≤ new) (h₁ : old ≤ LinearMap.ker p) (h₂ : old ≤ LinearMap.ker q)
    (hr : rect ≤ (new ⊓ LinearMap.ker q).map p) (hd : diag ≤ new.map q) :
    finrank K old + finrank K rect + finrank K diag ≤ finrank K new := by
  have htop := rank_within new q
  have hmid := rank_within (new ⊓ LinearMap.ker q) p
  have ha := Submodule.finrank_mono (le_inf (le_inf hold h₂) h₁ :
    old ≤ (new ⊓ LinearMap.ker q) ⊓ LinearMap.ker p)
  have hb := Submodule.finrank_mono hr
  have hc := Submodule.finrank_mono hd
  omega

/-- The diagonal projection of the new span has rank three independently of the
old-by-new rectangle. The four graph cases then substitute their actual intersection. -/
theorem c5_growth [Module.Finite K V] [Module.Finite K X]
    (old new : Submodule K X) (p : X →ₗ[K] V × V × V)
    (q : X →ₗ[K] Fin 3 → K) (A B C : Submodule K V)
    (char2 : ∀ v : V, v + v = 0)
    (hold : old ≤ new) (h₁ : old ≤ LinearMap.ker p) (h₂ : old ≤ LinearMap.ker q)
    (hr : LinearMap.range (mixing A B C) ≤ (new ⊓ LinearMap.ker q).map p)
    (hu : ∀ i : Fin 3, ∃ v ∈ new, q v = Pi.single i (1 : K)) :
    finrank K old + 3 + finrank K A + finrank K B + finrank K C ≤
      finrank K new + finrank K (A ⊓ B ⊓ C : Submodule K V) := by
  have hd : (⊤ : Submodule K (Fin 3 → K)) ≤ new.map q := by
    rw [← (Pi.basisFun K (Fin 3)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,he⟩ := hu i
    exact ⟨v,hv,by simpa [Pi.basisFun_apply] using he⟩
  have h := two_projection_growth old new p q _ _ hold h₁ h₂ hr hd
  have htop : finrank K (⊤ : Submodule K (Fin 3 → K)) = 3 := by simp
  rw [htop] at h
  have hmix := mixing_rank A B C char2
  omega

theorem ear_growth [Module.Finite K V] [Module.Finite K U]
    (old new : Submodule K V) (p : V →ₗ[K] U) (target : Submodule K U)
    (hold : old ≤ new) (hkill : old ≤ LinearMap.ker p) (himage : target ≤ new.map p) :
    finrank K old + finrank K target ≤ finrank K new := by
  have hh := rank_within new p
  have ho := Submodule.finrank_mono (le_inf hold hkill :
    old ≤ new ⊓ LinearMap.ker p)
  have ht := Submodule.finrank_mono himage
  omega

/-- The three families supply the rectangle via vector addition, not independent pair dimensions. -/
theorem mixing_range_le_of_pair_maps
    (A B C : Submodule K V) (Z : Submodule K (V × V × V))
    (hA : ∀ a ∈ A, (a,a,0) ∈ Z) (hB : ∀ b ∈ B, (b,0,b) ∈ Z) (hC : ∀ c ∈ C, (0,c,c) ∈ Z) :
    LinearMap.range (mixing A B C) ≤ Z := by
  rintro _ ⟨x,rfl⟩
  have ha := hA _ x.1.property
  have hb := hB _ x.2.1.property
  have hc := hC _ x.2.2.property
  have hs := Z.add_mem (Z.add_mem ha hb) hc
  change (x.1.val + x.2.1.val,x.1.val + x.2.2.val,x.2.1.val + x.2.2.val) ∈ Z
  simpa using hs

/-! Concrete rank-one reading for the tripod step, separate from the graph lemma giving
the old-part difference spaces. -/
namespace Gram

variable {I : Type*}

abbrev Vec (K : Type u) (I : Type*) := I → K
abbrev Mat (K : Type u) (I : Type*) := (Fin 3 ⊕ I) → (Fin 3 ⊕ I) → K

def pattern (g : Fin 3) : Fin 3 → K := fun i => if i = g then 0 else 1

def rank1 (a : Fin 3 → K) (x : Vec K I) : Mat K I :=
  fun i j => Sum.elim a x i * Sum.elim a x j

def rect : Mat K I →ₗ[K] Vec K I × Vec K I × Vec K I where
  toFun A := (fun j => A (.inl 0) (.inr j), fun j => A (.inl 1) (.inr j),
    fun j => A (.inl 2) (.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonal : Mat K I →ₗ[K] (Fin 3 → K) where
  toFun A i := if i = 0 then A (.inl 1) (.inl 2) else
    if i = 1 then A (.inl 0) (.inl 2) else A (.inl 0) (.inl 1)
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' a A := by funext i; fin_cases i <;> rfl

def pairMap (a : Fin 3 → K) : Vec K I →ₗ[K] Vec K I × Vec K I × Vec K I where
  toFun v := (a 0 • v, a 1 • v, a 2 • v)
  map_add' _ _ := by simp [smul_add]
  map_smul' c x := by
    change (a 0 • (c • x), a 1 • (c • x), a 2 • (c • x)) =
      (c • (a 0 • x), c • (a 1 • x), c • (a 2 • x))
    rw [smul_comm (a 0) c x, smul_comm (a 1) c x, smul_comm (a 2) c x]

theorem rect_rank1 (a : Fin 3 → K) (x : Vec K I) :
    rect (rank1 a x) = pairMap a x := rfl

theorem diag_pattern (g : Fin 3) (x : Vec K I) :
    diagonal (rank1 (pattern g) x) = Pi.single g 1 := by
  funext i
  fin_cases i <;> fin_cases g <;> simp [diagonal,rank1,pattern]

theorem diag_zero_pattern (x : Vec K I) :
    diagonal (rank1 0 x) = 0 := by
  funext i
  fin_cases i <;> simp [diagonal,rank1]

theorem rect_zero_pattern (x : Vec K I) :
    rect (rank1 0 x) = 0 := by simp [rect_rank1,pairMap]

def differenceSpan (ok : Fin 3 → Vec K I → Prop) (g : Fin 3) : Submodule K (Vec K I) :=
  Submodule.span K {v | ∃ x y, ok g x ∧ ok g y ∧ v = x - y}

theorem differenceSpan_rect (ok : Fin 3 → Vec K I → Prop)
    (new : Submodule K (Mat K I))
    (hnew : ∀ g x, ok g x → rank1 (pattern g) x ∈ new) (g : Fin 3) :
    (differenceSpan ok g).map (pairMap (pattern g)) ≤ (new ⊓ LinearMap.ker diagonal).map rect := by
  rw [differenceSpan, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
  refine ⟨rank1 (pattern g) x - rank1 (pattern g) y, ⟨new.sub_mem (hnew g x hx) (hnew g y hy),?_⟩, ?_⟩
  · change diagonal (rank1 (pattern g) x - rank1 (pattern g) y) = 0
    rw [map_sub, diag_pattern, diag_pattern, sub_self]
  · rw [map_sub, rect_rank1, rect_rank1, map_sub]

/-- C5 for literal rank-one path vectors. The family for g consists of paths using
the two tripod legs different from g. This does not claim that such families exist
or identify their difference spans; those are precisely the graph inputs. -/
theorem c5_gram [Fintype I] (ok : Fin 3 → Vec K I → Prop)
    (old new : Submodule K (Mat K I))
    (char2 : ∀ v : Vec K I, v + v = 0)
    (hold : old ≤ new) (h₁ : old ≤ LinearMap.ker rect) (h₂ : old ≤ LinearMap.ker diagonal)
    (hnew : ∀ g x, ok g x → rank1 (pattern g) x ∈ new)
    (hfamily : ∀ g, ∃ x, ok g x) :
    finrank K old + 3 + finrank K (differenceSpan ok 2) +
      finrank K (differenceSpan ok 1) + finrank K (differenceSpan ok 0) ≤
      finrank K new + finrank K (differenceSpan ok 2 ⊓ differenceSpan ok 1 ⊓ differenceSpan ok 0 :
        Submodule K (Vec K I)) := by
  apply c5_growth old new rect diagonal (differenceSpan ok 2) (differenceSpan ok 1)
    (differenceSpan ok 0) char2 hold h₁ h₂
  · apply mixing_range_le_of_pair_maps
    · intro a ha
      have h := differenceSpan_rect ok new hnew 2
      have hh := h (Submodule.mem_map_of_mem (f := pairMap (pattern 2)) ha)
      simpa [pairMap, pattern] using hh
    · intro a ha
      have h := differenceSpan_rect ok new hnew 1
      have hh := h (Submodule.mem_map_of_mem (f := pairMap (pattern 1)) ha)
      simpa [pairMap, pattern] using hh
    · intro a ha
      have h := differenceSpan_rect ok new hnew 0
      have hh := h (Submodule.mem_map_of_mem (f := pairMap (pattern 0)) ha)
      simpa [pairMap, pattern] using hh
  · intro g
    obtain ⟨x,hx⟩ := hfamily g
    exact ⟨rank1 (pattern g) x,hnew g x hx,diag_pattern g x⟩

end Gram
end
end Kuratowski.TripodRank
