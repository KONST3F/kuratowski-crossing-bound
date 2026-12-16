import Kuratowski.PortMatching

/-! Free-cycle-coordinate completion and projection in I1. The geometric C3 inclusion is explicit. -/
namespace Kuratowski.PortCoordinates
open scoped BigOperators Classical
noncomputable section
universe u v z
variable {C : Type u} [LinearOrder C] {K : Type z}

/-- Query indices are allowed unordered pairs, stored once with their lesser coordinate first,
and all diagonals except return legs. -/
abbrev Query (ret : Set C) (allowed : C → C → Prop) :=
  {i : C // i ∉ ret} ⊕ {p : C × C // p.1 < p.2 ∧ allowed p.1 p.2}

def Query.pos {ret : Set C} {allowed : C → C → Prop} :
    Query ret allowed → C × C
  | .inl i => (i.val,i.val)
  | .inr p => p.val

def Query.support {ret : Set C} {allowed : C → C → Prop}
    (q : Query ret allowed) : Finset C :=
  {q.pos.1,q.pos.2}

def read {ret : Set C} {allowed : C → C → Prop} [Semiring K] :
    (C → C → K) →ₗ[K] (Query ret allowed → K) where
  toFun A q := A q.pos.1 q.pos.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem read_apply {ret : Set C} {allowed : C → C → Prop} [Semiring K]
    (M : C → C → K) (q : Query ret allowed) :
    read M q = M q.pos.1 q.pos.2 := rfl

def admissible [AddCommMonoid K] (legs : Finset C) (ret : Set C) (allowed : C → C → Prop)
    (A : C → C → K) : Prop :=
  (∀ i j, A i j = A j i) ∧
  (∀ i j, i ≠ j → ¬ allowed i j → A i j = 0) ∧
  (∀ i ∈ ret, ∑ e ∈ legs, A e i = 0)

def upper {ret : Set C} {allowed : C → C → Prop} [Zero K]
    (f : Query ret allowed → K) (i j : C) : K :=
  if h : i < j ∧ allowed i j then f (.inr ⟨(i,j),h⟩) else 0

def off {ret : Set C} {allowed : C → C → Prop} [AddZeroClass K]
    (f : Query ret allowed → K) (i j : C) : K :=
  upper f i j + upper f j i

def diag {ret : Set C} {allowed : C → C → Prop} [AddCommGroup K]
    (legs : Finset C) (f : Query ret allowed → K) (i : C) : K :=
  if h : i ∈ ret then -(∑ e ∈ legs.erase i, off f e i) else f (.inl ⟨i,h⟩)

def complete {ret : Set C} {allowed : C → C → Prop} [AddCommGroup K]
    (legs : Finset C) (f : Query ret allowed → K) (i j : C) : K :=
  if i = j then diag legs f i else off f i j

theorem complete_admissible {ret : Set C} {allowed : C → C → Prop} [AddCommGroup K]
    (legs : Finset C) (hret : ∀ i ∈ ret, i ∈ legs)
    (hs : ∀ i j, allowed i j ↔ allowed j i) (f : Query ret allowed → K) :
    admissible legs ret allowed (complete legs f) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · simp [h]
    · simp [complete,h,Ne.symm h,off,add_comm]
  · intro i j hne hn
    have hn' : ¬ allowed j i := fun h => hn ((hs i j).mpr h)
    simp [complete,hne,off,upper,hn,hn']
  · intro i hi
    have hmem := hret i hi
    rw [← Finset.sum_erase_add _ _ hmem]
    have hsum : (∑ e ∈ legs.erase i, complete legs f e i) = ∑ e ∈ legs.erase i, off f e i := by
      apply Finset.sum_congr rfl
      intro e he
      simp [complete, Finset.ne_of_mem_erase he]
    rw [hsum]
    simp [complete,diag,hi]

@[simp] theorem read_complete {ret : Set C} {allowed : C → C → Prop} [Ring K]
    (legs : Finset C) (f : Query ret allowed → K) :
    read (complete legs f) = f := by
  funext q
  cases q with
  | inl i => simp [Query.pos,complete,diag,i.property]
  | inr p =>
      have h := p.property
      simp [Query.pos,complete,off,upper,h,ne_of_lt h.1,not_lt_of_ge h.1.le]

def square [Mul K] (v : C → K) : C → C → K := fun i j => v i * v j

/-- This is exactly the admissible-matrix inclusion needed after passing C3 to the free
cycle coordinates: proving that inclusion is a separate graph problem. -/
theorem query_span_of_free_C3 {Path : Type v} {ret : Set C} {allowed : C → C → Prop}
    [Ring K] (legs : Finset C) (hret : ∀ i ∈ ret, i ∈ legs)
    (hs : ∀ i j, allowed i j ↔ allowed j i)
    (v : Path → C → K)
    (hC3 : ∀ A, admissible legs ret allowed A →
      A ∈ Submodule.span K (Set.range (fun p => square (v p)))) :
    Submodule.span K (Set.range (fun p => (read (ret := ret) (allowed := allowed) (square (v p))))) = ⊤ := by
  apply top_unique
  intro f _
  let A := complete legs f
  have ha := hC3 A (complete_admissible legs hret hs f)
  let L : (C → C → K) →ₗ[K] (Query ret allowed → K) := read
  change f ∈ Submodule.span K (Set.range (L ∘ fun p => square (v p)))
  rw [Set.range_comp, ← Submodule.map_span]
  exact ⟨A,ha,read_complete legs f⟩

variable {E : Type*}

def freeIndicator [DecidableEq E] [Zero K] [One K] (inc : C ↪ E)
    (P : Finset E) (i : C) : K :=
  if inc i ∈ P then 1 else 0

def row [DecidableEq E] [Semiring K] {ret : Set C} {allowed : C → C → Prop}
    (inc : C ↪ E) (P : Finset E) : Query ret allowed → K :=
  read (square (freeIndicator inc P))

theorem row_supported [DecidableEq E] [Semiring K] [Nontrivial K]
    {ret : Set C} {allowed : C → C → Prop}
    (inc : C ↪ E) (P : Finset E) (q : Query ret allowed) :
    row (K := K) inc P q ≠ 0 ↔ q.support.map inc ⊆ P := by
  show freeIndicator inc P q.pos.1 * freeIndicator inc P q.pos.2 ≠ (0 : K) ↔ _
  by_cases h₁ : inc q.pos.1 ∈ P <;> by_cases h₂ : inc q.pos.2 ∈ P <;>
    simp [freeIndicator, Query.support, h₁, h₂, Finset.insert_subset_iff]

/-- An ordinary path with just one free edge has precisely its diagonal coordinate row. -/
theorem row_single [DecidableEq E] [Semiring K]
    {ret : Set C} {allowed : C → C → Prop}
    (inc : C ↪ E) (P : Finset E) (d : {c : C // c ∉ ret})
    (hP : ∀ i, inc i ∈ P ↔ i = d.val) :
    row (K := K) inc P = Pi.single (Sum.inl d : Query ret allowed) 1 := by
  funext q
  cases q with
  | inl i =>
      by_cases h : i = d
      · subst i; simp [row, square, Query.pos, freeIndicator, hP]
      · have hv : i.val ≠ d.val := fun h' => h (Subtype.ext h')
        simp [row, square, Query.pos, freeIndicator, hP,h,hv]
  | inr p =>
      have hn : p.val.1 ≠ p.val.2 := ne_of_lt p.property.1
      by_cases h : p.val.1 = d.val
      · have hv : p.val.2 ≠ d.val := fun h' => hn (h.trans h'.symm)
        simp [row, square, Query.pos, freeIndicator, hP,h,hv]
      · simp [row, square, Query.pos,freeIndicator,hP,h]

/-- I1/I2 with actual edge-set queries and paths; the exact remaining graph input is the
free-coordinate version of C3, and the distinguished paths really have their indicated
single free edge. -/
theorem paths_matched [DecidableEq E] [Field K]
    {Path : Type v} [Fintype Path] {ret : Set C} {allowed : C → C → Prop}
    [Fintype (Query ret allowed)]
    (legs : Finset C) (hret : ∀ i ∈ ret, i ∈ legs)
    (hs : ∀ i j, allowed i j ↔ allowed j i)
    (inc : C ↪ E) (P : Path → Finset E)
    (hC3 : ∀ A : C → C → K, admissible legs ret allowed A →
      A ∈ Submodule.span K (Set.range (fun p => square (freeIndicator inc (P p)))))
    (S : Set (Query ret allowed)) (fixed : S → Path)
    (hfix : ∀ q : S, ∃ d : {c : C // c ∉ ret}, q.val = Sum.inl d ∧
      ∀ i, inc i ∈ P (fixed q) ↔ i = d.val)
    (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) :
    ∃ g : Query ret allowed ↪ Path, (∀ q, q.support.map inc ⊆ P (g q)) ∧
      (∀ q : S, g q.val = fixed q) ∧
      (∑ q : Query ret allowed, PortMatching.weight w (q.support.map inc)) ≤
        ∑ p, PortMatching.weight w (P p) := by
  have hspan := query_span_of_free_C3 (K := K) legs hret hs (fun p => freeIndicator inc (P p)) hC3
  have hunit (q : S) : row (K := K) inc (P (fixed q)) = Pi.single q.val 1 := by
    obtain ⟨d,hd,hp⟩ := hfix q
    rw [hd]
    exact row_single inc _ d hp
  exact PortMatching.matching_and_charge (fun p => row inc (P p)) S fixed hunit hspan w hw
    (fun q => q.support.map inc) P (fun p q h => (row_supported inc (P p) q).mp h)

/-- The extension matrix acts on the two free indices separately. -/
def extendMatrix [Semiring K] (L : (C → K) →ₗ[K] (E → K))
    (A : C → C → K) (i j : E) : K :=
  L (fun c => L (A c) j) i

theorem expand_on_units [Fintype C] [Semiring K]
    (L : (C → K) →ₗ[K] (E → K)) (x : C → K) (e : E) :
    L x e = ∑ i, x i * L (Pi.single i (1 : K)) e := by
  have hx : (∑ i, x i • Pi.single i (1 : K)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  calc
    _ = L (∑ i, x i • Pi.single i (1 : K)) e := congrArg (fun y => L y e) hx.symm
    _ = _ := by simp [map_sum,Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem extendMatrix_symm [Fintype C] [CommSemiring K]
    (L : (C → K) →ₗ[K] (E → K)) (A : C → C → K)
    (hA : ∀ i j, A i j = A j i) :
    ∀ e f, extendMatrix L A e f = extendMatrix L A f e := by
  intro e f
  simp only [extendMatrix]
  rw [expand_on_units L _ e, expand_on_units L _ f]
  simp_rw [expand_on_units L (A _), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i]
  ac_rfl

omit [LinearOrder C] in
theorem extendMatrix_free [Semiring K] (L : (C → K) →ₗ[K] (E → K)) (inc : C ↪ E)
    (hL : ∀ v c, L v (inc c) = v c) (A : C → C → K) (i j : C) :
    extendMatrix L A (inc i) (inc j) = A i j := by simp [extendMatrix,hL]

omit [LinearOrder C] in
theorem extendMatrix_anchor [Semiring K]
    (L : (C → K) →ₗ[K] (E → K)) (inc : C ↪ E)
    (hL : ∀ v c, L v (inc c) = v c) (anchor : E) (legs : Finset C)
    (hanchor : ∀ v, L v anchor = ∑ c ∈ legs, v c)
    (A : C → C → K) (j : C) :
    extendMatrix L A anchor (inc j) = ∑ i ∈ legs, A i j := by simp [extendMatrix,hL,hanchor]

def projectMatrix [Semiring K] (inc : C ↪ E) :
    (E → E → K) →ₗ[K] (C → C → K) where
  toFun A i j := A (inc i) (inc j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate bridge for the full input of C3.
The linear map L identifies the ambient cycle vectors with free coordinates before any matching.
The relation bad is the set of forbidden same-label distinct-leg pairs. All such pairs are either
free-free, or the anchor paired with a return leg. C3's inclusion remains explicit. -/
theorem free_C3_of_full [Fintype C] [CommRing K] {Path : Type v}
    {ret : Set C} {allowed : C → C → Prop}
    (inc : C ↪ E) (L : (C → K) →ₗ[K] (E → K))
    (hL : ∀ v c, L v (inc c) = v c) (anchor : E) (legs : Finset C)
    (hanchor : ∀ v, L v anchor = ∑ c ∈ legs, v c)
    (bad : E → E → Prop)
    (bad_cases : ∀ x y, bad x y →
      (∃ i j, x = inc i ∧ y = inc j ∧ i ≠ j ∧ ¬ allowed i j) ∨
      (∃ j ∈ ret, x = anchor ∧ y = inc j) ∨ (∃ j ∈ ret, y = anchor ∧ x = inc j))
    (p : Path → E → K)
    (hfull : ∀ A : E → E → K, (∀ x y, A x y = A y x) →
      (∀ y, (fun x => A x y) ∈ LinearMap.range L) →
      (∀ x y, bad x y → A x y = 0) →
      A ∈ Submodule.span K (Set.range (fun j => fun x y => p j x * p j y)))
    (A : C → C → K) (ha : admissible legs ret allowed A) :
    A ∈ Submodule.span K (Set.range (fun j => square (fun c => p j (inc c)))) := by
  let Z := extendMatrix L A
  have hsym := extendMatrix_symm L A ha.1
  have hz : Z ∈ Submodule.span K (Set.range (fun j => fun x y => p j x * p j y)) := by
    apply hfull Z hsym
    · intro y
      exact ⟨fun c => L (A c) y, rfl⟩
    · intro x y hxy
      rcases bad_cases x y hxy with ⟨i,j,hx,hy,hne,hb⟩ | ⟨j,hj,hx,hy⟩ | ⟨j,hj,hy,hx⟩
      · subst x
        subst y
        change extendMatrix L A (inc i) (inc j) = 0
        rw [extendMatrix_free L inc hL]
        exact ha.2.1 i j hne hb
      · subst x
        subst y
        change extendMatrix L A anchor (inc j) = 0
        rw [extendMatrix_anchor L inc hL anchor legs hanchor]
        exact ha.2.2 j hj
      · subst x
        subst y
        change extendMatrix L A (inc j) anchor = 0
        rw [hsym, extendMatrix_anchor L inc hL anchor legs hanchor]
        exact ha.2.2 j hj
  let proj := projectMatrix (K := K) inc
  have hA : proj Z = A := by
    funext i j
    exact extendMatrix_free L inc hL A i j
  change A ∈ Submodule.span K (Set.range (proj ∘ (fun j => fun x y => p j x * p j y)))
  rw [Set.range_comp, ← Submodule.map_span]
  exact ⟨Z,hz,hA⟩

end
end Kuratowski.PortCoordinates
