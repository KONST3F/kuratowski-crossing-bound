import SpliceRows

/-! Identity-preserving recolouring of each augmented side into a common
alphabet, keeping the virtual owner separate from absent ink. -/
namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
open scoped BigOperators
noncomputable section

@[simp] theorem incidences_append {E : Type} (e : E) (x y : List (Option E)) :
    incidences e (x++y) = incidences e x + incidences e y := by
  simp [incidences]

theorem incidences_perm {E : Type} (e : E) {x y : List (Option E)} (h : x.Perm y) :
    incidences e x = incidences e y :=
  (h.map _).sum_eq

@[simp] theorem incidences_empty_slots {E : Type} (e : E) (n : ℕ) :
    incidences e (List.replicate n none) = 0 := by
  simp [incidences]

theorem incidences_map {A B : Type} (f : A ↪ B) (e : A) (u : List (Option A)) :
    incidences (f e) (u.map (Option.map f)) = incidences e u := by
  induction u with
  | nil => simp [incidences]
  | cons a u ih =>
    cases a with
    | none => simpa
    | some a =>
      simp only [incidences, List.map_cons, Option.map_some, Option.some.injEq, List.sum_cons] at *
      rw [ih, f.injective.eq_iff]

theorem incidences_missing {A B : Type} (f : A → B) (e : B) (u : List (Option A))
    (h : ∀ a, f a ≠ e) :
    incidences e (u.map (Option.map f)) = 0 := by
  induction u with
  | nil => simp [incidences]
  | cons a u ih =>
    cases a with
    | none => simpa
    | some a =>
      simp only [incidences, List.map_cons, Option.map_some, Option.some.injEq, List.sum_cons] at *
      rw [ih]
      simp [h a]

theorem incidences_merge {E : Type} (e : E) {a b c : List (Option E)} (n : ℕ)
    (h : c.Perm (List.replicate n none ++ (a++b))) :
    incidences e c = incidences e a + incidences e b := by
  rw [incidences_perm e h, incidences_append, incidences_empty_slots, zero_add, incidences_append]

variable {E : Type}

def virtualEdge (F : Finset E) : augmented F := ⟨none, by simp [augmented]⟩

private def paintEdgeFun {F U : Finset E} (h : F ⊆ U) : augmented F → Option U
  | ⟨none,_⟩ => none
  | ⟨some a,ha⟩ => some ⟨a,h (realPart_subset (Finset.Subset.rfl (s := augmented F)) ((mem_realPart _ _).mpr ha))⟩

private theorem paintEdgeFun_val {F U : Finset E} (h : F ⊆ U) (x : augmented F) :
    (paintEdgeFun h x).map Subtype.val = x.val := by
  obtain ⟨x,hx⟩ := x
  cases x <;> rfl

def paintEdge {F U : Finset E} (h : F ⊆ U) : augmented F ↪ Option U where
  toFun := paintEdgeFun h
  inj' := by
    intro x y he
    apply Subtype.ext
    rw [← paintEdgeFun_val h x, ← paintEdgeFun_val h y, he]

theorem paintEdge_val {F U : Finset E} (h : F ⊆ U) (x : augmented F) :
    (paintEdge h x).map Subtype.val = x.val :=
  paintEdgeFun_val h x

theorem paintEdge_real_supported {F U : Finset E} (h : F ⊆ U) (x : augmented F)
    (e : U) (he : paintEdge h x = some e) : e.val ∈ F := by
  apply realPart_subset (Finset.Subset.rfl (s := augmented F)) (S := augmented F)
  apply (mem_realPart _ _).mpr
  have hv : some e.val = x.val := by simpa only [he,Option.map_some] using paintEdge_val h x
  exact hv.symm ▸ x.property


@[simp] theorem paintEdge_virtual {F U : Finset E} (h : F ⊆ U) :
    paintEdge h (virtualEdge F) = none := rfl

theorem paintEdge_some {F U : Finset E} (h : F ⊆ U) (e : augmented F) (x : F)
    (hx : e.val = some x.val) :
    paintEdge h e = some ⟨x.val,h x.property⟩ := by
  have hx' : e = ⟨some x.val, hx ▸ e.property⟩ := Subtype.ext hx
  rw [hx']
  rfl

def stripGuide {E : Type} : Option (Option E) → Option E
  | none => none
  | some e => e

theorem stripGuide_incidence {E : Type} (e : E) (u : List (Option (Option E))) :
    incidences e (u.map stripGuide) = incidences (some e) u := by
  induction u with
  | nil => simp [incidences]
  | cons a u ih =>
    rcases a with _| (_|b) <;> simp [incidences,stripGuide] at * <;> simp [ih]

theorem incidence_split {V E : Type} (G : Graph V E) (Z : TwoPole G) (x : V)
    (e : ↥(Z.left∪Z.right)) :
    (if e.val ∈ Z.left then endsCount G x e.val else 0) +
      (if e.val ∈ Z.right then endsCount G x e.val else 0) = endsCount G x e.val := by
  classical
  rcases Finset.mem_union.mp e.property with hl|hr
  · have hnot : e.val ∉ Z.right := fun h => (Finset.disjoint_left.mp Z.apart hl h).elim
    simp [hl,hnot]
  · have hnot : e.val ∉ Z.left := fun h => (Finset.disjoint_left.mp Z.apart h hr).elim
    simp [hr,hnot]

end
end Kuratowski.Rotation.Painted
