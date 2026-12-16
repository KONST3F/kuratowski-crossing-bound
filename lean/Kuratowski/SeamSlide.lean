import SeamBasic

/-! Sliding a spoke across a block of a vertex rotation.

Only two local changes are used by the slide: insertion of a monochromatic
pair and splitting a rotation. Equal colours pass for free. Each inserted
crossing records its two original colours and can be kept out of the
contractible part of the drawing. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

structure Surgery (E : Type) : Prop where
  split : ∀ (x : Option E) (A B : List (Option E)) (P : Bag E),
    Real ((A ++ B) :: P) → Real ((x :: A) :: (x :: B) :: P)
  double : ∀ (x : Option E) (A B : List (Option E)) (P : Bag E),
    Real ((A ++ B) :: P) → Real ((A ++ x :: x :: B) :: P)
  contract : ∀ (g : E) (A : List (Option E)) (R : Bag E), some g ∉ A →
    Real ((some g :: A) :: R) →
    ∃ (B C : List (Option E)) (P : Bag E),
      R.Perm ((B ++ some g :: C) :: P) ∧ Real ((none :: (C ++ B) ++ none :: A) :: P)

namespace Surgery
variable {E : Type}
def price (w : E → ℕ) (xs : List (Option E)) := (xs.map (fun x => x.elim 0 w)).sum

theorem tab_append (w : E → ℕ) (t u : List (Option E × Option E)) :
    tab w (t ++ u) = tab w t + tab w u := by simp [tab]

theorem swap (s : Surgery E) (w : E → ℕ) (g : E) (x y : Option E)
    (L : List (Option E)) (R : Bag E) (hx : x ≠ some g) (hy : y ≠ some g)
    (h : Real ((x :: y :: L) :: R)) :
    ∃ t : List (Option E × Option E),
      (∀ p ∈ t, proper p) ∧ some g ∉ (t.map turn).flatten ∧
      tab w t ≤ x.elim 0 w * y.elim 0 w ∧
      Real ((y :: x :: L) :: (t.map turn ++ R)) := by
  by_cases e : x = y
  · subst y
    exact ⟨[], by simp, by simp, by simp [tab], h⟩
  have h₁ := s.double x [x,y] L R h
  have h₂ := s.split y [x,y,x] (x :: L) R h₁
  refine ⟨[(y,x)], ?_, ?_, ?_, h₂.perm (List.Perm.swap _ _ _)⟩
  · simp only [List.mem_singleton, forall_eq]
    exact fun a ha hb => e (hb.trans ha.symm)
  · simp [turn, Ne.symm hx, Ne.symm hy]
  · simp [tab, fee, Nat.mul_comm]

theorem slide (s : Surgery E) (w : E → ℕ) (g : E) (x : Option E)
    (L M : List (Option E)) (R : Bag E) (hx : x ≠ some g) (hl : some g ∉ L)
    (h : Real ((x :: (L ++ M)) :: R)) :
    ∃ t : List (Option E × Option E),
      (∀ p ∈ t, proper p) ∧ some g ∉ (t.map turn).flatten ∧
      tab w t ≤ x.elim 0 w * price w L ∧
      Real ((L ++ x :: M) :: (t.map turn ++ R)) := by
  induction L generalizing M R with
  | nil => exact ⟨[], by simp, by simp, by simp [tab], h⟩
  | cons y L ih =>
    simp only [List.mem_cons, not_or] at hl
    obtain ⟨u, hu, qu, cu, h₁⟩ := s.swap w g x y (L ++ M) R hx (Ne.symm hl.1) h
    have h₂ := Real.rotate [y] (x :: (L ++ M)) _ h₁
    rw [List.cons_append, List.append_assoc] at h₂
    obtain ⟨t, ht, qt, ct, h₃⟩ := ih (M ++ [y]) _ hl.2 h₂
    refine ⟨t ++ u, ?_, ?_, ?_, ?_⟩
    · simpa only [List.forall_mem_append] using And.intro ht hu
    · simp [qt, qu]
    · have hp : price w (y :: L) = y.elim 0 w + price w L := by simp [price]
      rw [tab_append, hp, Nat.mul_add, Nat.add_comm]
      exact Nat.add_le_add cu ct
    · rw [List.map_append, List.append_assoc, List.cons_append]
      apply Real.rotate (L ++ x :: M) [y]
      simpa only [List.append_assoc, List.cons_append] using h₃

theorem cross (s : Surgery E) (w : E → ℕ) (g : E) (x : Option E)
    (A : List (Option E)) (R : Bag E) (hx : x ≠ some g) (ha : some g ∉ A)
    (light : price w A ≤ w g)
    (h : Real ((none :: x :: some g :: x :: none :: A) :: R)) :
    ∃ t : List (Option E × Option E),
      (∀ p ∈ t, proper p) ∧ some g ∉ (t.map turn).flatten ∧
      tab w t ≤ x.elim 0 w * w g ∧
      Real ((some g :: none :: A ++ [none]) :: (t.map turn ++ R)) := by
  have h₁ := Real.rotate [none,x,some g] (x :: none :: A) R h
  obtain ⟨t, ht, qt, ct, h₂⟩ := s.slide w g x (none :: A) [none,x,some g] R hx
    (by simp [ha]) h₁
  have h₃ := Real.rotate (none :: A) [x,none,x,some g] _ h₂
  have h₄ := s.split none [x,none,x] (some g :: none :: A) _ h₃
  have h₅ := h₄.perm (List.Perm.swap _ _ _)
  have h₆ := Real.rotate [none] (some g :: none :: A) _ h₅
  refine ⟨(none,x) :: t, ?_, ?_, ?_, h₆⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [proper]
    · exact ht p hp
  · simp [turn, Ne.symm hx] at qt ⊢
    exact qt
  · have c := ct.trans (Nat.mul_le_mul_left _ (show price w (none :: A) ≤ w g by
      simpa [price] using light))
    simpa [tab, fee] using c

end Surgery
end
end Kuratowski.Rotation.Painted
