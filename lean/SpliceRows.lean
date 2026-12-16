import SeamScene

/-! Local bookkeeping for the two-pole seam: stars are exact sums of
real incident edge weights; a parallel empty-painted slot is free. -/
namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
open scoped BigOperators
noncomputable section

def rowCost {E : Type} (w : E → ℕ) (u : List (Option E)) : ℕ :=
  (u.map fun a => a.elim 0 w).sum

@[simp] theorem rowCost_append {E : Type} (w : E → ℕ) (a b : List (Option E)) :
    rowCost w (a++b) = rowCost w a + rowCost w b := by simp [rowCost]

@[simp] theorem rowCost_none {E : Type} (w : E → ℕ) (a : List (Option E)) :
    rowCost w (none::a) = rowCost w a := by simp [rowCost]

def incidences {E : Type} (e : E) (u : List (Option E)) : ℕ :=
  (u.map fun a => if a = some e then 1 else 0).sum

@[simp] theorem incidences_none {E : Type} (e : E) (a : List (Option E)) :
    incidences e (none::a) = incidences e a := by
  simp [incidences]

theorem rowCost_sum {E : Type} [Fintype E] (w : E → ℕ) (u : List (Option E)) :
    rowCost w u = ∑ e : E, incidences e u * w e := by
  classical
  induction u with
  | nil => simp [rowCost,incidences]
  | cons a u ih =>
    cases a with
    | none => simpa
    | some a =>
      simp only [rowCost,List.map_cons,List.sum_cons,Option.elim_some] at *
      rw [ih]
      simp only [incidences,List.map_cons,List.sum_cons,Option.some.injEq, Nat.add_mul, Finset.sum_add_distrib]
      simp [ite_mul]

def endsCount {V E : Type} (G : Graph V E) (x : V) (e : E) : ℕ :=
  (if (G.ends e).1=x then 1 else 0) + (if (G.ends e).2=x then 1 else 0)

def IncidenceRow {V E : Type} (G : Graph V E) (F : Finset E) (x : V)
    (u : List (Option F)) : Prop :=
  ∀ e : F, incidences e u = endsCount G x e.val

theorem endsCount_indicator {V E : Type} {G : Graph V E} (hG : G.Loopless) (x : V) (e : E) :
    endsCount G x e = if G.Incident e x then 1 else 0 := by
  by_cases h₁ : (G.ends e).1=x <;> by_cases h₂ : (G.ends e).2=x
  · exact (hG e (h₁.trans h₂.symm)).elim
  all_goals simp [endsCount,Graph.Incident,h₁,h₂]

theorem rowCost_eq_star {V E : Type} {G : Graph V E} {F : Finset E} (hG : G.Loopless)
    (w : E → ℕ) (x : V) (u : List (Option F)) (hu : IncidenceRow G F x u) :
    rowCost (fun e => w e.val) u = starWeight G F w x := by
  classical
  rw [rowCost_sum]
  calc
    (∑ e : F, incidences e u * w e.val) =
        ∑ e : F, if G.Incident e.val x then w e.val else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have h := hu e
      rw [h, endsCount_indicator hG]
      split <;> simp
    _ = starWeight G F w x := by
      rw [starWeight,Finset.sum_filter,← Finset.sum_attach F]
      rfl

theorem cheaper_star {V E : Type} {G : Graph V E} (Z : TwoPole G) (w : E → ℕ)
    {p q : ℕ} (a : starWeight G Z.left w Z.t ≤ p) (b : starWeight G Z.right w Z.t ≤ q) :
    starWeight G Z.left w Z.t ≤ min p q ∨ starWeight G Z.right w Z.t ≤ min p q := by
  rcases le_total p q with h|h
  · exact Or.inl (by rwa [min_eq_left h])
  · exact Or.inr (by rwa [min_eq_right h])

theorem tab_append {E : Type} (w : E → ℕ) (a b : List (Option E × Option E)) :
    tab w (a ++ b) = tab w a + tab w b := by simp [tab]

theorem tab_mono {E : Type} (w u : E → ℕ) (h : ∀ a, w a ≤ u a)
    (ts : List (Option E × Option E)) :
    tab w ts ≤ tab u ts := by
  induction ts with
  | nil => simp [tab]
  | cons a ts ih =>
    change fee w a + tab w ts ≤ fee u a + tab u ts
    refine Nat.add_le_add (Nat.mul_le_mul ?_ ?_) ih
    · cases hx : a.1 with
      | none => simp
      | some x => simpa [hx] using h x
    · cases hx : a.2 with
      | none => simp
      | some x => simpa [hx] using h x

end
end Kuratowski.Rotation.Painted
