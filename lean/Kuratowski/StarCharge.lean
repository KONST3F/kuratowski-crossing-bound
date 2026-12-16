import Lean

/-! Event-level accounting for weighted two-pole gluing.
Geometry supplies the list of original events and the sublist after cleanup.
Lists (not sets) retain distinct transverse points with the same edge labels. -/
namespace Kuratowski.Release.StarCharge

inductive Side where
  | left | right

inductive Pole where
  | s | t

def Side.other : Side → Side
  | .left => .right
  | .right => .left

inductive OldEvent (E : Type u) where
  | real (keep : Bool) (e f : E)
  | virtual (side : Side) (pole : Pole) (f : E)

variable {E : Type u}

def weightSum (w : E → Nat) (xs : List E) : Nat := (xs.map w).sum

def crossingCost (w : E → Nat) (xs : List (E × E)) : Nat :=
  (xs.map (fun p => w p.1 * w p.2)).sum

def chosenStar (w : E → Nat) (stars : Side → Pole → List E) (v : Pole) : List E :=
  if weightSum w (stars .left v) ≤ weightSum w (stars .right v) then stars .left v
  else stars .right v

def emit (w : E → Nat) (stars : Side → Pole → List E) : OldEvent E → List (E × E)
  | .real keep e f => if keep then [(e,f)] else []
  | .virtual _ v f => (chosenStar w stars v).map (fun e => (e,f))

def oldPrice (w : E → Nat) (p : Side → Nat) : OldEvent E → Nat
  | .real _ e f => w e * w f
  | .virtual side _ f => p side.other * w f

def oldCost (w : E → Nat) (p : Side → Nat) (xs : List (OldEvent E)) : Nat :=
  (xs.map (oldPrice w p)).sum

theorem crossingCost_append (w : E → Nat) (xs ys : List (E × E)) :
    crossingCost w (xs ++ ys) = crossingCost w xs + crossingCost w ys := by
  simp only [crossingCost, List.map_append, List.sum_append]

theorem strip_block_charge (w : E → Nat) (xs : List E) (f : E) :
    crossingCost w (xs.map (fun e => (e,f))) = weightSum w xs * w f := by
  induction xs with
  | nil => simp [crossingCost, weightSum]
  | cons x xs ih =>
    change w x * w f + crossingCost w (xs.map (fun e => (e,f))) =
      (w x + weightSum w xs) * w f
    rw [ih, Nat.add_mul]

theorem self_event_charge (w : E → Nat) (f : E) :
    crossingCost w [(f,f)] = w f * w f := by
  simp [crossingCost]

private theorem chosen_bounds (w : E → Nat) (p : Side → Nat)
    (stars : Side → Pole → List E)
    (bound : ∀ F v, weightSum w (stars F v) ≤ p F) (v : Pole) :
    weightSum w (chosenStar w stars v) ≤ p .left ∧
      weightSum w (chosenStar w stars v) ≤ p .right := by
  unfold chosenStar
  split
  next h => exact ⟨bound .left v, Nat.le_trans h (bound .right v)⟩
  next h =>
    have h' : weightSum w (stars .right v) ≤ weightSum w (stars .left v) := by omega
    exact ⟨Nat.le_trans h' (bound .left v), bound .right v⟩

theorem old_event_charge (w : E → Nat) (p : Side → Nat)
    (stars : Side → Pole → List E)
    (bound : ∀ F v, weightSum w (stars F v) ≤ p F) (x : OldEvent E) :
    crossingCost w (emit w stars x) ≤ oldPrice w p x := by
  cases x with
  | real keep e f =>
    cases keep <;> simp [emit, crossingCost, oldPrice]
  | virtual F v f =>
    change crossingCost w ((chosenStar w stars v).map (fun e => (e,f))) ≤
      p F.other * w f
    rw [strip_block_charge]
    have h := chosen_bounds w p stars bound v
    cases F with
    | left => exact Nat.mul_le_mul_right (w f) h.2
    | right => exact Nat.mul_le_mul_right (w f) h.1

theorem emitted_cost (w : E → Nat) (p : Side → Nat)
    (stars : Side → Pole → List E)
    (bound : ∀ F v, weightSum w (stars F v) ≤ p F) (xs : List (OldEvent E)) :
    crossingCost w (xs.flatMap (emit w stars)) ≤ oldCost w p xs := by
  induction xs with
  | nil => simp [crossingCost, oldCost]
  | cons x xs ih =>
    change crossingCost w (emit w stars x ++ xs.flatMap (emit w stars)) ≤
      oldPrice w p x + oldCost w p xs
    rw [crossingCost_append]
    exact Nat.add_le_add (old_event_charge w p stars bound x) ih

theorem crossingCost_sublist (w : E → Nat) {xs ys : List (E × E)}
    (h : xs.Sublist ys) : crossingCost w xs ≤ crossingCost w ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons q _ ih =>
    change crossingCost w _ ≤ w q.1 * w q.2 + crossingCost w _
    omega
  | cons_cons q _ ih =>
    change w q.1 * w q.2 + crossingCost w _ ≤ w q.1 * w q.2 + crossingCost w _
    exact Nat.add_le_add_left ih _

/-- Only event accounting: the geometric construction must prove the
sublist premise. A pair with equal labels counts as a temporary self event. -/
theorem gluing_budget (w : E → Nat) (p : Side → Nat)
    (stars : Side → Pole → List E)
    (bound : ∀ F v, weightSum w (stars F v) ≤ p F)
    (oldA oldB : List (OldEvent E)) (after : List (E × E))
    (cleanup : after.Sublist ((oldA ++ oldB).flatMap (emit w stars))) :
    crossingCost w after ≤ oldCost w p oldA + oldCost w p oldB := by
  have h := Nat.le_trans (crossingCost_sublist w cleanup) (emitted_cost w p stars bound (oldA ++ oldB))
  simpa only [oldCost, List.map_append, List.sum_append] using h

end Kuratowski.Release.StarCharge

#print axioms Kuratowski.Release.StarCharge.strip_block_charge
#print axioms Kuratowski.Release.StarCharge.self_event_charge
#print axioms Kuratowski.Release.StarCharge.gluing_budget
