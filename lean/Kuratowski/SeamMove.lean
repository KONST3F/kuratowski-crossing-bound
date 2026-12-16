import Kuratowski.SeamMoveCore
import SeamPrimitives

/-! The virtual-pole move in a connected spherical drawing. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section
variable {E : Type}

theorem move (w : E → ℕ) (g : E) (A B : List (Option E))
    (P : Bag E) (bs : List (Option E)) (ts : List (Option E × Option E))
    (quiet : ∀ x ∈ A ++ B ++ P.flatten, x ≠ some g)
    (light : (A.map (fun x => x.elim 0 w)).sum ≤ w g) (prop : ∀ p ∈ ts, proper p)
    (h : Real ((some g :: A) :: (some g :: B) :: (P ++ bs.map bend ++ ts.map turn))) :
    ∃ (C bs' : List (Option E)) (ts' : List (Option E × Option E)),
      C.Perm (List.replicate (C.length - (A ++ B).length) none ++ (A ++ B)) ∧
      (∀ p ∈ ts', proper p) ∧ tab w ts' ≤ tab w ts ∧
      Real (C :: (P ++ bs'.map bend ++ ts'.map turn)) :=
  Surgery.move ⟨split, double, contract⟩ w g A B P bs ts quiet light prop h

#print axioms move
end
end Kuratowski.Rotation.Painted
