import Kuratowski.SweepArc

/-! Any polygonal image of the five vertices and ten joining arcs has a
meeting of two independent edges. The proof does not assume a generic
projection, and never invokes the Kuratowski characterization of planarity. -/
namespace Kuratowski.PL.Sweep
open Classical
noncomputable section

/-- Among the three pairings of four points in a total order, one pairing
interleaves. We need only the parity of that assertion. -/
theorem four_points {a b c d : Plane} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    projection a b c d + projection a c b d + projection a d b c = 1 := by
  unfold projection spanBit
  calc
    _ = (ltBit a c + ltBit a c) + (ltBit a d + ltBit a d) +
        (ltBit a b + ltBit a b) + (ltBit b c + ltBit c b) +
        (ltBit b d + ltBit d b) + (ltBit c d + ltBit d c) := by abel
    _ = 1 := by rw [twice,twice,twice,ltBit_symm hbc,ltBit_symm hbd,ltBit_symm hcd]
                simp only [zero_add,twice]

abbrev Rows := Fin 5 → Fin 5 → Fin 5 → Bit

def row (r : Rows) (a b c d : Fin 5) : Bit := r a b c + r a b d

def pair (r : Rows) (a b c d : Fin 5) : Bit := row r a b c d + row r c d a b

def face (r : Rows) (a b c d : Fin 5) : Bit :=
  pair r a b c d + pair r a c b d + pair r a d b c

theorem row_cancel (r : Rows) (a b c d e : Fin 5) :
    row r a b c d + row r a b c e + row r a b d e = 0 := by
  unfold row
  calc
    _ = (r a b c + r a b c) + (r a b d + r a b d) + (r a b e + r a b e) := by abel
    _ = 0 := by simp only [twice,add_zero]

/- Every incidence of a vertex and an opposite edge occurs twice among
the five four-element subsets. -/
set_option maxHeartbeats 1200000 in
theorem five_faces (r : Rows) :
    face r 0 1 2 3 + face r 0 1 2 4 + face r 0 1 3 4 +
    face r 0 2 3 4 + face r 1 2 3 4 = 0 := by
  unfold face pair
  calc
    _ = (row r 0 1 2 3 + row r 0 1 2 4 + row r 0 1 3 4) +
        (row r 0 2 1 3 + row r 0 2 1 4 + row r 0 2 3 4) +
        (row r 0 3 1 2 + row r 0 3 1 4 + row r 0 3 2 4) +
        (row r 0 4 1 2 + row r 0 4 1 3 + row r 0 4 2 3) +
        (row r 1 2 0 3 + row r 1 2 0 4 + row r 1 2 3 4) +
        (row r 1 3 0 2 + row r 1 3 0 4 + row r 1 3 2 4) +
        (row r 1 4 0 2 + row r 1 4 0 3 + row r 1 4 2 3) +
        (row r 2 3 0 1 + row r 2 3 0 4 + row r 2 3 1 4) +
        (row r 2 4 0 1 + row r 2 4 0 3 + row r 2 4 1 3) +
        (row r 3 4 0 1 + row r 3 4 0 2 + row r 3 4 1 2) := by ac_rfl
    _ = 0 := by simp only [row_cancel,add_zero]

theorem inconsistent (r : Rows)
    (h : ∀ a b c d, a < b → b < c → c < d → face r a b c d = 1) : False := by
  have H := five_faces r
  rw [h 0 1 2 3 (by decide) (by decide) (by decide),
      h 0 1 2 4 (by decide) (by decide) (by decide),
      h 0 1 3 4 (by decide) (by decide) (by decide),
      h 0 2 3 4 (by decide) (by decide) (by decide),
      h 1 2 3 4 (by decide) (by decide) (by decide)] at H
  exact (by decide : ¬ ((1:Bit) + 1 + 1 + 1 + 1 = 0)) H

abbrev Wires := (i j : Fin 5) → i < j → Arc

def independent (a b c d : Fin 5) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def rays (P : Fin 5 ↪ Plane) (A : Wires) : Rows :=
  fun i j v => if h : i < j then rayArc (A i j h) (P v) else 0

/-- The non-planarity conclusion at arc level; edge interiors are not
needed in the assumption. -/
theorem independent_meeting (P : Fin 5 ↪ Plane) (A : Wires)
    (hl : ∀ i j h, (A i j h).point zeroT = P i) (hr : ∀ i j h, (A i j h).point oneT = P j) :
    ∃ a b c d, ∃ (hab : a < b) (hcd : c < d), independent a b c d ∧
      ∃ t u, (A a b hab).point t = (A c d hcd).point u := by
  by_contra! h
  have parity (a b c d : Fin 5) (hab : a < b) (hcd : c < d) (hind : independent a b c d) :
      pair (rays P A) a b c d = projection (P a) (P b) (P c) (P d) := by
    have H := disjoint_arcs_parity (A a b hab) (A c d hcd) (h a b c d hab hcd hind)
    simpa only [pair,row,rays,dite_eq_left hab,dite_eq_left hcd,hl,hr] using H
  apply inconsistent (rays P A)
  intro a b c d hab hbc hcd
  unfold face
  rw [parity a b c d hab hcd (by unfold independent; omega),
      parity a c b d (by omega) (by omega) (by unfold independent; omega),
      parity a d b c (by omega) hbc (by unfold independent; omega)]
  exact four_points (P.injective.ne hbc.ne) (P.injective.ne (hbc.trans hcd).ne)
    (P.injective.ne hcd.ne)

end
end Kuratowski.PL.Sweep
