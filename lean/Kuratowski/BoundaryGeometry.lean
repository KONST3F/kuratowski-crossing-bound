import Kuratowski.BoundaryCodes
import Kuratowski.CellSplit

/-! Exact bridge from abstract boundary gap signs to parabolic drawing
ports. Real ports use even indices starting at 2; the preceding gap's
test point is the odd knot. The two extreme knots are never real ports. -/
namespace Kuratowski.BoundaryCodes.Matching
open Kuratowski.PL
open Kuratowski.PL.FoldCells
open BoundaryCodes
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

def portIndex (i : Fin n) : ℕ := 2*(i.val+1)
def gapIndex (i : Fin n) : ℕ := 2*i.val+1
def hullSize (n : ℕ) : ℕ := 2*n+2

def port (i : Fin n) : Plane := Spokes.parabola (portIndex i)
def gap (i : Fin n) : Plane := Spokes.parabola (gapIndex i)

def cut (p : M.Chord) : Cut := separator (port p.val) (port (M.mate p.val))

def sign (i : Fin n) (p : M.Chord) : Bool := if M.Inside i p then false else true

private theorem port_order {i j : Fin n} (h : i<j) :
    (portIndex i:ℝ)<(portIndex j:ℝ) := by
  have H : portIndex i<portIndex j := by
    change i.val<j.val at h
    unfold portIndex
    omega
  exact_mod_cast H

theorem port_interior_indices (i : Fin n) :
    0<portIndex i ∧ portIndex i<hullSize n := by
  have hi := i.isLt
  unfold portIndex hullSize
  omega

theorem dummy_between {i j : Fin n} (h : i<j) :
    portIndex i+2  ≤  portIndex j := by
  change i.val<j.val at h
  unfold portIndex
  omega

theorem gap_satisfies_code (i : Fin n) : OpenCell M.cut (M.sign i) (gap i) := by
  intro p
  let a := p.val
  let b := M.mate p.val
  have hab : (portIndex a:ℝ)<portIndex b := port_order p.property
  by_cases h : M.Inside i p
  · have H0 : portIndex a<gapIndex i := by
      have hh : a.val < i.val := h.1
      unfold portIndex gapIndex
      omega
    have H1 : gapIndex i<portIndex b := by
      have hh : i.val  ≤  b.val := h.2
      unfold portIndex gapIndex
      omega
    simp only [sign,h,ite_true,cut,Cut.side,Bool.false_eq_true,ite_false,gap,port]
    exact neg_pos.mpr (separator_inside (by exact_mod_cast H0) (by exact_mod_cast H1))
  · have hh : i  ≤  a ∨ b < i := by
      change ¬ (a.val < i.val ∧ i.val  ≤  b.val) at h
      change i.val  ≤  a.val ∨ b.val < i.val
      omega
    have hs : (gapIndex i:ℝ)<portIndex a ∨ (portIndex b:ℝ)<gapIndex i := by
      rcases hh with hh|hh
      · apply Or.inl
        have hN : gapIndex i<portIndex a := by
          change i.val  ≤  a.val at hh
          unfold gapIndex portIndex
          omega
        exact_mod_cast hN
      · apply Or.inr
        have hN : portIndex b<gapIndex i := by
          change b.val < i.val at hh
          unfold gapIndex portIndex
          omega
        exact_mod_cast hN
    simp only [sign,h,ite_false,cut,Cut.side,ite_true,gap,port]
    exact separator_outside hab hs

theorem port_sign_of_not_ends (i : Fin n) (p : M.Chord) (h0 : i≠p.val) (h1 : i≠M.mate p.val) :
    0 < (M.cut p).side (M.sign i p) (port i) := by
  have hab := port_order p.property
  by_cases hs : M.Inside i p
  · have H0 : p.val < i := hs.1
    have H1 : i < M.mate p.val := lt_of_le_of_ne hs.2 h1
    simp only [sign,hs,ite_true,cut,Cut.side,Bool.false_eq_true,ite_false,port]
    exact neg_pos.mpr (separator_inside (port_order H0) (port_order H1))
  · have hh : i < p.val ∨ M.mate p.val < i := by
      have H0 : i.val≠p.val.val := fun H => h0 (Fin.ext H)
      change ¬(p.val.val < i.val ∧ i.val  ≤  (M.mate p.val).val) at hs
      change i.val < p.val.val ∨ (M.mate p.val).val < i.val
      omega
    simp only [sign,hs,ite_false,cut,Cut.side,ite_true,port]
    exact separator_outside hab (hh.imp port_order port_order)

theorem live_port_satisfies_code {i : Fin n} (hlive : M.mate i=i) :
    OpenCell M.cut (M.sign i) (port i) := by
  intro p
  have h0 : i≠p.val := by
    intro he
    have H := p.property
    rw [← he,hlive] at H
    exact (lt_irrefl _) H
  have h1 : i≠M.mate p.val := by
    intro he
    have H := congrArg M.mate he
    rw [hlive,M.twice] at H
    exact h0 H
  exact M.port_sign_of_not_ends i p h0 h1

theorem signs_equal_other_marker (p q : M.Chord) (hn : p≠q) :
    M.sign p.val q=M.sign (M.mate p.val) q := by
  have h0 : p.val≠q.val := fun H => hn (Subtype.ext H)
  have h1 : p.val≠M.mate q.val := by
    intro H
    have H' := congrArg M.mate H
    rw [M.twice] at H'
    have hq := q.property
    rw [← H',M.twice] at hq
    exact (lt_asymm p.property) hq
  have hg := M.strict_invariance_at_other_markers q h0 h1
  have h2 : M.mate p.val≠M.mate q.val := fun H => h0 (M.twice.injective H)
  have H : M.Inside p.val q ↔ M.Inside (M.mate p.val) q := by
    constructor
    · intro h
      have h' := hg.mp ⟨h.1,lt_of_le_of_ne h.2 h1⟩
      exact ⟨h'.1,h'.2.le⟩
    · intro h
      have h' := hg.mpr ⟨h.1,lt_of_le_of_ne h.2 h2⟩
      exact ⟨h'.1,h'.2.le⟩
  simp only [sign,H]

def joinPort (p : M.Chord) : Plane := affine (1/2) (port p.val) (port (M.mate p.val))

theorem joinPort_on_separator (p : M.Chord) : (M.cut p).eval (M.joinPort p)=0 := by
  unfold cut joinPort
  rw [separator_eval]
  unfold det displacement affine
  dsimp only
  ring

theorem joinPort_strict_other_cuts (p q : M.Chord) (hn : p≠q) :
    0 < (M.cut q).side (M.sign p.val q) (M.joinPort p) := by
  have h0 : p.val≠q.val := fun h => hn (Subtype.ext h)
  have h1 : p.val≠M.mate q.val := by
    intro h
    have h' := congrArg M.mate h
    rw [M.twice] at h'
    have hq := q.property
    rw [← h',M.twice] at hq
    exact (lt_asymm p.property) hq
  have h2 : M.mate p.val≠q.val := fun h => h1 ((M.twice _).symm.trans (congrArg M.mate h))
  have h3 : M.mate p.val≠M.mate q.val := fun h => h0 (M.twice.injective h)
  have ha := M.port_sign_of_not_ends p.val q h0 h1
  have hb := M.port_sign_of_not_ends (M.mate p.val) q h2 h3
  rw [← M.signs_equal_other_marker p q hn] at hb
  exact midpoint_same_sign ha hb

/-- Each tree edge's join position belongs to the closure of both
incident sign cells and is strict on all its other separators. -/
theorem joinPort_both_cells (p : M.Chord) :
    ClosedCell M.cut (M.sign p.val) (M.joinPort p) ∧
      ClosedCell M.cut (M.sign (M.mate p.val)) (M.joinPort p) := by
  constructor
  · intro q
    by_cases h : p=q
    · subst q
      simp [Cut.side,M.joinPort_on_separator]
    · exact (M.joinPort_strict_other_cuts p q h).le
  · intro q
    by_cases h : p=q
    · subst q
      simp [Cut.side,M.joinPort_on_separator]
    · rw [← M.signs_equal_other_marker p q h]
      exact (M.joinPort_strict_other_cuts p q h).le

theorem marker_own_codes (p : M.Chord) :
    M.sign p.val p=true ∧ M.sign (M.mate p.val) p=false := by
  have h := M.marker_sides p
  simp only [sign,h.1,h.2.2.1,ite_true,ite_false,and_self]

end
end Kuratowski.BoundaryCodes.Matching

