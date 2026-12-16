import Kuratowski.CellCenters
import Kuratowski.FoldProper
import ConvexRoomPL

/-! Geometric realization of the owner cells by actual embedded stars, in
the parabolic polygon before and after the piecewise-linear fold. -/
namespace Kuratowski.BoundaryCodes.Matching

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

def pairAt (i : Fin n) (h : M.mate i ≠ i) : M.Chord :=
  if hi : i<M.mate i then ⟨i,hi⟩
  else ⟨M.mate i,by
    rw [M.twice]
    exact lt_of_le_of_ne (le_of_not_gt hi) h⟩

theorem pairAt_end (i : Fin n) (h : M.mate i ≠ i) :
    i=(M.pairAt i h).val ∨ i=M.mate (M.pairAt i h).val := by
  unfold pairAt
  split
  · exact Or.inl rfl
  · apply Or.inr
    exact (M.twice i).symm

theorem pairAt_small (p : M.Chord) :
    M.pairAt p.val (ne_of_gt p.property)=p := by
  simp [pairAt,p.property]

theorem pairAt_large (p : M.Chord) :
    M.pairAt (M.mate p.val) (by intro h; exact (ne_of_lt p.property) ((M.twice p.val).symm.trans h))=p := by
  unfold pairAt
  split
  next h =>
    have h' : M.mate p.val < p.val := calc
      M.mate p.val < M.mate (M.mate p.val) := h
      _ = p.val := M.twice _
    exact (lt_asymm p.property h').elim
  next _ =>
    apply Subtype.ext
    exact M.twice p.val

def terminal (i : Fin n) : Plane :=
  if h : M.mate i=i then port i else M.joinPort (M.pairAt i h)

theorem terminal_live {i : Fin n} (h : M.mate i=i) : M.terminal i=port i := by
  rw [terminal,dite_eq_left h]

theorem terminal_small (p : M.Chord) : M.terminal p.val=M.joinPort p := by
  rw [terminal,dite_eq_right (ne_of_gt p.property),M.pairAt_small]

theorem terminal_large (p : M.Chord) : M.terminal (M.mate p.val)=M.joinPort p := by
  rw [terminal,dite_eq_right (show M.mate (M.mate p.val)≠M.mate p.val from
    (M.twice p.val).symm ▸ (ne_of_lt p.property)),M.pairAt_large]

theorem joinPort_in_hull (p : M.Chord) :
    HullInterior (hullSize n) (M.joinPort p) := by
  exact hull_chord (port_interior_indices p.val).1 (dummy_between p.property)
    (port_interior_indices (M.mate p.val)).2 (by norm_num) (by norm_num)

theorem live_on_chain (i : Fin n) : (port i).2=chain (hullSize n) (port i).1 :=
  (chain_at (by unfold hullSize; omega) (port_interior_indices i).2.le).symm

theorem port_inj : Function.Injective (port (n:=n)) := by
  intro i j h
  have H := congrArg Prod.fst h
  change (portIndex i:ℝ) = (portIndex j:ℝ) at H
  have H' : portIndex i = portIndex j := by exact_mod_cast H
  apply Fin.ext
  unfold portIndex at H'
  omega

theorem joinPort_inj : Function.Injective M.joinPort := by
  intro p q h
  by_contra hn
  have H := M.joinPort_strict_other_cuts p q hn
  rw [h] at H
  simp [Cut.side,M.joinPort_on_separator] at H

theorem terminal_sign (i : Fin n) : ClosedCell M.cut (M.sign i) (M.terminal i) := by
  by_cases h : M.mate i=i
  · rw [M.terminal_live h]
    exact fun p => (M.live_port_satisfies_code h p).le
  · rw [terminal,dite_eq_right h]
    obtain (hI|hI) := M.pairAt_end i h
    · have hJ := (M.joinPort_both_cells (M.pairAt i h)).1
      rwa [← hI] at hJ
    · have hJ := (M.joinPort_both_cells (M.pairAt i h)).2
      rwa [← hI] at hJ

theorem terminal_hull (i : Fin n) :
    0 < (M.terminal i).1 ∧ (M.terminal i).1 < hullSize n ∧
      chain (hullSize n) (M.terminal i).1 ≤ (M.terminal i).2 ∧
      (M.terminal i).2 < secant 0 (hullSize n) (M.terminal i).1 := by
  by_cases h : M.mate i=i
  · rw [M.terminal_live h]
    have hI := port_interior_indices i
    refine ⟨by change (0:ℝ)<portIndex i; exact_mod_cast hI.1,
      by change (portIndex i:ℝ)<hullSize n; exact_mod_cast hI.2,(live_on_chain i).ge,?_⟩
    have H := chord_below_upper_cap hI.1 hI.2 hI.1 hI.2
      (r:=0) (by norm_num) (by norm_num)
    simpa [affine,port] using H
  · rw [terminal,dite_eq_right h]
    have H := M.joinPort_in_hull (M.pairAt i h)
    exact ⟨H.1,H.2.1,H.2.2.1.le,H.2.2.2⟩

theorem terminal_collision_iff (i j : Fin n) :
    M.terminal i=M.terminal j ↔ i=j ∨ M.mate i=j := by
  constructor
  · intro h
    by_cases hi : M.mate i=i <;> by_cases hj : M.mate j=j
    · rw [M.terminal_live hi,M.terminal_live hj] at h
      exact Or.inl (port_inj h)
    · rw [M.terminal_live hi,terminal,dite_eq_right hj] at h
      have H := (M.joinPort_in_hull (M.pairAt j hj)).2.2.1
      rw [← h,← live_on_chain i] at H
      exact (lt_irrefl _ H).elim
    · rw [M.terminal_live hj,terminal,dite_eq_right hi] at h
      have H := (M.joinPort_in_hull (M.pairAt i hi)).2.2.1
      rw [h,← live_on_chain j] at H
      exact (lt_irrefl _ H).elim
    · rw [terminal,dite_eq_right hi,terminal,dite_eq_right hj] at h
      have he := M.joinPort_inj h
      have Hi := M.pairAt_end i hi
      have Hj := M.pairAt_end j hj
      rw [← he] at Hj
      rcases Hi with (hi'|hi') <;> rcases Hj with (hj'|hj')
      · exact Or.inl (hi'.trans hj'.symm)
      · exact Or.inr ((congrArg M.mate hi').trans hj'.symm)
      · exact Or.inr (by rw [hi',M.twice,← hj'])
      · exact Or.inl (hi'.trans hj'.symm)
  · rintro (rfl|rfl)
    · rfl
    by_cases h : M.mate i=i
    · rw [h]
    · rcases M.pairAt_end i h with (hi|hi)
      · conv_lhs => rw [hi,M.terminal_small]
        conv_rhs => rw [hi,M.terminal_large]
      · conv_lhs => rw [hi,M.terminal_large]
        conv_rhs => rw [hi,M.twice,M.terminal_small]

theorem sign_eq_iff (i j : Fin n) : M.sign i=M.sign j ↔ M.Same i j := by
  constructor
  · intro h p
    have H := congrFun h p
    unfold sign at H
    by_cases hI : M.Inside i p <;> by_cases hJ : M.Inside j p <;> simp_all
  · intro h
    funext p
    by_cases hi : M.Inside i p
    · simp [sign,hi,(h p).mp hi]
    · have hj : ¬M.Inside j p := fun hj => hi ((h p).mpr hj)
      simp [sign,hi,hj]

theorem same_terminal_of_same_sign {i j : Fin n}
    (h : M.sign i=M.sign j) (ht : M.terminal i=M.terminal j) : i=j := by
  rcases (M.terminal_collision_iff i j).mp ht with (he|he)
  · exact he
  · by_contra hn
    have hMate : M.mate i ≠ i := he.trans_ne (Ne.symm hn)
    let p := M.pairAt i hMate
    have hs := M.marker_own_codes p
    have H := congrFun h p
    rcases M.pairAt_end i hMate with (hI|hI)
    · change i=p.val at hI
      rw [← he,hI] at H
      rw [hs.1,hs.2] at H
      exact Bool.noConfusion H
    · change i=M.mate p.val at hI
      rw [← he,hI] at H
      have heq : M.mate (M.mate p.val)=p.val := M.twice _
      rw [heq,hs.1,hs.2] at H
      exact Bool.noConfusion H

private def allPortPairs : Finset (Plane×Plane) :=
  ((Finset.univ : Finset (Fin n × Fin n)).image fun ij => (M.terminal ij.1,M.terminal ij.2)).filter
    fun q => q.1≠q.2

private def wallPair (k : ℕ) : Plane×Plane := ((k,0),(k,1))

private def allTests : Finset (Plane×Plane) :=
  M.allPortPairs ∪ (Finset.range (hullSize n+1)).image wallPair

private theorem allTests_distinct (q : Plane×Plane) (hq : q∈M.allTests) : q.1≠q.2 := by
  rcases Finset.mem_union.mp hq with (hq|hq)
  · exact (Finset.mem_filter.mp hq).2
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
  intro h
  have H := congrArg Prod.snd h
  norm_num [wallPair] at H

structure Placed where
  center : Fin n→Plane
  region : ∀ i, Region (hullSize n) M.cut (M.sign i) (center i)
  coherent : ∀ i j, M.sign i=M.sign j → center i=center j
  generic : ∀ i j k, M.terminal j ≠ M.terminal k →
    det (displacement (center i) (M.terminal j)) (displacement (center i) (M.terminal k)) ≠ 0
  offBreak : ∀ i, OffBreak (hullSize n) (center i)

private def chooseCenter (σ : {s : M.Chord→Bool // ∃ i : Fin n, M.sign i=s}) : Plane :=
  Classical.choose (M.cell_generic_center (Classical.choose σ.property) M.allTests M.allTests_distinct)

private theorem chooseCenter_spec (σ : {s : M.Chord→Bool // ∃ i : Fin n, M.sign i=s}) :
    Region (hullSize n) M.cut σ.val (M.chooseCenter σ) ∧
      ∀ a∈M.allTests, det (displacement (M.chooseCenter σ) a.1) (displacement (M.chooseCenter σ) a.2)≠0 := by
  have H := Classical.choose_spec
    (M.cell_generic_center (Classical.choose σ.property) M.allTests M.allTests_distinct)
  exact ⟨(Classical.choose_spec σ.property) ▸ H.1,H.2⟩

/-- Exactly one generic center per sign code, avoiding all port-pair
lines and all vertical folds. -/
def placed : M.Placed where
  center i := M.chooseCenter ⟨M.sign i,⟨i,rfl⟩⟩
  region i := (M.chooseCenter_spec ⟨M.sign i,⟨i,rfl⟩⟩).1
  coherent i j h := congrArg M.chooseCenter (Subtype.ext h)
  generic i j k h := by
    apply (M.chooseCenter_spec ⟨M.sign i,⟨i,rfl⟩⟩).2 (M.terminal j,M.terminal k)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(j,k),Finset.mem_univ _,rfl⟩,h⟩))
  offBreak i k hk hout := by
    have H := (M.chooseCenter_spec ⟨M.sign i,⟨i,rfl⟩⟩).2 (wallPair k)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)))
    apply H
    unfold det displacement wallPair
    dsimp only
    simp [hout]

namespace Placed
variable {M} (C : M.Placed)

theorem centers_eq_iff (i j : Fin n) : C.center i=C.center j ↔ M.sign i=M.sign j := by
  constructor
  · intro h
    by_contra hne
    have H := (C.region i).2
    rw [h] at H
    exact different_cells_no_open_closed hne H (fun p => ((C.region j).2 p).le)
  · exact C.coherent i j

theorem center_not_terminal (i j : Fin n) : C.center i ≠ M.terminal j := by
  intro h
  by_cases hj : M.mate j=j
  · have H := (C.region i).1.2.2.1
    rw [h,M.terminal_live hj,← live_on_chain j] at H
    exact lt_irrefl _ H
  · have H := (C.region i).2 (M.pairAt j hj)
    rw [h,terminal,dite_eq_right hj] at H
    simp [Cut.side,M.joinPort_on_separator] at H

theorem affine_window (i : Fin n) {r : ℝ} (hr : 0≤r) (hr' : r≤1) :
    0 ≤ (affine r (C.center i) (M.terminal i)).1 ∧
      (affine r (C.center i) (M.terminal i)).1 ≤ hullSize n := by
  have ha := (C.region i).1
  have hb := M.terminal_hull i
  have hlo := add_nonneg (mul_nonneg (sub_nonneg.mpr hr') ha.1.le) (mul_nonneg hr hb.1.le)
  have hhi := add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ha.2.1.le))
    (mul_nonneg hr (sub_nonneg.mpr hb.2.1.le))
  refine ⟨hlo,?_⟩
  unfold affine
  dsimp only
  linarith only [hhi]

theorem region_along_affine (i : Fin n) {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    Region (hullSize n) M.cut (M.sign i) (affine r (C.center i) (M.terminal i)) := by
  have ha := (C.region i).1
  have hb := M.terminal_hull i
  have h1 := sub_pos.mpr hr'
  have hl := add_pos_of_nonneg_of_pos (mul_nonneg hr hb.1.le) (mul_pos h1 ha.1)
  have hhL := mul_pos h1 (sub_pos.mpr ha.2.1)
  have hhR := mul_nonneg hr (sub_nonneg.mpr hb.2.1.le)
  have hCapL := mul_pos h1 (sub_pos.mpr ha.2.2.2)
  have hCapR := mul_nonneg hr (sub_nonneg.mpr hb.2.2.2.le)
  refine ⟨⟨by change 0<(1-r)*(C.center i).1+r*(M.terminal i).1; linarith only [hl],?_,
    affine_strictly_above (by unfold hullSize; omega) ha.1.le ha.2.1.le hb.1.le hb.2.1.le
      ha.2.2.1 hb.2.2.1 hr hr',?_⟩,
    open_star (C.region i).2 (M.terminal_sign i) hr hr'⟩
  · change (1-r)*(C.center i).1+r*(M.terminal i).1 < hullSize n
    linarith only [hhL,hhR]
  · unfold affine secant at *
    dsimp only at *
    linarith only [hCapL,hCapR]

/-- Every meeting between distinct marked spokes is an original shared
vertex or the one allowed shared separator midpoint. -/
theorem affine_meet {i j : Fin n} (hne : i≠j) {s t : ℝ}
    (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1)
    (h : affine s (C.center i) (M.terminal i)=affine t (C.center j) (M.terminal j)) :
    (M.sign i=M.sign j ∧ s=0 ∧ t=0) ∨ (M.mate i=j ∧ s=1 ∧ t=1) := by
  by_cases he : M.sign i=M.sign j
  · left
    refine ⟨he,?_⟩
    rw [← C.coherent _ _ he] at h
    exact TwoStar.same_center_only_center (C.generic _ i j (fun e => hne (M.same_terminal_of_same_sign he e))) h
  · right
    obtain ⟨hS,hT⟩ := different_cell_spokes_meet_only_ports he
      (C.region i).2 (M.terminal_sign i) (C.region j).2 (M.terminal_sign j) hs hs' ht ht' h
    have hEq : M.terminal i = M.terminal j := by simpa [hS,hT,affine] using h
    exact ⟨((M.terminal_collision_iff _ _).mp hEq).resolve_left hne,hS,hT⟩

def outward (i : Fin n) : Arc := affineArc (C.center i) (M.terminal i) (C.center_not_terminal i i)

def inward (i : Fin n) : Arc :=
  affineArc (M.terminal i) (C.center i) (C.center_not_terminal i i).symm

theorem outward_point (i : Fin n) (t : UnitInterval) :
    (C.outward i).point t=affine t (C.center i) (M.terminal i) := rfl

theorem inward_point (i : Fin n) (t : UnitInterval) :
    (C.inward i).point t=affine (1-t) (C.center i) (M.terminal i) := by
  change affine t (M.terminal i) (C.center i) = _
  apply Prod.ext <;> (simp only [affine]; ring)

theorem outward_window (i : Fin n) : WithinWindow (hullSize n) (C.outward i) :=
  fun t => C.affine_window i t.property.1 t.property.2

theorem inward_window (i : Fin n) : WithinWindow (hullSize n) (C.inward i) := by
  intro t
  rw [C.inward_point]
  exact C.affine_window i (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)

private theorem hullSize_pos : 0<hullSize n := by unfold hullSize; omega

def outwardFolded (i : Fin n) : Arc := Fold.arc (C.outward i) (hullSize n) hullSize_pos (C.outward_window i)

def inwardFolded (i : Fin n) : Arc := Fold.arc (C.inward i) (hullSize n) hullSize_pos (C.inward_window i)

theorem outwardFolded_point (i : Fin n) (t : UnitInterval) :
    (C.outwardFolded i).point t =
      reflect (chain (hullSize n)) (affine t (C.center i) (M.terminal i)) := rfl

theorem inwardFolded_point (i : Fin n) (t : UnitInterval) :
    (C.inwardFolded i).point t =
       reflect (chain (hullSize n)) (affine (1-t) (C.center i) (M.terminal i)) :=
  congrArg (reflect (chain (hullSize n))) (C.inward_point i t)

theorem folded_strict_below (i : Fin n) {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    let p := reflect (chain (hullSize n)) (affine r (C.center i) (M.terminal i))
    p.2 < chain (hullSize n) p.1 :=
  (reflect_strict_below_iff _ _).mpr (C.region_along_affine i hr hr').1.2.2.1

theorem folded_terminal_below (i : Fin n) :
    let p := reflect (chain (hullSize n)) (M.terminal i)
    p.2 ≤ chain (hullSize n) p.1 :=
  (reflect_below_iff _ _).mpr (M.terminal_hull i).2.2.1

end Placed
end
end Kuratowski.BoundaryCodes.Matching

#print axioms Kuratowski.BoundaryCodes.Matching.placed
#print axioms Kuratowski.BoundaryCodes.Matching.terminal_collision_iff
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.affine_meet
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.outwardFolded

