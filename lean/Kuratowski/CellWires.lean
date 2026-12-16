import Kuratowski.CellStars
import ArcConcatenate

/-! Actual two-spoke tree wires and below/above/below residual wires. The
endpoint orientation is by increasing retained slot; no loop is claimed. -/
namespace Kuratowski.BoundaryCodes.Matching.Placed

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} {M : Matching n} (C : M.Placed)

def foldPoint (_C : M.Placed) (p : Plane) : Plane := reflect (chain (hullSize n)) p
def vertex (i : Fin n) : Plane := C.foldPoint (C.center i)
def portFold (i : Fin n) : Plane := C.foldPoint (M.terminal i)

theorem vertex_eq_iff (i j : Fin n) : C.vertex i=C.vertex j ↔ M.sign i=M.sign j :=
  ⟨fun h => (C.centers_eq_iff _ _).mp (reflect_injective _ h),
    fun h => congrArg C.foldPoint (C.coherent _ _ h)⟩

theorem live_port_fixed {i : Fin n} (h : M.mate i=i) : C.portFold i=port i := by
  unfold portFold foldPoint
  rw [M.terminal_live h]
  exact (reflect_fixed_iff _ _).mpr (live_on_chain i)

@[simp] theorem outwardFolded_start (i : Fin n) :
    (C.outwardFolded i).point zeroT=C.vertex i := by
  rw [C.outwardFolded_point]
  simp [zeroT,affine,vertex,foldPoint]

@[simp] theorem outwardFolded_end (i : Fin n) :
    (C.outwardFolded i).point oneT=C.portFold i := by
  rw [C.outwardFolded_point]
  simp [oneT,affine,portFold,foldPoint]

@[simp] theorem inwardFolded_start (i : Fin n) :
    (C.inwardFolded i).point zeroT=C.portFold i := by
  rw [C.inwardFolded_point]
  simp [zeroT,affine,portFold,foldPoint]

@[simp] theorem inwardFolded_end (i : Fin n) :
    (C.inwardFolded i).point oneT=C.vertex i := by
  rw [C.inwardFolded_point]
  simp [oneT,affine,vertex,foldPoint]

theorem outwardFolded_strict (i : Fin n) {t : UnitInterval} (ht : t≠oneT) :
    let p := (C.outwardFolded i).point t
    p.2 < chain (hullSize n) p.1 := by
  have H : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
  rw [C.outwardFolded_point]
  exact C.folded_strict_below i t.property.1 H

theorem inwardFolded_strict (i : Fin n) {t : UnitInterval} (ht : t≠zeroT) :
    let p := (C.inwardFolded i).point t
    p.2 < chain (hullSize n) p.1 := by
  have H : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  rw [C.inwardFolded_point]
  exact C.folded_strict_below i (sub_nonneg.mpr t.property.2) (by linarith only [H])

theorem outwardFolded_nonstrict (i : Fin n) (t : UnitInterval) :
    let p := (C.outwardFolded i).point t
    p.2 ≤ chain (hullSize n) p.1 := by
  by_cases ht : t=oneT
  · rw [ht,C.outwardFolded_end]; exact folded_terminal_below (M:=M) i
  · exact (C.outwardFolded_strict _ ht).le

theorem inwardFolded_nonstrict (i : Fin n) (t : UnitInterval) :
    let p := (C.inwardFolded i).point t
    p.2 ≤ chain (hullSize n) p.1 := by
  by_cases ht : t=zeroT
  · rw [ht,C.inwardFolded_start]; exact folded_terminal_below (M:=M) i
  · exact (C.inwardFolded_strict _ ht).le

theorem folded_spokes_meet {i j : Fin n} (hne : i≠j) {s t : ℝ}
    (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1)
    (h : C.foldPoint (affine s (C.center i) (M.terminal i)) =
      C.foldPoint (affine t (C.center j) (M.terminal j))) :
    (M.sign i=M.sign j ∧ s=0 ∧ t=0) ∨ (M.mate i=j ∧ s=1 ∧ t=1) :=
  C.affine_meet hne hs hs' ht ht' (reflect_injective _ h)

theorem folded_spoke_no_vertex (i j : Fin n) {s : ℝ} (hs : 0<s) (hs' : s≤1) :
    C.foldPoint (affine s (C.center i) (M.terminal i)) ≠ C.vertex j := by
  intro h
  have h0 : affine (0:ℝ) (C.center j) (M.terminal j)=C.center j := by simp [affine]
  have H := h.trans (congrArg C.foldPoint h0.symm)
  by_cases he : i=j
  · subst j
    have H' := affine_parameter_injective (C.center_not_terminal i i) (reflect_injective _ H)
    exact hs.ne' H'
  · rcases C.folded_spokes_meet he hs.le hs' (by norm_num) (by norm_num) H with (h|h)
    · exact hs.ne' h.2.1
    · norm_num at h

theorem tree_join (p : M.Chord) :
    (C.outwardFolded p.val).point oneT=(C.inwardFolded (M.mate p.val)).point zeroT := by
  simp only [C.outwardFolded_end,C.inwardFolded_start,portFold,M.terminal_small,M.terminal_large]

theorem tree_only (p : M.Chord) : (C.outwardFolded p.val).OnlyJoin (C.inwardFolded (M.mate p.val)) := by
  intro s t h
  rw [C.outwardFolded_point,C.inwardFolded_point] at h
  have H := C.folded_spokes_meet (ne_of_lt p.property) s.property.1 s.property.2
    (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1) h
  rcases H with (H|H)
  · have K := congrFun H.1 p
    have Z := M.marker_own_codes p
    rw [Z.1,Z.2] at K
    exact (Bool.noConfusion K)
  · exact ⟨Subtype.ext H.2.1,Subtype.ext (by change t.val=0; linarith only [H.2.2])⟩

def treeArc (p : M.Chord) : Arc :=
  Arc.concatSeparated _ _ (C.tree_join p) (C.tree_only p)

@[simp] theorem treeArc_start (p : M.Chord) : (C.treeArc p).point zeroT=C.vertex p.val := by
  simp [treeArc]
@[simp] theorem treeArc_end (p : M.Chord) : (C.treeArc p).point oneT=C.vertex (M.mate p.val) := by
  simp [treeArc]

theorem treeArc_trace (p : M.Chord) (X : Plane) :
    (∃ t, (C.treeArc p).point t=X) ↔
      (∃ s, (C.outwardFolded p.val).point s=X) ∨ (∃ t, (C.inwardFolded (M.mate p.val)).point t=X) :=
  Arc.concatSeparated_trace _ _ (C.tree_join p) (C.tree_only p) X

theorem treeArc_interior (p : M.Chord) (X : Plane) :
    (C.treeArc p).interiorContains X ↔
      (C.outwardFolded p.val).interiorContains X ∨
      X=C.foldPoint (M.joinPort p) ∨
      (C.inwardFolded (M.mate p.val)).interiorContains X := by
  unfold treeArc
  rw [Arc.concatSeparated_interior,C.outwardFolded_end,portFold,M.terminal_small]

theorem treeArc_whole_below (p : M.Chord) (t : UnitInterval) :
    let x := (C.treeArc p).point t
    x.2<chain (hullSize n) x.1 := by
  rcases (C.treeArc_trace p _).mp ⟨t,rfl⟩ with (⟨u,h⟩|⟨u,h⟩)
  · by_cases hu : u=oneT
    · rw [hu,C.outwardFolded_end,portFold,M.terminal_small] at h
      rw [← h]
      exact (reflect_strict_below_iff _ _).mpr (M.joinPort_in_hull p).2.2.1
    · rw [← h]
      exact C.outwardFolded_strict _ hu
  · by_cases hu : u=zeroT
    · rw [hu,C.inwardFolded_start,portFold,M.terminal_large] at h
      rw [← h]
      exact (reflect_strict_below_iff _ _).mpr (M.joinPort_in_hull p).2.2.1
    · rw [← h]
      exact C.inwardFolded_strict _ hu

variable {i j : Fin n}

def cap (h : i<j) : Arc := affineArc (port i) (port j) (fun he => (ne_of_lt h) (port_inj he))

@[simp] theorem cap_start (h : i<j) : (cap h).point zeroT=port i :=
  affineArc_first ..
@[simp] theorem cap_end (h : i<j) : (cap h).point oneT=port j :=
  affineArc_last ..

theorem cap_strict (h : i<j) {t : UnitInterval} (h0 : t≠zeroT) (h1 : t≠oneT) :
    let X := (cap h).point t
    chain (hullSize n) X.1 < X.2 := by
  change chain (hullSize n) (affine t (port i) (port j)).1 <
    (affine t (port i) (port j)).2
  exact residual_chord_above (dummy_between h) (port_interior_indices j).2.le
    (lt_of_le_of_ne t.property.1 (fun e => h0 (Subtype.ext e.symm)))
    (lt_of_le_of_ne t.property.2 (fun e => h1 (Subtype.ext e)))

theorem cap_nonstrict (h : i<j) (t : UnitInterval) :
    let X := (cap h).point t
    chain (hullSize n) X.1 ≤ X.2 := by
  by_cases h0 : t=zeroT
  · rw [h0,cap_start]; exact (live_on_chain i).ge
  · by_cases h1 : t=oneT
    · rw [h1,cap_end]; exact (live_on_chain j).ge
    · exact (cap_strict h h0 h1).le

theorem cap_parameter_inj (h : i<j) : Function.Injective (cap h).point :=
  fun _ _ e => Subtype.ext (affine_parameter_injective
    (fun he => (ne_of_lt h) (port_inj he)) e)

theorem cap_left_join (h : i<j) (hi : M.mate i=i) :
    (C.outwardFolded i).point oneT=(cap h).point zeroT := by
  rw [C.outwardFolded_end,cap_start,C.live_port_fixed hi]

theorem cap_right_join (h : i<j) (hj : M.mate j=j) :
    (cap h).point oneT=(C.inwardFolded j).point zeroT := by
  rw [C.inwardFolded_start,cap_end,C.live_port_fixed hj]

theorem cap_left_only (h : i<j) (hi : M.mate i=i) :
    (C.outwardFolded i).OnlyJoin (cap h) := by
  intro s t hc
  have hs : s=oneT := by
    by_contra hn
    have H := C.outwardFolded_strict i hn
    dsimp only at H
    rw [hc] at H
    exact not_lt_of_ge (cap_nonstrict h t) H
  refine ⟨hs,cap_parameter_inj h ?_⟩
  exact hc.symm.trans (hs.symm ▸ C.cap_left_join h hi)

theorem cap_right_only (h : i<j) (hj : M.mate j=j) :
    (cap h).OnlyJoin (C.inwardFolded j) := by
  intro s t hc
  have ht : t=zeroT := by
    by_contra hn
    have H := C.inwardFolded_strict j hn
    dsimp only at H
    rw [← hc] at H
    exact not_lt_of_ge (cap_nonstrict h s) H
  refine ⟨cap_parameter_inj h ?_,ht⟩
  exact hc.trans (ht.symm ▸ (C.cap_right_join h hj).symm)

theorem distinct_live_spokes_disjoint (h : i≠j) (hi : M.mate i=i) (hs : M.sign i≠M.sign j)
    (s t : UnitInterval) :
    (C.outwardFolded i).point s ≠ (C.inwardFolded j).point t := by
  intro hc
  rw [C.outwardFolded_point,C.inwardFolded_point] at hc
  rcases C.folded_spokes_meet h s.property.1 s.property.2
      (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1) hc with (H|H)
  · exact hs H.1
  · exact h (hi.symm.trans H.1)

def residualLeft (h : i<j) (hi : M.mate i=i) : Arc :=
  Arc.concatSeparated _ _ (C.cap_left_join h hi) (C.cap_left_only h hi)

@[simp] theorem residualLeft_last (h : i<j) (hi : M.mate i=i) :
    (C.residualLeft h hi).point oneT=(cap h).point oneT := by
  unfold residualLeft
  exact Arc.concatSeparated_last ..

theorem residualLeft_right_join (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j) :
    (C.residualLeft h hi).point oneT=(C.inwardFolded j).point zeroT :=
  (C.residualLeft_last h hi).trans (C.cap_right_join h hj)

theorem residualLeft_right_only (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : (C.residualLeft h hi).OnlyJoin (C.inwardFolded j) := by
  intro s t hc
  rcases (Arc.concatSeparated_trace _ _ (C.cap_left_join h hi) (C.cap_left_only h hi) _).mp
      ⟨s,hc⟩ with (⟨r,hr⟩|⟨r,hr⟩)
  · exact (C.distinct_live_spokes_disjoint (ne_of_lt h) hi hs r t hr).elim
  · obtain ⟨rfl,ht⟩ := C.cap_right_only h hj r t hr
    refine ⟨?_,ht⟩
    have H := (ht ▸ hc).trans (C.residualLeft_right_join h hi hj).symm
    exact Arc.gluedPoint_injective _ _ (C.cap_left_join h hi) (C.cap_left_only h hi) H

def residualArc (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : Arc :=
  Arc.concatSeparated _ _ (C.residualLeft_right_join h hi hj) (C.residualLeft_right_only h hi hj hs)

@[simp] theorem residualArc_start (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : (C.residualArc h hi hj hs).point zeroT=C.vertex i := by
  simp [residualArc,residualLeft]

@[simp] theorem residualArc_end (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) : (C.residualArc h hi hj hs).point oneT=C.vertex j := by
  simp [residualArc]

theorem residualArc_interior (h : i<j) (hi : M.mate i=i) (hj : M.mate j=j)
    (hs : M.sign i≠M.sign j) (X : Plane) :
    (C.residualArc h hi hj hs).interiorContains X ↔
      (C.outwardFolded i).interiorContains X ∨ X=port i ∨ (cap h).interiorContains X ∨
      X=port j ∨ (C.inwardFolded j).interiorContains X := by
  unfold residualArc
  rw [Arc.concatSeparated_interior,C.residualLeft_last,cap_end]
  unfold residualLeft
  rw [Arc.concatSeparated_interior,C.outwardFolded_end,C.live_port_fixed hi]
  tauto

end
end Kuratowski.BoundaryCodes.Matching.Placed

#print axioms Kuratowski.BoundaryCodes.Matching.Placed.treeArc
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.treeArc_whole_below
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.residualArc
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.residualArc_interior

