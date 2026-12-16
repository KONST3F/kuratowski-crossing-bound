
import RoomSweep
import RoomSignGeometry

/-! Connect strict affine sign cells and the ordered line trace to the
concrete finite cut ledger. The open chord must parameterize the proposed
cut line *inside the room*, and the old crossing parameters must be distinct.
There is no face-size or rotation-count input. -/
namespace Kuratowski.RoomCut

open RoomEuler RoomSweep RoomSignGeometry

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I] [DecidableEq I]

structure Geometry (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  room : Set E
  roomOpen : IsOpen room
  roomConvex : Convex ℝ room
  oldLine : I → AffineScalar E
  newLine : AffineScalar E
  transversal : E
  transversalPos : 0 < newLine.linear transversal
  origin : E
  along : E
  lo : ℝ
  hi : ℝ
  proper : lo < hi
  outsideZeroAtLo : ∀ i, (oldLine i).linear along * lo + (oldLine i).value origin ≠ 0
  through : ∀ t, lo<t → t<hi → origin + t • along ∈ room ∧
    newLine.value (origin+t • along)=0
  fullChord : ∀ x ∈ room, newLine.value x=0 →
    ∃ t, lo<t ∧ t<hi ∧ x = origin+t • along

noncomputable def Geometry.root (d : Geometry E I) (i : I) : ℝ :=
  -(d.oldLine i).value d.origin/(d.oldLine i).linear d.along

def Geometry.event (d : Geometry E I) (i : I) : Prop :=
  (d.oldLine i).linear d.along ≠ 0 ∧ d.lo<d.root i ∧ d.root i<d.hi

noncomputable def Geometry.signAt (d : Geometry E I) (t : ℝ) (i : I) : Bool :=
  decide (0 < (d.oldLine i).linear d.along * t + (d.oldLine i).value d.origin)

omit [Finite I] [DecidableEq I] in
theorem Geometry.zero_iff_inside_root (d : Geometry E I) (i : I) {t : ℝ}
    (hl : d.lo<t) (ht : t<d.hi) :
    (d.oldLine i).value (d.origin+t • d.along)=0 ↔ (d.event i ∧ t=d.root i) := by
  let a := (d.oldLine i).linear d.along
  let b := (d.oldLine i).value d.origin
  have H := (d.oldLine i).step d.origin d.along t
  by_cases ha : a = 0
  · have H0 : b ≠ 0 := by
      intro h
      exact d.outsideZeroAtLo i (by change a*d.lo+b=0; simp [ha,h])
    have H' : (d.oldLine i).value (d.origin+t • d.along) = b := by
      rw [H]
      change b + t*a=b
      simp [ha]
    simp [H',H0,Geometry.event,show (d.oldLine i).linear d.along=0 from ha]
  · have hR : d.root i*a = -b := div_mul_cancel₀ _ ha
    rw [H]
    change b+t*a=0 ↔ (a≠0 ∧ d.lo<d.root i ∧ d.root i<d.hi) ∧ t=d.root i
    constructor
    · intro he
      have hh : (t-d.root i)*a=0 := by nlinarith
      have hz := (mul_eq_zero.mp hh).resolve_right ha
      have eq : t = d.root i := sub_eq_zero.mp hz
      exact ⟨⟨ha,eq ▸ hl,eq ▸ ht⟩,eq⟩
    · rintro ⟨_,rfl⟩
      linarith

theorem side_false_iff (g : AffineScalar E) (x : E) :
    x ∈ side g false ↔ g.value x < 0 := Iff.rfl

theorem side_true_iff (g : AffineScalar E) (x : E) :
    x ∈ side g true ↔ 0 < g.value x := Iff.rfl

omit [Finite I] [DecidableEq I] in
theorem Geometry.signAt_criterion (d : Geometry E I) (t : ℝ) (s : I → Bool)
    (hRoom : d.origin+t • d.along ∈ d.room)
    (hne : ∀ i, (d.oldLine i).value (d.origin+t • d.along) ≠ 0) :
    d.origin+t • d.along ∈ cell d.room d.oldLine s ↔ d.signAt t=s := by
  rw [cell,Set.mem_inter_iff]
  simp only [hRoom,true_and,Set.mem_iInter]
  rw [funext_iff]
  constructor
  · intro h i
    have H := h i
    have K := (d.oldLine i).step d.origin d.along t
    cases e : s i with
    | false =>
      rw [e,side_false_iff] at H
      simp only [Geometry.signAt,decide_eq_false_iff_not]
      linarith
    | true =>
      rw [e,side_true_iff] at H
      simp only [Geometry.signAt,decide_eq_true_eq]
      linarith
  · intro h i
    have H := h i
    have K := (d.oldLine i).step d.origin d.along t
    cases e : s i with
    | false =>
      apply (side_false_iff _ _).mpr
      simp only [Geometry.signAt,e,decide_eq_false_iff_not] at H
      have ne := hne i
      rcases lt_or_gt_of_ne ne with (hl | hg)
      · exact hl
      · exact (H (by linarith)).elim
    | true =>
      apply (side_true_iff _ _).mpr
      simp only [Geometry.signAt,e,decide_eq_true_eq] at H
      linarith

omit [Finite I] in
theorem Geometry.signAt_matches (d : Geometry E I) (t : ℝ)
    (hl : d.lo<t) (ht : t<d.hi) (crossed : List I) (hN : crossed.Nodup)
    (hEvents : ∀ i, i ∈ crossed ↔ d.event i)
    (hne : ∀ i ∈ crossed, t ≠ d.root i) :
    d.signAt t = stateAt (d.signAt d.lo) d.root crossed t := by
  funext i
  rw [stateAt_slot _ _ _ _ hN]
  let a := (d.oldLine i).linear d.along
  let b := (d.oldLine i).value d.origin
  change decide (0<a*t+b) = if i∈crossed ∧ d.root i<t
    then !(decide (0<a*d.lo+b)) else decide (0<a*d.lo+b)
  by_cases ha : a=0
  · have hn : i∉crossed := fun hm => (hEvents i).mp hm |>.1 ha
    simp [ha,hn]
  · have Hneq : a*t+b ≠ 0 := by
      intro he
      have K := (d.oldLine i).step d.origin d.along t
      have hr : (d.oldLine i).value (d.origin+t • d.along)=0 := by
        rw [K]
        change b+t*a=0
        linarith
      obtain ⟨he,hz⟩ := (d.zero_iff_inside_root i hl ht).mp hr
      exact hne _ ((hEvents _).mpr he) hz
    have H := affine_sign_flip a b d.lo t hl (d.outsideZeroAtLo i) Hneq ha
    change decide (0<a*t+b) = _ at H
    rw [H]
    have hC : (d.lo < -b/a ∧ -b/a < t) ↔ (i ∈ crossed ∧ d.root i<t) := by
      change d.lo<d.root i ∧ d.root i<t ↔ i∈crossed ∧ d.root i<t
      rw [hEvents,Geometry.event]
      change d.lo<d.root i ∧ d.root i<t ↔ (a≠0 ∧ d.lo<d.root i ∧ d.root i<d.hi) ∧ d.root i<t
      constructor
      · intro he
        exact ⟨⟨ha,he.1,lt_trans he.2 ht⟩,he.2⟩
      · rintro ⟨⟨_,he,_⟩,he'⟩
        exact ⟨he,he'⟩
    simp [hC]

omit [Finite I] in
theorem Geometry.open_chord_iff_trace (d : Geometry E I)
    (crossed : List I) (hN : crossed.Nodup) (hEvents : ∀ i, i∈crossed ↔ d.event i)
    (hOrder : crossed.Pairwise (fun i j => d.root i < d.root j)) (s : I → Bool) :
    (∃ x ∈ cell d.room d.oldLine s, d.newLine.value x=0) ↔
      s ∈ trace (d.signAt d.lo) crossed := by
  have hInside (i : I) (hm : i ∈ crossed) : d.lo<d.root i ∧ d.root i<d.hi :=
    ((hEvents i).mp hm).2
  rw [sweep_iff _ _ _ _ _ d.proper hInside hOrder]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨t,hl,hr,rfl⟩ := d.fullChord x hx.1 hz
    have Hnz (i : I) : (d.oldLine i).value (d.origin+t • d.along) ≠ 0 := by
      intro h
      have hi := Set.mem_iInter.mp hx.2 i
      cases hS : s i
      · rw [hS,side_false_iff] at hi
        linarith
      · rw [hS,side_true_iff] at hi
        linarith
    have hne (i : I) (hi : i ∈ crossed) : t ≠ d.root i := fun he =>
      Hnz i ((d.zero_iff_inside_root i hl hr).mpr ⟨(hEvents i).mp hi,he⟩)
    exact ⟨t,hl,hr,hne,(d.signAt_matches t hl hr crossed hN hEvents hne).symm.trans
      ((d.signAt_criterion t s hx.1 Hnz).mp hx)⟩
  · rintro ⟨t,hl,hr,hne,hMatch⟩
    have Hnz (i : I) : (d.oldLine i).value (d.origin+t • d.along) ≠ 0 :=
      fun h => let H := (d.zero_iff_inside_root i hl hr).mp h
        hne i ((hEvents i).mpr H.1) H.2
    have hX := d.through t hl hr
    exact ⟨_,(d.signAt_criterion t s hX.1 Hnz).mpr
      ((d.signAt_matches t hl hr crossed hN hEvents hne).trans hMatch),hX.2⟩

noncomputable def Geometry.cut (d : Geometry E I)
    (old : List (I → Bool)) (hOld : old.Nodup)
    (hCells : ∀ s, s∈old ↔ (cell d.room d.oldLine s).Nonempty)
    (crossed : List I) (hN : crossed.Nodup) (hEvents : ∀ i, i∈crossed ↔ d.event i)
    (hOrder : crossed.Pairwise (fun i j => d.root i < d.root j)) : Cut I := by
  classical
  refine ⟨old,hOld,d.signAt d.lo,crossed,hN,
    (fun s => decide (∃ x∈cell d.room d.oldLine s, d.newLine.value x<0)),
    (fun s => decide (∃ x∈cell d.room d.oldLine s, 0<d.newLine.value x)),
    ?_,?_⟩
  · intro s hs
    obtain ⟨x,hx⟩ := (hCells s).mp hs
    simpa only [decide_eq_true_eq] using
      exists_one_side _ (cell_open d.room d.roomOpen d.oldLine s) hx d.newLine d.transversalPos
  · intro s
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [cell_cut_criterion d.room d.roomOpen d.roomConvex d.oldLine s d.newLine d.transversalPos]
    rw [← d.open_chord_iff_trace crossed hN hEvents hOrder]
    exact ⟨And.right,fun h => ⟨(hCells s).mpr (by obtain ⟨x,hx,_⟩ := h; exact ⟨x,hx⟩),h⟩⟩

theorem Geometry.actual_face_increase (d : Geometry E I)
    (old : List (I → Bool)) (hOld : old.Nodup)
    (hCells : ∀ s, s∈old ↔ (cell d.room d.oldLine s).Nonempty)
    (crossed : List I) (hN : crossed.Nodup) (hEvents : ∀ i, i∈crossed ↔ d.event i)
    (hOrder : crossed.Pairwise (fun i j => d.root i < d.root j)) :
    let cut := d.cut old hOld hCells crossed hN hEvents hOrder
    (refined cut.front cut.back cut.old).length = old.length+crossed.length+1 :=
  (d.cut old hOld hCells crossed hN hEvents hOrder).refined_count

end Kuratowski.RoomCut
#print axioms Kuratowski.RoomCut.Geometry.actual_face_increase
