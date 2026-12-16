
import ConvexPorts
import ConvexRoomPL
import ArcConcatenate

/-! Local inverse planarization. Two opposite port pairs in an isolated
convex cell can be retained as actual crossing diagonals, with their
four exterior tails joined at the correct ports. -/
namespace Kuratowski.PL.CrossingReplacement
open ConvexPorts
noncomputable section

/-- All contact with the middle arc is confined to the indicated port;
the two outer tails of a single route are disjoint. -/
structure IsolatedChain (cell : Plane→Prop) (L M R : Arc) where
  left_join : L.point oneT=M.point zeroT
  right_join : M.point oneT=R.point zeroT
  center_injective : Function.Injective M.point
  center_inside : ∀ t, cell (M.point t)
  left_outside : ∀ t, t≠oneT → ¬cell (L.point t)
  right_outside : ∀ t, t≠zeroT → ¬cell (R.point t)
  tails_disjoint : ∀ s t, L.point s≠R.point t

namespace IsolatedChain
variable {cell : Plane→Prop} {L M R : Arc} (H : IsolatedChain cell L M R)
include H

theorem left_only : Arc.OnlyJoin L M := by
  intro s t h
  have hs : s=oneT := by
    by_contra hn
    exact H.left_outside s hn (h.symm ▸ H.center_inside t)
  subst s
  exact ⟨rfl,H.center_injective (h.symm.trans H.left_join)⟩

theorem right_only : Arc.OnlyJoin M R := by
  intro s t h
  have ht : t=zeroT := by
    by_contra hn
    exact H.right_outside t hn (h ▸ H.center_inside s)
  subst t
  exact ⟨H.center_injective (h.trans H.right_join.symm),rfl⟩

def leftConcat : Arc := Arc.concatSeparated L M H.left_join H.left_only

theorem leftConcat_join : H.leftConcat.point oneT=R.point zeroT := by
  change (Arc.concatSeparated L M H.left_join H.left_only).point oneT=_
  rw [Arc.concatSeparated_last,H.right_join]

theorem leftConcat_only : Arc.OnlyJoin H.leftConcat R := by
  intro s t h
  obtain ⟨u,hu⟩|⟨u,hu⟩ :=
    (Arc.concatSeparated_trace L M H.left_join H.left_only (R.point t)).mp ⟨s,h⟩
  · exact (H.tails_disjoint u t hu).elim
  · obtain ⟨hu₁,ht⟩ := H.right_only u t hu
    subst u
    have he : H.leftConcat.point s=H.leftConcat.point oneT :=
      h.trans (hu.symm.trans (Arc.concatSeparated_last L M H.left_join H.left_only).symm)
    exact ⟨Arc.gluedPoint_injective L M H.left_join H.left_only he,ht⟩

def attach : Arc := Arc.concatSeparated H.leftConcat R H.leftConcat_join H.leftConcat_only

theorem attach_zero : H.attach.point zeroT=L.point zeroT := by
  unfold attach
  rw [Arc.concatSeparated_first]
  exact Arc.concatSeparated_first L M H.left_join H.left_only

theorem attach_one : H.attach.point oneT=R.point oneT := by
  unfold attach
  rw [Arc.concatSeparated_last]

theorem attach_interior (X : Plane) :
    H.attach.interiorContains X ↔
      L.interiorContains X ∨ X=M.point zeroT ∨ M.interiorContains X ∨
      X=M.point oneT ∨ R.interiorContains X := by
  unfold attach
  rw [Arc.concatSeparated_interior]
  have he : H.leftConcat.point oneT=M.point oneT := Arc.concatSeparated_last L M H.left_join H.left_only
  have hi : H.leftConcat.interiorContains X ↔ L.interiorContains X ∨ X=L.point oneT ∨ M.interiorContains X :=
    Arc.concatSeparated_interior L M H.left_join H.left_only X
  rw [hi,he,H.left_join]
  tauto

theorem attach_proper_left (D : Arc) (X : Plane) :
    H.attach.ProperBetween D X ↔ L.ProperBetween D X ∨ M.ProperBetween D X ∨ R.ProperBetween D X := by
  unfold attach
  rw [Arc.concatSeparated_properBetween]
  have h : H.leftConcat.ProperBetween D X ↔ L.ProperBetween D X ∨ M.ProperBetween D X :=
    Arc.concatSeparated_properBetween L M D H.left_join H.left_only X
  rw [h]
  tauto

theorem attach_proper_right (D : Arc) (X : Plane) :
    D.ProperBetween H.attach X ↔ D.ProperBetween L X ∨ D.ProperBetween M X ∨ D.ProperBetween R X := by
  unfold attach
  rw [Arc.properBetween_concatSeparated]
  have h : D.ProperBetween H.leftConcat X ↔ D.ProperBetween L X ∨ D.ProperBetween M X :=
    Arc.properBetween_concatSeparated D L M H.left_join H.left_only X
  rw [h]
  tauto

theorem left_interior_outside {X : Plane} (h : L.interiorContains X) : ¬cell X := by
  obtain ⟨t,_,ht,rfl⟩ := h
  exact H.left_outside t (ne_of_lt ht)

theorem right_interior_outside {X : Plane} (h : R.interiorContains X) : ¬cell X := by
  obtain ⟨t,ht,_,rfl⟩ := h
  exact H.right_outside t (ne_of_gt ht)

theorem middle_interior_inside {X : Plane} (h : M.interiorContains X) : cell X := by
  obtain ⟨t,_,_,rfl⟩ := h
  exact H.center_inside t

end IsolatedChain

def firstCenter (P : Ports ℝ) : Arc := affineArc P.a P.c P.six_distinct.2.1

def secondCenter (P : Ports ℝ) : Arc := affineArc P.b P.d P.six_distinct.2.2.2.2.1

@[simp] theorem firstCenter_start (P : Ports ℝ) : (firstCenter P).point zeroT=P.a :=
  affineArc_first _ _ P.six_distinct.2.1

@[simp] theorem firstCenter_end (P : Ports ℝ) : (firstCenter P).point oneT=P.c :=
  affineArc_last _ _ P.six_distinct.2.1

@[simp] theorem secondCenter_start (P : Ports ℝ) : (secondCenter P).point zeroT=P.b :=
  affineArc_first _ _ P.six_distinct.2.2.2.2.1

@[simp] theorem secondCenter_end (P : Ports ℝ) : (secondCenter P).point oneT=P.d :=
  affineArc_last _ _ P.six_distinct.2.2.2.2.1

theorem firstCenter_misses_opposite (P : Ports ℝ) (t : UnitInterval) :
    (firstCenter P).point t≠P.b ∧ (firstCenter P).point t≠P.d := P.first_misses_other_ports t.val

theorem secondCenter_misses_opposite (P : Ports ℝ) (t : UnitInterval) :
    (secondCenter P).point t≠P.a ∧ (secondCenter P).point t≠P.c := P.second_misses_other_ports t.val

theorem affineArc_interior_eq_open (p q : Plane) (hpq : p≠q) (X : Plane) :
    (affineArc p q hpq).interiorContains X ↔ ConvexRoom.OpenSegment p q X :=
  (show (affineArc p q hpq).interiorContains X ↔
      (affineArc p q hpq).onOpenSegment (affineArc p q hpq).firstPiece X from Iff.rfl).trans
    (affineArc_open p q hpq X)

theorem centers_meet_iff (P : Ports ℝ) (X : Plane) :
    (firstCenter P).interiorContains X ∧ (secondCenter P).interiorContains X ↔ X=P.intersection := by
  unfold firstCenter secondCenter
  rw [affineArc_interior_eq_open,affineArc_interior_eq_open]
  exact ⟨fun h=>P.unique_intersection h.1 h.2,by rintro rfl; exact ⟨P.proper_intersection.1,P.proper_intersection.2.1⟩⟩

theorem centers_proper_iff (P : Ports ℝ) (X : Plane) :
    (firstCenter P).ProperBetween (secondCenter P) X ↔ X=P.intersection := by
  constructor
  · rintro ⟨i,j,hi,hj,_⟩
    exact (centers_meet_iff P X).mp
      ⟨Arc.onOpenPiece_isInterior _ _ _ hi,Arc.onOpenPiece_isInterior _ _ _ hj⟩
  · rintro rfl
    refine ⟨(firstCenter P).firstPiece,(secondCenter P).firstPiece,
      (affineArc_open _ _ P.six_distinct.2.1 _).mpr P.proper_intersection.1,
      (affineArc_open _ _ P.six_distinct.2.2.2.2.1 _).mpr P.proper_intersection.2.1,?_⟩
    unfold firstCenter secondCenter
    rw [affineArc_dir,affineArc_dir]
    exact P.proper_intersection.2.2


/-- A closed/isolated cell is only used through its convexity and ports.
Exterior tails must avoid this whole set except at their assigned port. -/
structure IsolatedCell (P : Ports ℝ) where
  inside : Plane→Prop
  convex : ∀ {p q : Plane}, (u : UnitInterval) → inside p → inside q → inside (affine u.val p q)
  a_in : inside P.a
  b_in : inside P.b
  c_in : inside P.c
  d_in : inside P.d

structure ExteriorTails {P : Ports ℝ} (C : IsolatedCell P) where
  la : Arc
  ra : Arc
  lb : Arc
  rb : Arc
  la_port : la.point oneT=P.a
  ra_port : ra.point zeroT=P.c
  lb_port : lb.point oneT=P.b
  rb_port : rb.point zeroT=P.d
  la_outside : ∀ t, t≠oneT → ¬C.inside (la.point t)
  ra_outside : ∀ t, t≠zeroT → ¬C.inside (ra.point t)
  lb_outside : ∀ t, t≠oneT → ¬C.inside (lb.point t)
  rb_outside : ∀ t, t≠zeroT → ¬C.inside (rb.point t)
  a_tails_disjoint : ∀ s t, la.point s≠ra.point t
  b_tails_disjoint : ∀ s t, lb.point s≠rb.point t

namespace ExteriorTails
variable {P : Ports ℝ} {C : IsolatedCell P} (T : ExteriorTails C)

theorem firstChain : IsolatedChain C.inside T.la (firstCenter P) T.ra where
  left_join := T.la_port.trans (firstCenter_start P).symm
  right_join := (firstCenter_end P).trans T.ra_port.symm
  center_injective := fun _ _ h=>Subtype.ext (affine_parameter_injective P.six_distinct.2.1 h)
  center_inside := fun t=>C.convex t C.a_in C.c_in
  left_outside := T.la_outside
  right_outside := T.ra_outside
  tails_disjoint := T.a_tails_disjoint

theorem secondChain : IsolatedChain C.inside T.lb (secondCenter P) T.rb where
  left_join := T.lb_port.trans (secondCenter_start P).symm
  right_join := (secondCenter_end P).trans T.rb_port.symm
  center_injective := fun _ _ h=>Subtype.ext (affine_parameter_injective P.six_distinct.2.2.2.2.1 h)
  center_inside := fun t=>C.convex t C.b_in C.d_in
  left_outside := T.lb_outside
  right_outside := T.rb_outside
  tails_disjoint := T.b_tails_disjoint

def first : Arc := T.firstChain.attach
def second : Arc := T.secondChain.attach

def FirstTails (X : Plane) : Prop := T.la.interiorContains X ∨ T.ra.interiorContains X
def SecondTails (X : Plane) : Prop := T.lb.interiorContains X ∨ T.rb.interiorContains X

def TailProper (X : Plane) : Prop :=
  T.la.ProperBetween T.lb X ∨ T.la.ProperBetween T.rb X ∨
    T.ra.ProperBetween T.lb X ∨ T.ra.ProperBetween T.rb X

theorem first_interior (X : Plane) :
    T.first.interiorContains X ↔ T.FirstTails X ∨ (firstCenter P).interiorContains X ∨ X=P.a ∨ X=P.c := by
  unfold first FirstTails
  rw [T.firstChain.attach_interior,firstCenter_start,firstCenter_end]
  tauto

theorem second_interior (X : Plane) :
    T.second.interiorContains X ↔ T.SecondTails X ∨ (secondCenter P).interiorContains X ∨ X=P.b ∨ X=P.d := by
  unfold second SecondTails
  rw [T.secondChain.attach_interior,secondCenter_start,secondCenter_end]
  tauto

theorem first_tail_outside {X : Plane} (h : T.FirstTails X) : ¬ C.inside X := by
  rcases h with h|h
  · exact T.firstChain.left_interior_outside h
  · exact T.firstChain.right_interior_outside h

theorem second_tail_outside {X : Plane} (h : T.SecondTails X) : ¬ C.inside X := by
  rcases h with h|h
  · exact T.secondChain.left_interior_outside h
  · exact T.secondChain.right_interior_outside h

private theorem chain_misses_port {cell : Plane→Prop} {L M R : Arc}
    (H : IsolatedChain cell L M R) (q : Plane)
    (hq : cell q) (hM : ∀ t, M.point t≠q) : ¬ H.attach.interiorContains q := by
  intro hi
  rcases (H.attach_interior q).mp hi with h|h|h|h|h
  · exact H.left_interior_outside h hq
  · exact hM zeroT h.symm
  · obtain ⟨t,_,_,he⟩ := h
    exact hM t he
  · exact hM oneT h.symm
  · exact H.right_interior_outside h hq

/-- All four fixed ports are checked against the opposite reconstructed
arc; in particular inserting them as interior joint points is harmless. -/
theorem four_ports_avoid_opposite :
    ¬ T.second.interiorContains P.a ∧ ¬ T.first.interiorContains P.b ∧
      ¬ T.second.interiorContains P.c ∧ ¬ T.first.interiorContains P.d :=
  ⟨chain_misses_port T.secondChain P.a C.a_in (fun t=>(secondCenter_misses_opposite P t).1),
   chain_misses_port T.firstChain P.b C.b_in (fun t=>(firstCenter_misses_opposite P t).1),
   chain_misses_port T.secondChain P.c C.c_in (fun t=>(secondCenter_misses_opposite P t).2),
   chain_misses_port T.firstChain P.d C.d_in (fun t=>(firstCenter_misses_opposite P t).2)⟩

/-- The two genuine PL arcs have exactly the desired local intersection
plus their old exterior geometric meetings, with no affected-port meeting. -/
theorem replaced_meetings (X : Plane) :
    (T.first.interiorContains X ∧ T.second.interiorContains X) ↔
      X=P.intersection ∨ (T.FirstTails X ∧ T.SecondTails X) := by
  constructor
  · rintro ⟨hA,hB⟩
    rcases (T.first_interior X).mp hA with ha|ha|rfl|rfl
    · rcases (T.second_interior X).mp hB with hb|hb|rfl|rfl
      · exact Or.inr ⟨ha,hb⟩
      · exact (T.first_tail_outside ha (T.secondChain.middle_interior_inside hb)).elim
      · exact (T.four_ports_avoid_opposite.2.1 hA).elim
      · exact (T.four_ports_avoid_opposite.2.2.2 hA).elim
    · rcases (T.second_interior X).mp hB with hb|hb|rfl|rfl
      · exact (T.second_tail_outside hb (T.firstChain.middle_interior_inside ha)).elim
      · exact Or.inl ((centers_meet_iff P X).mp ⟨ha,hb⟩)
      · exact (T.four_ports_avoid_opposite.2.1 hA).elim
      · exact (T.four_ports_avoid_opposite.2.2.2 hA).elim
    · exact (T.four_ports_avoid_opposite.1 hB).elim
    · exact (T.four_ports_avoid_opposite.2.2.1 hB).elim
  · rintro (hc|⟨ha,hb⟩)
    · obtain ⟨hm₁,hm₂⟩ := (centers_meet_iff P X).mpr hc
      exact ⟨(T.first_interior X).mpr (Or.inr (Or.inl hm₁)),
        (T.second_interior X).mpr (Or.inr (Or.inl hm₂))⟩
    · exact ⟨(T.first_interior X).mpr (Or.inl ha),(T.second_interior X).mpr (Or.inl hb)⟩

private theorem proper_implies_interiors {A B : Arc} {X : Plane} (h : A.ProperBetween B X) :
    A.interiorContains X ∧ B.interiorContains X := by
  obtain ⟨i,j,hA,hB,_⟩ := h
  exact ⟨Arc.onOpenPiece_isInterior _ _ _ hA,Arc.onOpenPiece_isInterior _ _ _ hB⟩

/-- Proper-event completeness is exact, not an upper bound: a single
new transverse center point plus the untouched outside events. -/
theorem replaced_proper_events (X : Plane) :
    T.first.ProperBetween T.second X ↔ X=P.intersection ∨ T.TailProper X := by
  have n₁ : ¬ (firstCenter P).ProperBetween T.lb X := fun h =>
    T.second_tail_outside (Or.inl (proper_implies_interiors h).2)
      (T.firstChain.middle_interior_inside (proper_implies_interiors h).1)
  have n₂ : ¬ (firstCenter P).ProperBetween T.rb X := fun h =>
    T.second_tail_outside (Or.inr (proper_implies_interiors h).2)
      (T.firstChain.middle_interior_inside (proper_implies_interiors h).1)
  have n₃ : ¬ T.la.ProperBetween (secondCenter P) X := fun h =>
    T.first_tail_outside (Or.inl (proper_implies_interiors h).1)
      (T.secondChain.middle_interior_inside (proper_implies_interiors h).2)
  have n₄ : ¬ T.ra.ProperBetween (secondCenter P) X := fun h =>
    T.first_tail_outside (Or.inr (proper_implies_interiors h).1)
      (T.secondChain.middle_interior_inside (proper_implies_interiors h).2)
  unfold first second TailProper
  rw [T.firstChain.attach_proper_left,T.secondChain.attach_proper_right,
      T.secondChain.attach_proper_right,T.secondChain.attach_proper_right]
  simp only [n₁,n₂,n₃,n₄,centers_proper_iff,false_or,or_false]
  tauto

theorem unique_event_inside_cell {X : Plane} (hX : C.inside X) :
    T.first.ProperBetween T.second X ↔ X=P.intersection := by
  rw [T.replaced_proper_events]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · rcases h with h|h|h|h
      · exact (T.first_tail_outside (Or.inl (proper_implies_interiors h).1) hX).elim
      · exact (T.first_tail_outside (Or.inl (proper_implies_interiors h).1) hX).elim
      · exact (T.first_tail_outside (Or.inr (proper_implies_interiors h).1) hX).elim
      · exact (T.first_tail_outside (Or.inr (proper_implies_interiors h).1) hX).elim
  · exact Or.inl

theorem center_event_inside : C.inside P.intersection :=
  C.convex ⟨P.firstParameter,⟨P.firstParameter_between.1.le,P.firstParameter_between.2.le⟩⟩
     C.a_in C.c_in

theorem exactly_one_new_proper_event :
    ∃! X, C.inside X ∧ T.first.ProperBetween T.second X := by
  refine ⟨P.intersection,⟨center_event_inside (C:=C),(T.replaced_proper_events _).mpr (Or.inl rfl)⟩,?_⟩
  rintro X ⟨hCell,hCross⟩
  exact (T.unique_event_inside_cell hCell).mp hCross

end ExteriorTails

end
end Kuratowski.PL.CrossingReplacement
