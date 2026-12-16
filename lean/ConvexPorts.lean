
import ConvexRoom
import Mathlib.Tactic.FieldSimp

/-! Four consecutive ports of a strict convex cell, with diagonal pairs
(a,c) and (b,d). Their real/rational crossing is Cramer's rule. -/
namespace Kuratowski.ConvexPorts
open ConvexRoom
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def orientation (a b c : Point R) : R := det (displacement a b) (displacement a c)

structure Ports (R : Type*) [Field R] [LinearOrder R] where
  a : Point R
  b : Point R
  c : Point R
  d : Point R
  abc : 0<orientation a b c
  abd : 0<orientation a b d
  acd : 0<orientation a c d
  bcd : 0<orientation b c d

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem orientation_flip (a b c : Point R) : orientation a c b = -orientation a b c := by
  unfold orientation det
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem orientation_cycle (a b c : Point R) : orientation b c a = orientation a b c := by
  unfold orientation det displacement
  ring

omit [IsStrictOrderedRing R] in
theorem orientation_distinct {a b c : Point R} (h : 0<orientation a b c) :
    a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · intro he
    subst b
    simp [orientation,det,displacement] at h
  constructor
  · intro he
    subst c
    simp [orientation,det,displacement] at h
  · intro he
    subst c
    rw [show orientation a b b = 0 by unfold orientation det; ring] at h
    exact (lt_irrefl _) h

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem diagonal_incidence (a b : Point R) (u : R) : orientation a b (affine u a b)=0 := by
  unfold orientation det displacement affine
  ring

namespace Ports
variable (P : Ports R)

omit [IsStrictOrderedRing R] in
theorem six_distinct : P.a≠P.b ∧ P.a≠P.c ∧ P.a≠P.d ∧ P.b≠P.c ∧ P.b≠P.d ∧ P.c≠P.d :=
  ⟨(orientation_distinct P.abc).1,(orientation_distinct P.abc).2.1,
   (orientation_distinct P.abd).2.1,(orientation_distinct P.abc).2.2,
   (orientation_distinct P.abd).2.2,(orientation_distinct P.acd).2.2⟩

def delta : R := det (displacement P.a P.c) (displacement P.b P.d)

omit [IsStrictOrderedRing R] in
theorem delta_first : P.delta = orientation P.a P.b P.d + orientation P.b P.c P.d := by
  unfold delta orientation det displacement
  ring

omit [IsStrictOrderedRing R] in
theorem delta_second : P.delta = orientation P.a P.b P.c + orientation P.a P.c P.d := by
  unfold delta orientation det displacement
  ring

theorem delta_pos : 0<P.delta := by
  rw [P.delta_first]
  exact add_pos P.abd P.bcd

def firstParameter : R := orientation P.a P.b P.d/P.delta

def secondParameter : R := orientation P.a P.b P.c/P.delta

theorem firstParameter_between : 0<P.firstParameter ∧ P.firstParameter<1 := by
  refine ⟨div_pos P.abd P.delta_pos,(div_lt_one P.delta_pos).mpr ?_⟩
  rw [P.delta_first]
  linarith only [P.bcd]

theorem secondParameter_between : 0<P.secondParameter ∧ P.secondParameter<1 := by
  refine ⟨div_pos P.abc P.delta_pos,(div_lt_one P.delta_pos).mpr ?_⟩
  rw [P.delta_second]
  linarith only [P.acd]

def intersection : Point R := affine P.firstParameter P.a P.c

theorem intersection_eq_second : P.intersection=affine P.secondParameter P.b P.d := by
  have hn := ne_of_gt P.delta_pos
  apply Prod.ext
  · change (1-P.firstParameter)*P.a.1+P.firstParameter*P.c.1 =
      (1-P.secondParameter)*P.b.1+P.secondParameter*P.d.1
    unfold firstParameter secondParameter
    field_simp [hn]
    unfold delta orientation det displacement
    ring
  · change (1-P.firstParameter)*P.a.2+P.firstParameter*P.c.2 =
      (1-P.secondParameter)*P.b.2+P.secondParameter*P.d.2
    unfold firstParameter secondParameter
    field_simp [hn]
    unfold delta orientation det displacement
    ring

theorem proper_intersection : ProperAt P.a P.c P.b P.d P.intersection :=
  ⟨⟨P.firstParameter,P.firstParameter_between.1,P.firstParameter_between.2,rfl⟩,
   ⟨P.secondParameter,P.secondParameter_between.1,P.secondParameter_between.2,P.intersection_eq_second⟩,
   ne_of_gt P.delta_pos⟩

theorem unique_intersection {X : Point R}
    (h₁ : OpenSegment P.a P.c X) (h₂ : OpenSegment P.b P.d X) :
    X=P.intersection := by
  obtain ⟨u,_,_,hu⟩ := h₁
  obtain ⟨v,_,_,hv⟩ := h₂
  have he := hu.symm.trans hv
  have hD := congrArg (fun z => det (displacement P.a z) (displacement P.b P.d)) he
  have huD : det (displacement P.a (affine u P.a P.c)) (displacement P.b P.d) = u*P.delta := by
    unfold affine delta det displacement
    ring
  have hvD : det (displacement P.a (affine v P.b P.d)) (displacement P.b P.d) =
      orientation P.a P.b P.d := by
    unfold affine orientation det displacement
    ring
  change det (displacement P.a (affine u P.a P.c)) (displacement P.b P.d) =
    det (displacement P.a (affine v P.b P.d)) (displacement P.b P.d) at hD
  rw [huD,hvD] at hD
  have hU : u=P.firstParameter := (eq_div_iff (ne_of_gt P.delta_pos)).mpr hD
  exact hu.trans (congrArg (fun k => affine k P.a P.c) hU)

omit [IsStrictOrderedRing R] in
theorem first_misses_other_ports (u : R) :
    affine u P.a P.c≠P.b ∧ affine u P.a P.c≠P.d := by
  constructor
  · intro h
    have hh := diagonal_incidence P.a P.c u
    rw [h,orientation_flip] at hh
    exact (ne_of_gt P.abc) (neg_eq_zero.mp hh)
  · intro h
    have hh := diagonal_incidence P.a P.c u
    rw [h] at hh
    exact (ne_of_gt P.acd) hh

omit [IsStrictOrderedRing R] in
theorem second_misses_other_ports (u : R) :
    affine u P.b P.d≠P.a ∧ affine u P.b P.d≠P.c := by
  constructor
  · intro h
    have hh := diagonal_incidence P.b P.d u
    rw [h,orientation_cycle P.a P.b P.d] at hh
    exact (ne_of_gt P.abd) hh
  · intro h
    have hh := diagonal_incidence P.b P.d u
    rw [h,orientation_flip] at hh
    exact (ne_of_gt P.bcd) (neg_eq_zero.mp hh)

end Ports
end Kuratowski.ConvexPorts
