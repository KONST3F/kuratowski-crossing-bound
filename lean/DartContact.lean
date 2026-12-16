
import DartInterior
import BoundaryEmitter

/-! Convex-room incidence at actual boundary contacts. The strict-left
support and its weak version on the boundary show that a line that really
cuts an open cell can have at most two distinct stored contacts, independent
of a face-count or rotation assumption. -/
namespace Kuratowski.DartContact
open AffineSubdivision BoundaryEmitter RoomSignGeometry DartSignRun DartInterior ParabolaCut

theorem affine_three_contact (m c a b d t : ℝ)
    (h₁ : a<b) (h₂ : b<d) (ha : 0≤m*a+c) (hb : m*b+c=0) (hd : 0≤m*d+c)
    (ht : 0<m*t+c) : False := by
  obtain (hm | hm | hm) := lt_trichotomy m 0
  · have H := mul_lt_mul_of_neg_left h₂ hm
    linarith
  · simp [hm] at hb ht
    linarith
  · have H := mul_lt_mul_of_pos_left h₁ hm
    linarith

theorem determinant_parameter {H : ℝ} (p : Chord H) (e : Segment Plane) (t : ℝ) :
    det (e.finish-e.start) (p.point t-e.start) =
      det (e.finish-e.start) (1,p.left+p.right) * t +
        det (e.finish-e.start) ((0,-p.left*p.right)-e.start) := by
  simp only [det,Chord.point,Prod.fst_sub,Prod.snd_sub]
  ring

/-- An interior sample at any parameter gives a positive strict support test.
A candidate middle contact with a supporting edge cannot have two distinct
weak contacts of the same cut line around it. -/
theorem no_three_left_contacts {H : ℝ} (p : Chord H) (e : Segment Plane)
    (a b c t : ℝ) (hab : a<b) (hbc : b<c)
    (ha : 0≤det (e.finish-e.start) (p.point a-e.start))
    (hb : det (e.finish-e.start) (p.point b-e.start)=0)
    (hc : 0≤det (e.finish-e.start) (p.point c-e.start))
    (ht : leftOf e (p.point t)) : False := by
  unfold leftOf at ht
  simp only [determinant_parameter] at ha hb hc ht
  exact affine_three_contact _ _ _ _ _ _ hab hbc ha hb hc ht

theorem reserve_supported_by_old_edge {D : Type}
    (g : AffineScalar Plane) (physical : D→Segment Plane) (w : List D)
    {d : D} {x : Plane} (hm : Atom.reserve d x∈emitBoundary g physical w) :
    d∈w ∧ det ((physical d).finish-(physical d).start) (x-(physical d).start)=0 := by
  obtain ⟨d',hd',hx⟩ := List.mem_flatMap.mp hm
  let e := physical d'
  change Atom.reserve d x ∈ emit g d' e at hx
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h] at hx
    have H : d=d' ∧ x=e.at (root g e) := by simpa using hx
    obtain ⟨rfl,rfl⟩ := H
    exact ⟨hd',by
      simp only [det,Segment.at,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,e]
      ring⟩
  · rw [emit,ite_eq_right h] at hx
    by_cases hz : g.value e.start=0
    · rw [ite_eq_left hz] at hx
      have H : d=d' ∧ x=e.start := by simpa using hx
      obtain ⟨rfl,rfl⟩ := H
      exact ⟨hd',by simp [e,det]⟩
    · rw [ite_eq_right hz] at hx
      contradiction

/-- At most two line contacts in a cut cell, derived from actual emitted
reserve markers, physical supports, and a single inside sample. -/
theorem at_most_two_emitted_parameters {D : Type} {H : ℝ} (p : Chord H)
    (physical : D→Segment Plane) (w : List D) (params : List ℝ)
    (hSort : params.Pairwise (· < ·)) (sample : ℝ)
    (hMark : ∀ t∈params, ∃ d, Atom.reserve d (p.point t)∈emitBoundary p.line physical w)
    (weakSupport : ∀ d∈w, ∀ t∈params, 0≤det ((physical d).finish-(physical d).start)
      (p.point t-(physical d).start))
    (strictSupport : ∀ d∈w, leftOf (physical d) (p.point sample)) :
    params.length ≤ 2 := by
  cases params with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil => exact Nat.le_succ 1
    | cons b tail =>
      cases tail with
      | nil => exact Nat.le_refl 2
      | cons c rem =>
        have ⟨ha,hRest⟩ := List.pairwise_cons.mp hSort
        have hab := ha b List.mem_cons_self
        have hbc := (List.pairwise_cons.mp hRest).1 c List.mem_cons_self
        obtain ⟨d,hd⟩ := hMark b (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hdw,hb⟩ := reserve_supported_by_old_edge _ _ _ hd
        exact (no_three_left_contacts p (physical d) a b c sample hab hbc
          (weakSupport d hdw a List.mem_cons_self) hb
          (weakSupport d hdw c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (strictSupport d hdw)).elim

end Kuratowski.DartContact

#print axioms Kuratowski.DartContact.at_most_two_emitted_parameters
