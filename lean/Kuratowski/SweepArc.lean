import Kuratowski.SweepParity

/-! The segment identity telescopes over all pieces of a pair of arcs.
It is enough to assume that the full images of those two arcs are disjoint. -/
namespace Kuratowski.PL.Sweep
open Classical
open scoped BigOperators
noncomputable section

def node (A : Arc) (i : Fin (A.pieces+1)) : Plane := A.point (A.knot i)

theorem node_sum (A : Arc) (f : Plane → Bit) :
    (∑ i : Fin A.pieces, (f (node A i.castSucc) + f (node A i.succ))) =
    f (A.point zeroT) + f (A.point oneT) := by
  have H := BinaryCycles.sum_path_endpoints twice (fun i => f (node A i))
  simpa only [node,A.first,A.last] using H

theorem on_segment (A : Arc) (i : Fin A.pieces) {p : Plane}
    (h : On (node A i.castSucc) (node A i.succ) p) : ∃ t, A.point t = p := by
  obtain ⟨r,hr,hr',rfl⟩ := h
  let a := A.knot i.castSucc
  let b := A.knot i.succ
  have hab : (a : ℝ) < (b : ℝ) := A.ordered Fin.castSucc_lt_succ
  have hlo : (a:ℝ) ≤ a+r*((b:ℝ)-a) := le_add_of_nonneg_right (mul_nonneg hr (sub_nonneg.mpr hab.le))
  have hhi : (a:ℝ)+r*((b:ℝ)-a) ≤ (b:ℝ) := by
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab.le) hr']
  let t : UnitInterval := ⟨(a:ℝ)+r*((b:ℝ)-a),a.property.1.trans hlo,hhi.trans b.property.2⟩
  have hq : ((t:ℝ)-(a:ℝ))/((b:ℝ)-a) = r := by
    apply (div_eq_iff (sub_pos.mpr hab).ne').mpr
    change (a:ℝ)+r*((b:ℝ)-a)-a = _
    ring
  refine ⟨t,?_⟩
  rw [A.segment_affine i t hlo hhi]
  change affine (((t:ℝ)-(a:ℝ))/((b:ℝ)-a)) (A.point a) (A.point b) = _
  rw [hq]
  rfl

def rayArc (A : Arc) (p : Plane) : Bit :=
  ∑ i : Fin A.pieces, ray (node A i.castSucc) (node A i.succ) p

def projection (a b c d : Plane) : Bit :=
  spanBit a b c + spanBit a b d

def rayGrid (A B : Arc) (i : Fin A.pieces) (j : Fin B.pieces) : Bit :=
  ray (node A i.castSucc) (node A i.succ) (node B j.castSucc) +
  ray (node A i.castSucc) (node A i.succ) (node B j.succ)

theorem rayGrid_sum (A B : Arc) :
    (∑ i, ∑ j, rayGrid A B i j) = rayArc A (B.point zeroT) + rayArc A (B.point oneT) := by
  unfold rayArc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    node_sum B (ray (node A i.castSucc) (node A i.succ))

theorem span_sum (A : Arc) (p : Plane) :
    (∑ i : Fin A.pieces, spanBit (node A i.castSucc) (node A i.succ) p) =
      spanBit (A.point zeroT) (A.point oneT) p :=
  node_sum A (fun x => ltBit x p)

/-- A disjoint pair satisfies a mod-two equation involving only the four
extreme points and the values of the endpoint-ray functions. -/
theorem disjoint_arcs_parity (A B : Arc) (h : ∀ t u, A.point t ≠ B.point u) :
    (rayArc A (B.point zeroT) + rayArc A (B.point oneT)) +
    (rayArc B (A.point zeroT) + rayArc B (A.point oneT)) =
    projection (A.point zeroT) (A.point oneT) (B.point zeroT) (B.point oneT) := by
  rw [← rayGrid_sum A B, ← rayGrid_sum B A, Finset.sum_comm (f := rayGrid B A),
      ← Finset.sum_add_distrib]
  unfold projection
  rw [← span_sum A, ← span_sum A, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← node_sum B (spanBit (node A i.castSucc) (node A i.succ)),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply disjoint_segments_parity
  intro p hp hq
  obtain ⟨t,ht⟩ := on_segment A i hp
  obtain ⟨u,hu⟩ := on_segment B j hq
  exact h t u (ht.trans hu.symm)

end
end Kuratowski.PL.Sweep
