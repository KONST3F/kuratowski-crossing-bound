import Kuratowski.BoundaryGeometry

/-! Actual generic star centers in the identified open sign cells.
This avoids assuming that an arbitrarily chosen cell center is not
collinear with two boundary ports. -/
namespace Kuratowski.PL.FoldCells
open Kuratowski.PL
open Kuratowski.PL.Fold
open Classical
noncomputable section

/-- A nonempty open set cannot be contained in a nontrivial affine line. -/
theorem exists_off_cut {U : Set Plane} (hU : IsOpen U) {p : Plane} (hp : p∈U)
    (C : Cut) (hC : C.x≠0 ∨ C.y≠0) : ∃ q∈U, C.eval q≠0 := by
  by_cases hh : C.eval p=0
  · let m (d : ℝ) : Plane := (p.1+d*C.x,p.2+d*C.y)
    have hm : Continuous m :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const))
    let W := m ⁻¹' U
    have hW : IsOpen W := hm.isOpen_preimage _ hU
    have h0 : (0:ℝ)∈W := by change (p.1+0*C.x,p.2+0*C.y)∈U; simpa using hp
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW (0:ℝ) h0
    have hM : ε/2∈W := hball (by
      simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith only [hε] : 0<ε/2)]
      linarith only [hε])
    have hPos : 0<C.x^2+C.y^2 := by
      rcases hC with h|h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    have he (d : ℝ) : C.eval (m d)=C.eval p+d*(C.x^2+C.y^2) := by
      unfold Cut.eval m
      dsimp only
      ring
    refine ⟨m (ε/2),hM,?_⟩
    rw [he,hh,zero_add]
    exact (mul_pos (by linarith only [hε] : 0<ε/2) hPos).ne'
  · exact ⟨p,hp,hh⟩

/-- A single actual center may be chosen off every line through two
different listed ports. Quantification over reals is sufficient for
straight geometric existence; no finite numerical perturbation used. -/
theorem avoid_port_lines (pairs : Finset (Plane×Plane))
    (distinct : ∀ a∈pairs, a.1≠a.2) {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p∈U, ∀ a∈pairs, det (displacement p a.1) (displacement p a.2)≠0 := by
  have H (a b p : Plane) :
      det (displacement p a) (displacement p b)=(separator a b).eval p := by
    unfold det displacement separator Cut.eval
    dsimp only
    ring
  simp only [H]
  induction pairs using Finset.induction_on with
  | empty => exact ⟨hne.choose,hne.choose_spec,by simp⟩
  | insert a rest ha ih =>
    have hRest : ∀ a∈rest, a.1≠a.2 := fun z hz => distinct z (Finset.mem_insert_of_mem hz)
    obtain ⟨p,hp,hGood⟩ := ih hRest
    let V : Set Plane := U ∩ ⋂ z∈rest, {q : Plane | (separator z.1 z.2).eval q≠0}
    have hV : IsOpen V := hU.inter (isOpen_biInter_finset (fun z _ =>
      (Cut.continuous_eval (separator z.1 z.2)).isOpen_preimage _
        (show IsOpen {y : ℝ | y≠0} from isOpen_ne)))
    have hpV : p∈V := ⟨hp,Set.mem_iInter.mpr (fun z => Set.mem_iInter.mpr (fun hz => hGood z hz))⟩
    have hNon : (separator a.1 a.2).x≠0 ∨ (separator a.1 a.2).y≠0 := by
      by_contra hn
      simp only [separator,not_or,not_not,sub_eq_zero] at hn
      exact distinct a (Finset.mem_insert_self _ _) (Prod.ext hn.2.symm hn.1)
    obtain ⟨q,hq,hqgood⟩ := exists_off_cut hV hpV (separator a.1 a.2) hNon
    have hq' : q∈U ∧ ∀ z∈rest, (separator z.1 z.2).eval q≠0 := by simpa [V] using hq
    refine ⟨q,hq'.1,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hqgood
    · exact hq'.2 z hz

end
end Kuratowski.PL.FoldCells

namespace Kuratowski.BoundaryCodes.Matching
open Kuratowski.PL
open Kuratowski.PL.Fold
open Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

theorem gap_moves_into_cell (i : Fin n) :
    ∃ q : Plane, Region (hullSize n) M.cut (M.sign i) q := by
  let p := gap i
  have hp := M.gap_satisfies_code i
  have he : chain (hullSize n) p.1=p.2 := by
    change chain (hullSize n) (gapIndex i:ℝ) = (gapIndex i:ℝ)^2
    have hi := i.isLt
    apply chain_at <;> simp only [hullSize,gapIndex] <;> omega
  have hp0 : 0<p.1 := by
    change (0:ℝ)<(gapIndex i:ℝ)
    exact_mod_cast (show 0<gapIndex i by unfold gapIndex; omega)
  have hpN : p.1<hullSize n := by
    change (gapIndex i:ℝ)<(hullSize n:ℝ)
    exact_mod_cast (show gapIndex i<hullSize n by
      have := i.isLt
      unfold gapIndex hullSize
      omega)
  have hUpper : p.2<secant 0 (hullSize n) p.1 := by
    have h := mul_pos hp0 (sub_pos.mpr hpN)
    change 0<(gapIndex i:ℝ)*((hullSize n:ℝ)-gapIndex i) at h
    change (gapIndex i:ℝ)^2 < secant 0 (hullSize n) (gapIndex i)
    unfold secant
    nlinarith only [h]
  let m (d : ℝ) : Plane := (p.1,p.2+d)
  let W := m ⁻¹' {p : Plane | OpenCell M.cut (M.sign i) p}
  have hm : Continuous m := continuous_const.prodMk (continuous_const.add continuous_id)
  have hW : IsOpen W := hm.isOpen_preimage _ (signCell_open M.cut (M.sign i))
  have h0 : (0:ℝ)∈W := by change OpenCell M.cut (M.sign i) (p.1,p.2+0); simpa using hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW (0:ℝ) h0
  let η := min ε (secant 0 (hullSize n) p.1-p.2)/2
  have hη : 0<η := half_pos (lt_min hε (sub_pos.mpr hUpper))
  have hη' : η<ε := by
    have H := min_le_left ε (secant 0 (hullSize n) p.1-p.2)
    unfold η
    linarith only [hε,H]
  have hηCap : η<secant 0 (hullSize n) p.1-p.2 := by
    have H := min_le_right ε (secant 0 (hullSize n) p.1-p.2)
    unfold η
    linarith only [hUpper,H]
  have hCode : η∈W := hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη] using hη')
  refine ⟨m η,⟨⟨hp0,hpN,?_,?_⟩,hCode⟩⟩
  · change chain (hullSize n) p.1<p.2+η
    linarith only [he,hη]
  · change p.2+η<secant 0 (hullSize n) p.1
    linarith only [hηCap]

theorem cell_generic_center (i : Fin n) (pairs : Finset (Plane×Plane))
    (distinct : ∀ a∈pairs, a.1≠a.2) :
    ∃ q : Plane, Region (hullSize n) M.cut (M.sign i) q ∧
      ∀ a∈pairs, det (displacement q a.1) (displacement q a.2)≠0 := by
  let U := {q : Plane | Region (hullSize n) M.cut (M.sign i) q}
  exact avoid_port_lines pairs distinct (U:=U) (region_open (hullSize n) M.cut (M.sign i))
    (M.gap_moves_into_cell i)

end
end Kuratowski.BoundaryCodes.Matching

