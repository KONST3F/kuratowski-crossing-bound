import Kuratowski.RealSurgery
import ResumeGeometryThin

/-! Quadratic support comparison for the decoder.
The rates may be real, since every edge pair in a drawing
has two distinct labels and the incidence inequalities are
established simultaneously at all positive integral rates. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}

private theorem ofFn_sum (n : ℕ) (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem real_drawing_le [Fintype E] {ι : Type} (D : Drawing G F)
    (I : Finset ι) (X : ι → Finset E)
    (h : ∀ w : E→ℕ, D.certificate.cost w ≤ Coefficient.score I X w)
    (w : E→ℝ) (hw : ∀ e,1 ≤ w e) :
    D.realCost w ≤ Coefficient.score I X w := by
  let U := (Finset.univ : Finset E)
  let J := (Finset.univ : Finset (Fin D.crossings))
  let Y : Fin D.crossings → Finset E := fun i => {(D.eventPair i).1,(D.eventPair i).2}
  have hy : ∀ i∈J,Y i ⊆ U := fun _ _ => Finset.subset_univ _
  have hx : ∀ i∈I,X i ⊆ U := fun _ _ => Finset.subset_univ _
  have hn : ∀ i∈J,(D.eventPair i).1 ≠ (D.eventPair i).2 :=
    fun i _ e => (D.event i).distinct (Subtype.ext e)
  have he : Coefficient.score J Y w = D.realCost w := Coefficient.score_pairs J D.eventPair hn w
  rw [← he]
  apply (Coefficient.score_real_iff U J Y I X hy hx).mpr _ w hw
  apply (Coefficient.score_nat_shift_iff U J Y I X hy hx).mp
  intro t
  refine le_trans (le_of_eq ?_) (h _)
  rw [show Coefficient.score J Y (fun e => t e + 1) = _ from
    Coefficient.score_pairs J D.eventPair hn (fun e => t e + 1)]
  simp [J,WeightedCrossing.Certificate.cost,Drawing.certificate,Drawing.eventPair,List.map_ofFn,ofFn_sum]

theorem positive_mass [Fintype E] (G : Graph V E) (F : Finset E)
    (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) : 0 ≤ realWeightedCount G w F :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun e _ => zero_le_one.trans (hw e)

theorem RBook.mono {w : E→ℝ} {a b : ℝ} (h : RBook G F w a) (hab : a ≤ b) : RBook G F w b :=
  let ⟨D,hD⟩ := h
  ⟨D,hD.trans hab⟩

theorem virtual_lower {w : E → ℝ} {p : ℝ} (h : 1 ≤ p)
    (hw : ∀ e,1 ≤ w e) : ∀ e,1 ≤ virtual w p e := by
  rintro (_|e)
  · exact h
  · exact hw _

theorem merge_lower {w : E → ℝ} (a b : E) (hw : ∀ e,1 ≤ w e) : ∀ e,1 ≤ merge a b w e := by
  intro e; rw [merge]; split
  · exact (hw a).trans (le_add_of_nonneg_right (zero_le_one.trans (hw b)))
  · exact hw e

#print axioms real_drawing_le
end
end Kuratowski.SupportCuts.Prices
