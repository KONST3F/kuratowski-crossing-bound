import CrossingReal
import VerifyComponentSpec

/-! Independent type checks for the unconditional conclusions. The
subdivisions are counted by edge sets, not by witnesses. The inequalities
refer to drawings with exhaustive crossing records, not arbitrary event
lists. The extremal result includes attainment at every natural number. -/
namespace KuratowskiVerifierSpec

open Classical Kuratowski
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]

theorem global_integer (G : Graph V E) (A : Finset E)
    (w : E → ℕ) (hw : ∀ e ∈ A, 1 ≤ w e) :
    ∃ D : PL.Drawing G A, D.certificate.cost w ≤
      ∑ S ∈ A.powerset.filter (IsKuratowski G), ∏ e ∈ S, w e :=
  PL.Extremal.weighted_crossing_bound G A w hw

theorem global_upper (G : Graph V E) :
    ∃ D : PL.Drawing G Finset.univ, D.crossings ≤
      ((Finset.univ : Finset E).powerset.filter (IsKuratowski G)).card :=
  PL.Extremal.crossing_drawing G

theorem global_minimum (G : Graph V E) :
    IsLeast (PL.Extremal.counts G) (PL.Extremal.crossingNumber G) ∧
    PL.Extremal.crossingNumber G ≤ ((Finset.univ : Finset E).powerset.filter (IsKuratowski G)).card :=
  PL.Extremal.attained G (global_upper G)

theorem global_extremal (k : ℕ) :
    IsGreatest (PL.Extremal.spectrum k) k ∧ PL.Extremal.F k = k :=
  PL.Extremal.crossing_extremal k

theorem global_real_core (G : Graph V E) (hG : G.IsSimple)
    (hc : CoreBridges.ConnectedAfterTwo G Finset.univ) :
    ∃ D : PL.Drawing G Finset.univ, ∀ w : E → ℝ, (∀ e, 1 ≤ w e) →
      (∑ i : Fin D.crossings, w (D.event i).first.val * w (D.event i).second.val) ≤
      ∑ S ∈ (Finset.univ : Finset E).powerset.filter (IsKuratowski G), ∏ e ∈ S, w e :=
  PL.Extremal.real_crossing_core G hG hc

theorem global_real (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) :
    ∃ D : PL.Drawing G Finset.univ,
      (∑ i : Fin D.crossings, w (D.event i).first.val * w (D.event i).second.val) ≤
      ∑ S ∈ (Finset.univ : Finset E).powerset.filter (IsKuratowski G), ∏ e ∈ S, w e :=
  PL.Extremal.real_crossing_bound G w hw

theorem global_real_optimum (G : Graph V E) (A : Finset E)
    (w : E → ℝ) (hw : ∀ e ∈ A, 1 ≤ w e) :
    ∃ D : PL.Drawing G A, D.realCost w ≤
      (∑ S ∈ A.powerset.filter (IsKuratowski G), ∏ e ∈ S, w e) ∧
      ∀ T : PL.Drawing G A, D.realCost w ≤ T.realCost w :=
  PL.Extremal.real_crossing_minimum G A w hw

theorem global_real_menu (G : Graph V E) (A : Finset E) :
    ∃ J : Finset (PL.Drawing G A), ∀ w : E → ℝ, (∀ e ∈ A, 1 ≤ w e) →
      ∃ D ∈ J, D.realCost w ≤ (∑ S ∈ A.powerset.filter (IsKuratowski G), ∏ e ∈ S, w e) ∧
        ∀ T : PL.Drawing G A, D.realCost w ≤ T.realCost w :=
  SupportCuts.Prices.finite_menu
    (SupportCuts.Prices.transfer_real Zero.zeroBook SupportCuts.markedBook
      (SupportCuts.Prices.expand_real Twin.expand)
      (SupportCuts.Prices.splice_real Rotation.Painted.splice_book) G A)

end
end KuratowskiVerifierSpec
#print axioms KuratowskiVerifierSpec.global_integer
#print axioms KuratowskiVerifierSpec.global_upper
#print axioms KuratowskiVerifierSpec.global_minimum
#print axioms KuratowskiVerifierSpec.global_extremal
#print axioms KuratowskiVerifierSpec.global_real_core
#print axioms KuratowskiVerifierSpec.global_real
#print axioms KuratowskiVerifierSpec.global_real_optimum
#print axioms KuratowskiVerifierSpec.global_real_menu
