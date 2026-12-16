import Kuratowski.PLDrawing
import Kuratowski.Coefficient
import Mathlib.Algebra.BigOperators.Fin

/-! A fixed PL drawing which satisfies all positive integer weights satisfies
all real weights at least one, in precisely the same edge-set model. -/
namespace Kuratowski.PL
open scoped BigOperators
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} [Fintype E] {G : Graph V E} {F : Finset E}

def Drawing.eventPair (D : Drawing G F) (i : Fin D.crossings) : E × E :=
  ((D.event i).first.val, (D.event i).second.val)

omit [Fintype E] in
private theorem Drawing.eventPair_ne (D : Drawing G F) (i : Fin D.crossings) :
    (D.eventPair i).1 ≠ (D.eventPair i).2 :=
  fun h => (D.event i).distinct (Subtype.ext h)

def Drawing.realCost (D : Drawing G F) (w : E → ℝ) : ℝ :=
  ∑ i : Fin D.crossings, w (D.eventPair i).1 * w (D.eventPair i).2

def realWeightedCount (G : Graph V E) (w : E → ℝ) (F : Finset E) : ℝ :=
  ∑ S ∈ kuratowskiSets G F, ∏ e ∈ S, w e

private theorem sum_list_fin (n : ℕ) (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

omit [Fintype E] in
private theorem Drawing.natCostSum (D : Drawing G F) (w : E → ℕ) :
    D.certificate.cost w = ∑ i : Fin D.crossings, w (D.eventPair i).1 * w (D.eventPair i).2 := by
  simp [WeightedCrossing.Certificate.cost, Drawing.certificate, Drawing.eventPair, List.map_ofFn, sum_list_fin]

theorem Drawing.real_iff_nat_fixed (D : Drawing G F) :
    (∀ w : E → ℝ, (∀ e, 1 ≤ w e) → D.realCost w ≤ realWeightedCount G w F) ↔
    (∀ w : E → ℕ, (∀ e, 1 ≤ w e) → D.certificate.cost w ≤ weightedCount G w F) := by
  classical
  let I : Finset (Fin D.crossings) := Finset.univ
  let X : Fin D.crossings → Finset E := fun i => {(D.eventPair i).1, (D.eventPair i).2}
  let J := kuratowskiSets G F
  have hx : ∀ i ∈ I, X i ⊆ F := by
    intro i _ q hq
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (D.event i).first.property
    · exact (D.event i).second.property
  have hy : ∀ S ∈ J, id S ⊆ F := fun S hS => ((mem_kuratowskiSets G F S).mp hS).1
  have hmR (w : E → ℝ) : Coefficient.score I X w = D.realCost w :=
    Coefficient.score_pairs I D.eventPair (fun i _ => D.eventPair_ne i) w
  have hmN (w : E → ℕ) : Coefficient.score I X w = D.certificate.cost w :=
    (Coefficient.score_pairs I D.eventPair (fun i _ => D.eventPair_ne i) w).trans (D.natCostSum w).symm
  have hrw (w : E → ℝ) : Coefficient.score J id w = realWeightedCount G w F := rfl
  have hnw (w : E → ℕ) : Coefficient.score J id w = weightedCount G w F := rfl
  have hreal := Coefficient.score_real_iff F I X J id hx hy
  have hnat := Coefficient.score_nat_shift_iff F I X J id hx hy
  rw [← hnat] at hreal
  simp only [hmR, hmN, hrw, hnw] at hreal
  constructor
  · intro H w hw
    let x := fun e => w e - 1
    have Hx := (hreal.mp H) x
    have heq : (fun e => x e + 1) = w :=
      funext (fun e => Nat.sub_add_cancel (hw e))
    rwa [heq] at Hx
  · intro H
    exact hreal.mpr (fun x => H (fun e => x e + 1) (fun _ => Nat.succ_pos _))

end
end Kuratowski.PL

#print axioms Kuratowski.PL.Drawing.real_iff_nat_fixed
