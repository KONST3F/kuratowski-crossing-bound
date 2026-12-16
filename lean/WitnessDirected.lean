import Kuratowski.LaneEvents

/-! Reorienting a mixed path preserves the arriving side sectors and
only permutes the four comparisons at each common room. -/
namespace Kuratowski.OnePart.Mode
open Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind} (M : Mode k)
attribute [local instance] eqEdge FiniteWitness.vertexDE

theorem reflected : ∀ (x : k.Edge) (u : Site k),
    M.route u (.inr x) = (M.route (.inr x) u).reverse ∧
    ∀ i ∈ M.route (.inr x) u, ∀ b : Bool,
      M.arrival u (.inr x) (M.route u (.inr x)) i b =
      M.arrival (.inr x) u (M.route (.inr x) u) i (!b) := by
  intro x
  rintro (a|a) <;> revert x a <;> cases M <;> decide +kernel

theorem oriented_arrival (x : k.Edge) (u : Site k) (p : Bool) {i : ℕ}
    (hi : i ∈ M.route (.inr x) u) (b : Bool) :
    M.arrival (if p then u else .inr x) (if p then .inr x else u)
      (M.route (if p then u else .inr x) (if p then .inr x else u)) i b =
      M.arrival (.inr x) u (M.route (.inr x) u) i (b ^^ p) := by
  cases p
  · cases b <;> rfl
  · cases b <;> exact (M.reflected x u).2 i hi _

theorem pick_keep (x y : k.Edge) (u v : Site k) (p q : Bool) (earlier : Bool → Bool → Bool)
    {i : ℕ} (hi : i ∈ shared (M.route (.inr x) u) (M.route (.inr y) v)) (a b : Bool) :
    M.pick (if p then u else .inr x) (if p then .inr x else u)
      (if q then v else .inr y) (if q then .inr y else v) true
      (fun z w => earlier (z ^^ p) (w ^^ q)) i a b =
    M.pick (.inr x) u (.inr y) v true earlier i (a ^^ p) (b ^^ q) := by
  obtain ⟨hl,hr⟩ := mem_shared.mp hi
  simp only [pick,M.oriented_arrival x u p hl,M.oriented_arrival y v q hr]

theorem turn_keep (x y : k.Edge) (u v : Site k) (p q : Bool) (earlier : Bool → Bool → Bool)
    {i : ℕ} (hi : i ∈ shared (M.route (.inr x) u) (M.route (.inr y) v)) :
    M.turnCross (if p then u else .inr x) (if p then .inr x else u)
      (if q then v else .inr y) (if q then .inr y else v) true
      (fun z w => earlier (z ^^ p) (w ^^ q)) i =
    M.turnCross (.inr x) u (.inr y) v true earlier i := by
  simp only [turnCross,M.pick_keep x y u v p q earlier hi]
  cases p <;> cases q <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,
    Bool.xor_comm]

theorem events_keep (x y : k.Edge) (u v : Site k) (p q : Bool) (earlier : Bool → Bool → Bool) :
    (M.events (if p then u else .inr x) (if p then .inr x else u)
      (if q then v else .inr y) (if q then .inr y else v) true
      (fun b c => earlier (b ^^ p) (c ^^ q))).length =
    (M.events (.inr x) u (.inr y) v true earlier).length := by
  have hh (f : ℕ → Bool) : ((shared
      (M.route (if p then u else .inr x) (if p then .inr x else u))
      (M.route (if q then v else .inr y) (if q then .inr y else v))).filter f).length =
      ((shared (M.route (.inr x) u) (M.route (.inr y) v)).filter f).length := by
    have hc : List.contains (M.route v (.inr y)) = List.contains (M.route (.inr y) v) := by
      funext a
      rw [(M.reflected y v).1,List.contains_reverse]
    cases p <;> cases q <;>
      simp only [shared,Bool.false_eq_true,ite_true,ite_false,(M.reflected x u).1,hc,
        List.filter_reverse,List.length_reverse]
  rw [events,events,hh]
  exact congrArg List.length (List.filter_congr (fun _ hi => M.turn_keep x y u v p q earlier hi))

#print axioms events_keep
end
end Kuratowski.OnePart.Mode
