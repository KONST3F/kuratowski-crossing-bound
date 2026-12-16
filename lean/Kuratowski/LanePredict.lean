import Kuratowski.LaneReads

/-! Exact two-thread crossing test. The test can be run with either
relative lane order, even if the global minimizer is neither of those
two orders. No claim is made that the actual crossing room is preserved. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes CorridorOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Lanes

theorem bool_inside {a b c : ℕ} (hac : a ≠ c) (hbc : b ≠ c) {x y : Bool}
    (hx : x = true ↔ a < c) (hy : y = true ↔ b < c) : (x ^^ y) = true ↔ inside a b c := by
  unfold inside
  cases x <;> cases y <;> simp at hx hy ⊢ <;> omega

theorem bool_alt {a b c d : ℕ} {x y : Bool}
    (hx : x = true ↔ inside a b c) (hy : y = true ↔ inside a b d) :
    (x ^^ y) = true ↔ alternate a b c d := by
  unfold alternate
  rw [← hx,← hy]
  cases x <;> cases y <;> decide

end Lanes

namespace Plan.Address.Sketch
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (H : A.Sketch U)
include H

theorem reads_alt {t u : P.Thread} (htu : t ≠ u) {st : P.Lanes} {dir : Bool}
    (ho : InOrder st t u dir) {earlier : Bool → Bool → Bool} (tie : A.Respects t u earlier)
    {r : ℕ} (ht : r ∈ P.route t) (hu : r ∈ P.route u) :
    P.M.turnCross (P.fromSite t) (P.toSite t) (P.fromSite u) (P.toSite u) dir earlier r = true ↔
      A.Alt st r t u := by
  have cmp := H.read_cmp htu ho tie ht hu
  have ne (b c : Bool) : A.slot st r t b ≠ A.slot st r u c :=
    fun h => htu (A.slot_injective st ht hu h).1
  simp only [Alt,ht,hu,true_and]
  exact bool_alt (bool_inside (ne _ _) (ne _ _) (cmp false false) (cmp true false))
    (bool_inside (ne _ _) (ne _ _) (cmp false true) (cmp true true))

theorem events_eq {t u : P.Thread} (htu : t ≠ u) {st : P.Lanes} {dir : Bool}
    (ho : InOrder st t u dir) {earlier : Bool → Bool → Bool} (tie : A.Respects t u earlier) :
    (A.meetings st t u).card =
      (P.M.events (P.fromSite t) (P.toSite t) (P.fromSite u) (P.toSite u) dir earlier).length := by
  have hnodup : (P.M.events (P.fromSite t) (P.toSite t)
      (P.fromSite u) (P.toSite u) dir earlier).Nodup := ((P.route_clean t).filter _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext r
  rw [A.mem_meetings,List.mem_toFinset,Mode.events,List.mem_filter,mem_shared]
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1⟩,(H.reads_alt htu ho tie h.1 h.2.1).mpr h⟩
  · rintro ⟨⟨ht,hu⟩,h⟩
    exact (H.reads_alt htu ho tie ht hu).mp h

theorem predict {t u : P.Thread} {st : P.Lanes} (h : A.Good st)
    (htu : t ≠ u) (dir : Bool) {earlier : Bool → Bool → Bool} (tie : A.Respects t u earlier) :
    (∃ r, A.Alt st r t u) ↔
      (P.M.events (P.fromSite t) (P.toSite t) (P.fromSite u) (P.toSite u) dir earlier).length % 2 = 1 := by
  obtain ⟨z,ho⟩ := in_order htu dir
  rw [H.stacked.cross_iff h z htu,H.events_eq htu ho tie]

#print axioms predict
end Plan.Address.Sketch
end
end Kuratowski.OnePart
