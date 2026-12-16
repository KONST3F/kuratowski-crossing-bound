import Kuratowski.LaneReverse

/-! Endpoint alternation is the sum of four comparison bits mod two.
This gives a parity invariant for arbitrary replacements of all lane
permutations, without assuming the two routes have a single common
block. In particular any one test order certifies nonintersection in
the simultaneous minimum. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Lanes

theorem truth_xor (u v : Prop) :
    truth u + truth v = truth ((u ∧ ¬ v) ∨ (¬ u ∧ v)) := by
  by_cases hu : u <;> by_cases hv : v <;> simp [truth,hu,hv,CharTwo.add_self_eq_zero]

theorem truth_inside (a b c : ℕ) (hac : a ≠ c) (hbc : b ≠ c) :
    truth (b < c) + truth (a < c) = truth (inside a b c) := by
  rw [truth_xor]
  congr 1
  unfold inside
  apply propext
  omega

theorem truth_alt (a b c d : ℕ) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    truth (b < d) + truth (b < c) + (truth (a < d) + truth (a < c)) = truth (alternate a b c d) := by
  rw [add_add_add_comm,truth_inside _ _ _ had hbd,truth_inside _ _ _ hac hbc,add_comm]
  exact truth_xor _ _

end Lanes

namespace Plan.Address
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] (A : P.Address α)

def meetings (st : P.Lanes) (t u : P.Thread) : Finset ℕ :=
  (Finset.range 9).filter (fun r => A.Alt st r t u)

@[simp] theorem mem_meetings {st : P.Lanes} {t u : P.Thread} {r : ℕ} :
    r ∈ A.meetings st t u ↔ A.Alt st r t u := by
  rw [meetings,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨P.room_lt t h.1,h⟩⟩

theorem sum_comparison (st : P.Lanes) {t u : P.Thread} (htu : t ≠ u) :
    ∑ x ∈ readings, A.comparison st t u x = (A.meetings st t u).card := by
  rw [readings,Finset.sum_product,meetings,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  by_cases hr : r ∈ P.route t ∧ r ∈ P.route u
  · have ne (b c : Bool) : A.slot st r t b ≠ A.slot st r u c :=
      fun h => htu (A.slot_injective st hr.1 hr.2 h).1
    simp only [comparison,hr.1,hr.2,and_self,ite_true,Alt,true_and]
    exact truth_alt _ _ _ _ (ne _ _) (ne _ _) (ne _ _) (ne _ _)
  · have hn : ¬ A.Alt st r t u := fun h => hr ⟨h.1,h.2.1⟩
    simp [comparison,hr,hn]

variable {A}
theorem Stacked.parity (H : A.Stacked) (st z : P.Lanes) {t u : P.Thread} (htu : t ≠ u) :
    (A.meetings st t u).card % 2 = (A.meetings z t u).card % 2 := by
  have hh := H.sum_same st z htu
  rw [A.sum_comparison st htu,A.sum_comparison z htu] at hh
  exact (ZMod.val_natCast 2 _).symm.trans ((congrArg ZMod.val hh).trans (ZMod.val_natCast 2 _))

theorem Good.bound {st : P.Lanes} (h : A.Good st) {t u : P.Thread} (htu : t ≠ u) :
    (A.meetings st t u).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact h t u htu a b (A.mem_meetings.mp ha) (A.mem_meetings.mp hb)

theorem Stacked.cross_iff (H : A.Stacked) {st : P.Lanes} (h : A.Good st) (z : P.Lanes)
    {t u : P.Thread} (htu : t ≠ u) :
    (∃ r, A.Alt st r t u) ↔ (A.meetings z t u).card % 2 = 1 := by
  have pos : (∃ r, A.Alt st r t u) ↔ 0 < (A.meetings st t u).card := by
    simp only [Finset.card_pos,Finset.Nonempty,A.mem_meetings]
  rw [pos,← H.parity st z htu]
  have := h.bound htu
  omega

theorem Stacked.refute (H : A.Stacked) {st : P.Lanes} (h : A.Good st) (z : P.Lanes)
    {t u : P.Thread} (htu : t ≠ u) (hz : ∀ r, ¬ A.Alt z r t u) :
    ∀ r, ¬ A.Alt st r t u := by
  intro r hr
  have he : A.meetings z t u = ∅ := by ext a; simp [hz]
  have hh := (H.cross_iff h z htu).mp ⟨r,hr⟩
  simp [he] at hh

#print axioms Stacked.parity
#print axioms Stacked.cross_iff
#print axioms Stacked.refute
end Plan.Address
end
end Kuratowski.OnePart
