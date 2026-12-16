import Kuratowski.LaneEvents

/-! Any one chosen relative order of two distinct threads can be
realized simultaneously at every strip. Every one of the four
cross-comparisons agrees with the sector test for that order. -/
namespace Kuratowski.OnePart.Plan
open Classical RouteCatalogue Lanes CorridorOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

def InOrder (st : P.Lanes) (t u : P.Thread) (dir : Bool) : Prop :=
  ∀ i, dir = true ↔ P.line st i t < P.line st i u

theorem in_order {t u : P.Thread} (htu : t ≠ u) (dir : Bool) :
    ∃ st, InOrder st t u dir := by
  let direct := LaneState.identity P.strips P.width
  let opposed : P.Lanes := ⟨fun _ j => j.rev, fun _ _ _ h => Fin.rev_inj.mp h⟩
  have ne : P.threadEquiv t ≠ P.threadEquiv u := fun h => htu (P.threadEquiv.injective h)
  rcases lt_or_gt_of_ne ne with h|h
  · cases dir
    · exact ⟨opposed,fun _ => ⟨fun z => by contradiction,
        fun z => (not_lt_of_ge h.le (Fin.rev_lt_rev.mp z)).elim⟩⟩
    · exact ⟨direct,fun _ => ⟨fun _ => h,fun _ => rfl⟩⟩
  · cases dir
    · exact ⟨direct,fun _ => ⟨fun z => by contradiction,fun z => (not_lt_of_ge h.le z).elim⟩⟩
    · exact ⟨opposed,fun _ => ⟨fun _ => Fin.rev_lt_rev.mpr h,fun _ => rfl⟩⟩

namespace Address.Sketch
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (H : A.Sketch U)
include H

theorem window_cmp {t u : P.Thread} (htu : t ≠ u) {st : P.Lanes} {dir : Bool}
    (ho : InOrder st t u dir) {r : ℕ} (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    {b c a : Bool} {i : P.M.Segment}
    (h₁ : P.spotAt r t b = .inr (i,a)) (h₂ : P.spotAt r u c = .inr (i,a)) :
    ((dir != a) = true ↔ A.slot st r t b < A.slot st r u c) := by
  have h := ho i
  have ne : P.line st i t ≠ P.line st i u := fun eq => htu (P.line_injective st i eq)
  by_cases e : dir = a
  · have hh : if a then P.line st i t < P.line st i u else P.line st i u < P.line st i t := by
      subst dir
      cases a
      · exact lt_of_le_of_ne (le_of_not_gt (fun z => by cases h.mpr z)) ne.symm
      · exact h.mp rfl
    have hh' := H.lane_lt st hu ht h₂ h₁ hh
    simp [e,not_lt_of_ge hh'.le]
  · have hh : if a then P.line st i u < P.line st i t else P.line st i t < P.line st i u := by
      cases a
      · exact h.mp (by cases dir <;> first | contradiction | rfl)
      · exact lt_of_le_of_ne (le_of_not_gt (fun z => e (h.mpr z))) ne.symm
    simp [e,H.lane_lt st ht hu h₁ h₂ hh]

omit H in
theorem terminal_cmp {t u : P.Thread} (st : P.Lanes) {earlier : Bool → Bool → Bool}
    (tie : A.Respects t u earlier) {r : ℕ} (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    {b c : Bool} {x : Site k}
    (h₁ : P.spotAt r t b = .inl x) (h₂ : P.spotAt r u c = .inl x) :
    (earlier b c = true ↔ A.slot st r t b < A.slot st r u c) := by
  have e₁ : neighbour (P.route t) r b = none := by
    cases e : neighbour (P.route t) r b with
    | none => rfl
    | some _ => simp [spotAt,Mode.arrival,e] at h₁
  have e₂ : neighbour (P.route u) r c = none := by
    cases e : neighbour (P.route u) r c with
    | none => rfl
    | some _ => simp [spotAt,Mode.arrival,e] at h₂
  have h := (P.primary_key st r t b).trans (h₁.trans (h₂.symm.trans (P.primary_key st r u c).symm))
  simp only [key,e₁,e₂,primary,Sum.inl.injEq] at h
  simp only [slot,key,e₁,e₂]
  exact tie r b c ht hu e₁ e₂ h

theorem read_cmp {t u : P.Thread} (htu : t ≠ u) {st : P.Lanes} {dir : Bool}
    (ho : InOrder st t u dir) {earlier : Bool → Bool → Bool} (tie : A.Respects t u earlier)
    {r : ℕ} (ht : r ∈ P.route t) (hu : r ∈ P.route u) (b c : Bool) :
    P.M.pick (P.fromSite t) (P.toSite t) (P.fromSite u) (P.toSite u) dir earlier r b c = true ↔
      A.slot st r t b < A.slot st r u c := by
  unfold Mode.pick
  dsimp only
  have ea (v : P.Thread) (d : Bool) : P.M.arrival (P.fromSite v) (P.toSite v)
      (P.M.route (P.fromSite v) (P.toSite v)) r d = P.spotAt r v d := rfl
  rw [ea,ea]
  split
  · rename_i h
    have he := P.M.spot_inj (P.on_spot ht b) (P.on_spot hu c) h
    cases h₁ : P.spotAt r t b with
    | inl x => exact terminal_cmp st tie ht hu h₁ (he.symm.trans h₁)
    | inr z =>
      rcases z with ⟨i,a⟩
      exact H.window_cmp htu ho ht hu h₁ (he.symm.trans h₁)
  · rename_i h
    rw [decide_eq_true_iff]
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨fun _ => H.lt st ht hu h, fun _ => h⟩
    · exact ⟨fun e => (not_lt_of_ge h.le e).elim,
        fun e => (not_lt_of_ge (H.lt st hu ht h).le e).elim⟩

#print axioms read_cmp
end Address.Sketch
#print axioms in_order
end
end Kuratowski.OnePart.Plan
