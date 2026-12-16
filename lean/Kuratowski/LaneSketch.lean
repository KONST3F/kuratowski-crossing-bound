import Kuratowski.MarkedSketch
import Kuratowski.LaneParity

/-! The sector coordinates imply the two geometric hypotheses of
the comparison-bit parity invariant. -/
namespace Kuratowski.OnePart.Plan.Address.Sketch
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (H : A.Sketch U)
include H

theorem stacked : A.Stacked where
  opposite i j k hjk := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact ⟨fun _ => H.tracks i true k j h, fun _ => H.tracks i false j k h⟩
    · exact ⟨fun h' => (not_lt_of_ge (H.tracks i false k j h).le h').elim,
        fun h' => (not_lt_of_ge (H.tracks i true j k h).le h').elim⟩
  separate i b j j' x hn hx := by
    let r := P.M.roomId i b
    have ne : P.M.spot r (.inr (i,b)) ≠ P.M.spot r (P.primary x) := by
      intro he
      have hh := P.M.spot_inj (a:=.inr (i,b)) (r:=r) rfl (H.valid r x hx) he
      apply hn
      rcases x with ⟨_,_⟩ | ⟨s,c,_⟩ <;> simp only [primary,classOf,reduceCtorEq,
        Sum.inr.injEq,Prod.mk.injEq] at hh ⊢
      rw [hh.1,hh.2]
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨fun _ => H.trend r _ _ (A.tracks i b j') hx h,
        fun _ => H.trend r _ _ (A.tracks i b j) hx h⟩
    · exact ⟨fun h' => (not_lt_of_ge (H.trend r _ _ hx (A.tracks i b j) h).le h').elim,
        fun h' => (not_lt_of_ge (H.trend r _ _ hx (A.tracks i b j') h).le h').elim⟩

theorem lt (st : P.Lanes) {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : P.M.spot r (P.spotAt r t b) < P.M.spot r (P.spotAt r u c)) :
    A.slot st r t b < A.slot st r u c := by
  apply H.trend r _ _ (A.placed st ht b) (A.placed st hu c)
  rwa [P.primary_key,P.primary_key]

theorem lane_lt (st : P.Lanes) {r : ℕ} {t u : P.Thread} {b c : Bool}
    {i : P.M.Segment} {a : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (ht' : P.spotAt r t b = .inr (i,a)) (hu' : P.spotAt r u c = .inr (i,a))
    (h : if a then P.line st i u < P.line st i t else P.line st i t < P.line st i u) :
    A.slot st r t b < A.slot st r u c := by
  unfold spotAt Mode.arrival at ht' hu'
  cases et : neighbour (P.route t) r b with
  | none => simp [et] at ht'
  | some x =>
    cases eu : neighbour (P.route u) r c with
    | none => simp [eu] at hu'
    | some y =>
      have e₁ : P.M.gate r x = (i,a) := Sum.inr.inj (by rw [et] at ht'; exact ht')
      have e₂ : P.M.gate r y = (i,a) := Sum.inr.inj (by rw [eu] at hu'; exact hu')
      rw [A.slot_track st ht et,A.slot_track st hu eu,e₁,e₂]
      exact H.tracks _ _ _ _ h

#print axioms stacked
#print axioms lane_lt
end
end Kuratowski.OnePart.Plan.Address.Sketch
