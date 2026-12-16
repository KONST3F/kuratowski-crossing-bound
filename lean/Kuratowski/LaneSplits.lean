import Kuratowski.LaneSketch

/-! The two disconnected cube intersections. In each exceptional target
face both ends of the inner piece read sectors 3 and 4; neither end of
the other piece reads one of these sectors. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
variable (M : Mode k)

def coord (s t : Site k) (r : ℕ) (b : Bool) :=
  M.spot r (M.arrival s t (M.route s t) r b)

def splitBounds (s t : Site k) (r m : ℕ) : Prop :=
  (undirected (M.route s t) [0,m,r] = true → ∀ b, 3 ≤ M.coord s t r b ∧ M.coord s t r b ≤ 4) ∧
  (undirected (M.route s t) [0,4,r] = true → ∀ b, M.coord s t r b < 3 ∨ 4 < M.coord s t r b)

theorem split_bounds : ∀ s t : Site k, M.valid s t →
    M.splitBounds s t 5 1 ∧ M.splitBounds s t 7 3 := by
  rintro (a|a) (b|b) <;> revert a b <;> cases M <;>
    simp only [valid,splitBounds] <;> decide +kernel

end Mode

namespace Plan.Address.Sketch
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (H : A.Sketch U)
include H

theorem protected_interval (st : P.Lanes) {r : ℕ} {t u : P.Thread}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (hi : ∀ b, 3 ≤ P.M.coord (P.fromSite t) (P.toSite t) r b ∧
      P.M.coord (P.fromSite t) (P.toSite t) r b ≤ 4)
    (ho : ∀ b, P.M.coord (P.fromSite u) (P.toSite u) r b < 3 ∨
      4 < P.M.coord (P.fromSite u) (P.toSite u) r b) :
    ¬ A.Alt st r t u ∧ ¬ A.Alt st r u t := by
  have side (c : Bool) : (A.slot st r u c < A.slot st r t false ∧
      A.slot st r u c < A.slot st r t true) ∨ (A.slot st r t false < A.slot st r u c ∧
      A.slot st r t true < A.slot st r u c) := by
    rcases ho c with h|h
    · exact .inl ⟨H.lt st hu ht (h.trans_le (hi _).1), H.lt st hu ht (h.trans_le (hi _).1)⟩
    · exact .inr ⟨H.lt st ht hu ((hi _).2.trans_lt h), H.lt st ht hu ((hi _).2.trans_lt h)⟩
  have := side false
  have := side true
  unfold Alt alternate inside
  constructor <;> rintro ⟨_,_,hh⟩ <;> omega

theorem split_away (st : P.Lanes) {r m : ℕ} {t u : P.Thread}
    (ht : P.M.splitBounds (P.fromSite t) (P.toSite t) r m)
    (hu : P.M.splitBounds (P.fromSite u) (P.toSite u) r m)
    (h : unorderedRoutes (P.route t) (P.route u) [0,m,r] [0,4,r] = true) :
    ¬ A.Alt st r t u := by
  intro ha
  simp only [unorderedRoutes,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact (H.protected_interval st ha.1 ha.2.1 (ht.1 h₁) (hu.2 h₂)).1 ha
  · exact (H.protected_interval st ha.2.1 ha.1 (hu.1 h₁) (ht.2 h₂)).2 ha

theorem clear : A.SplitClear := by
  intro st t u _
  obtain ⟨t₁,t₂⟩ := P.M.split_bounds _ _ (P.valid t)
  obtain ⟨u₁,u₂⟩ := P.M.split_bounds _ _ (P.valid u)
  exact ⟨H.split_away st t₁ u₁,H.split_away st t₂ u₂⟩

theorem minimal : ∃ st, A.Good st := A.minimum H.clear

#print axioms clear
#print axioms minimal
end Plan.Address.Sketch
end
end Kuratowski.OnePart
