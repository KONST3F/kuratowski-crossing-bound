import Kuratowski.LaneCatalogue

/-! Local statements extracted from the finite checks. No bound on the number
of threads, or on the number of marks cut into an old edge, occurs here. -/
namespace Kuratowski.OnePart
open FiniteRoutes RouteCatalogue
variable {k : Kind}

namespace Lanes

theorem mem_shared {p q : Route} {r : ℕ} : r ∈ shared p q ↔ r ∈ p ∧ r ∈ q := by
  simp [shared]

theorem adj_iff {p : Route} {r s : ℕ} : adjacent p r s = true ↔
    neighbour p r false = some s ∨ neighbour p r true = some s := by
  simp [adjacent]

theorem chain_iff (p q l : Route) :
    ((pairSteps l).all fun x => step p q x.1 x.2) = true ↔
      l.IsChain (fun r s => step p q r s = true) := by
  induction l with
  | nil => simp [pairSteps]
  | cons r rs ih =>
    cases rs with
    | nil => simp [pairSteps]
    | cons s ss => simp only [pairSteps,List.all_cons,Bool.and_eq_true,List.isChain_cons_cons,ih]

theorem first_forward {p q : Route} {r s : ℕ} (h : step p q r s = true) :
    adjacent p r s = true ∧ adjacent p s r = true ∧
      adjacent q r s = true ∧ adjacent q s r = true := by
  simpa only [step,Bool.and_eq_true,and_assoc] using h

theorem split_unique (p q : Route) (h : splitU p q = true ∨ splitV p q = true)
    (r : ℕ) (hp : r ∈ p) (hq : r ∈ q) (hn : r ≠ 0) : r = 5 ∨ r = 7 := by
  simp only [splitU,splitV,unorderedRoutes,undirected,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at h
  rcases h with ((⟨h|h,h'|h'⟩|⟨h|h,h'|h'⟩)|(⟨h|h,h'|h'⟩|⟨h|h,h'|h'⟩)) <;>
    subst_vars <;> simp at hp hq <;> omega

end Lanes

namespace Plan
open Lanes
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem route_sound (t : P.Thread) : sound P.M (P.route t) = true :=
  List.all_eq_true.mp (sound_all P.M) _ (P.M.in_catalogue _ _)

theorem route_clean (t : P.Thread) : (P.route t).Nodup := by
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (P.route_sound t)).1

theorem room_lt (t : P.Thread) {r : ℕ} (hr : r ∈ P.route t) : r < 9 := by
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (P.route_sound t)).2 _ hr
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp H).1

theorem itinerary (t : P.Thread) {r s : ℕ} {b : Bool} (hr : r ∈ P.route t)
    (hs : neighbour (P.route t) r b = some s) :
    P.M.Traversed r s ∧ neighbour (P.route t) r (!b) ≠ some s := by
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (P.route_sound t)).2 _ hr
  have H' := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp H).2 b (by cases b <;> simp)
  simp only [hs,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at H'
  exact ⟨⟨_,_,H'.1.1,H'.1.2⟩,H'.2⟩

theorem traversed (t : P.Thread) {r s : ℕ} (hr : r ∈ P.route t)
    (hs : adjacent (P.route t) r s = true) : P.M.Traversed r s := by
  rcases adj_iff.mp hs with h|h <;> exact (P.itinerary t hr h).1

theorem common (t u : P.Thread) :
    (shared (P.route t) (P.route u)).IsChain
      (fun r s => step (P.route t) (P.route u) r s = true) ∨
    splitU (P.route t) (P.route u) = true ∨ splitV (P.route t) (P.route u) = true := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (linked_all P.M) (P.route t) (P.M.in_catalogue _ _))
      (P.route u) (P.M.in_catalogue _ _)
  simpa only [linked,Bool.or_eq_true,or_assoc,chain_iff] using h

#print axioms common
#print axioms itinerary
end Plan
end Kuratowski.OnePart
