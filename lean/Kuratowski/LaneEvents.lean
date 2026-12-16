import Kuratowski.LaneGap

/-! A two-thread event test using only four terminal comparisons and
the sector addresses in the finite prototype. The Boolean dir records
whether the first thread precedes the second in increasing lane order.
The function earlier is used only when both addresses are terminal
and the sites coincide. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Kind}

namespace Mode
variable (M : Mode k)

def pick (s t u v : Site k) (dir : Bool) (earlier : Bool → Bool → Bool) (r : ℕ) (b c : Bool) :=
  let x := M.arrival s t (M.route s t) r b
  let y := M.arrival u v (M.route u v) r c
  if M.spot r x = M.spot r y then
    match x with
    | .inr (_,a) => dir != a
    | .inl _ => earlier b c
  else decide (M.spot r x < M.spot r y)

def turnCross (s t u v : Site k) (dir : Bool) (earlier : Bool → Bool → Bool) (r : ℕ) :=
  let f := M.pick s t u v dir earlier r
  ((f false false ^^ f true false) ^^ (f false true ^^ f true true))

def events (s t u v : Site k) (dir : Bool) (earlier : Bool → Bool → Bool) :=
  (Lanes.shared (M.route s t) (M.route u v)).filter (M.turnCross s t u v dir earlier)

end Mode

namespace Plan.Address
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] (A : P.Address α)

def Respects (t u : P.Thread) (earlier : Bool → Bool → Bool) : Prop :=
  ∀ (r : ℕ) (b c : Bool), r ∈ P.route t → r ∈ P.route u →
    neighbour (P.route t) r b = none → neighbour (P.route u) r c = none →
    site P.D (P.stump t b) = site P.D (P.stump u c) →
    (earlier b c = true ↔ A.rank r (.inl (t,b)) < A.rank r (.inl (u,c)))

end Plan.Address
end
end Kuratowski.OnePart
