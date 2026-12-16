import Kuratowski.SupportBook
import PLRealWeights

/-! Real ticket prices and the mass and star tariffs for block transfer.
All terms outside an active set are immaterial; in the induction one may
supply an arbitrary positive price there. -/
namespace Kuratowski.SupportCuts
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

def Decorated.realBill (D : Decorated G F) (w : E→ℝ) : ℝ :=
  ∑ k, (D.read.a k).elim 0 (fun e => w e.val) * (D.read.b k).elim 0 (fun e => w e.val)

namespace Prices

def path (G : Graph V E) (F : Finset E) (w : E→ℝ) (s t : V) : ℝ :=
  ∑ S ∈ pathSets G F s t, ∏ e ∈ S, w e

def star (G : Graph V E) (F : Finset E) (w : E→ℝ) (s : V) : ℝ :=
  ∑ e ∈ F.filter (fun e => G.Incident e s), w e

def virtual (w : E→ℝ) (p : ℝ) : Option E → ℝ := fun e => e.elim p w

def merge (a b : E) (w : E→ℝ) : E → ℝ := fun e => if e=a then w a + w b else w e

def Bound [Fintype E] (G : Graph V E) (F : Finset E) : Prop :=
  ∀ w : E→ℝ, (∀ e, 1 ≤ w e) → ∃ D : Drawing G F, D.realCost w ≤ realWeightedCount G w F

end Prices
end
end Kuratowski.SupportCuts
