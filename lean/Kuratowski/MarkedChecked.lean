import Kuratowski.MarkedInversion
import Kuratowski.MarkedVerified
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] {P : Plan G F k}

variable {α : Type} [DecidableEq α] {A : P.Address α} {st : P.Lanes}

/-- Every interleaving pair of distinct long strands in the
simultaneous lane minimum has a paid unordered edge pair. -/
theorem Address.Sketch.checked (sk : A.Sketch P.sorted) (hg : A.Good st)
    (t u : P.Thread) (d : t ≠ u) (i : ℕ) (h : A.Alt st i t u) :
    P.allowed P.selection {P.edge t,P.edge u} :=
  P.classified sk hg P.node_order P.gap P.reversed P.selection
    (sk.inversion_of_contour hg) d h

/-- All terminal choices and both levels of accounting are simultaneous.
Changing a lane permutation does not change any upper bound. -/
theorem registered (sk : A.Sketch P.sorted) :
    ∃ st, A.Good st ∧
      (∀ t u : P.Thread,t≠u → ∀ i,A.Alt st i t u → P.allowed P.selection {P.edge t,P.edge u}) ∧
      (∀ w : E → ℕ,(∀ e,1 ≤ w e) → P.fixedCost w + P.roomCost P.selection w ≤ weightedCount G w F) := by
  obtain ⟨st,hg⟩ := sk.minimal
  exact ⟨st,hg,sk.checked hg,P.verified_budget⟩

#print axioms Address.Sketch.checked
#print axioms registered
end
end Kuratowski.OnePart.Plan
