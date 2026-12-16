import ResumeGeometryBill
import Kuratowski.LaneSplits
import Kuratowski.RoomPricing

/-! A single permutation minimizer on the physical address table works
for *every* tariff. No adaptation to the weights is required. -/
namespace Kuratowski.OnePart.Plan.Seating
open Classical CoreBridges Rotation Sweep PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable (A : P.Seating)

theorem assignment (hs : A.seats=P.chairs) :
    ∃ st : P.Lanes, (A.mounted hs st).address.Good st := by
  let z : P.Lanes := CorridorOrder.LaneState.identity _ _
  obtain ⟨st,hst⟩ := (A.mounted hs z).address_sketch.minimal
  exact ⟨st,by rwa [A.constant_address hs st z]⟩

theorem produce [Fintype E] (hs : A.seats = P.chairs) (hr : A.Returns) (a : P.Pick)
    (issued : ∀ B : P.Address P.Script, B.Sketch A → ∀ st, B.Good st →
      ∀ t u, t ≠ u → ∀ i, B.Alt st i t u → P.allowed a {P.edge t,P.edge u}) :
    ∃ D : SupportCuts.Decorated G F, ∀ w : E → ℕ, D.bill w ≤ P.fixedCost w + P.roomCost a w := by
  obtain ⟨st,hg⟩ := A.assignment hs
  let M := A.mounted hs st
  obtain ⟨D,H⟩ := M.decorate st rfl
  have ht := issued M.address M.address_sketch st hg
  refine ⟨D,fun w => (H w).trans ?_⟩
  exact Nat.add_le_add (A.base_fee hs st w) (M.room_bound_cost st rfl a hg hr ht w)

end
end Kuratowski.OnePart.Plan.Seating
#print axioms Kuratowski.OnePart.Plan.Seating.produce
