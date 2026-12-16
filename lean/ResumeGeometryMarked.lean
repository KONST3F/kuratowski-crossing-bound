import ResumeGeometryAssembly
import Kuratowski.MarkedVerified
import Kuratowski.MarkedChecked

/-! A decorated spherical drawing on every connected-after-two simple
graph with a Kuratowski subdivision. The same book works simultaneously
for all strictly positive integral tariffs. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] [Fintype E] (P : Plan G F k)

include P in
theorem book :
    ∃ D : SupportCuts.Decorated G F, ∀ w : E → ℕ, (∀ e,1 ≤ w e) → D.bill w ≤ weightedCount G w F := by
  obtain ⟨D,H⟩ := P.sorted.produce rfl P.returns P.selection (fun _ sk _ hg => sk.checked hg)
  exact ⟨D,fun w hw => (H w).trans (P.verified_budget w hw)⟩

end
end Kuratowski.OnePart.Plan

namespace Kuratowski.SupportCuts
open Classical OnePart

theorem markedBook : MarkedBook := by
  intro V E _ _ G simple connected k X
  obtain ⟨l,o,⟨P⟩⟩ := plan_exists X simple connected (Finset.subset_univ _)
  let : LinearOrder V := o
  exact P.book

end Kuratowski.SupportCuts

#print axioms Kuratowski.OnePart.Plan.book
#print axioms Kuratowski.SupportCuts.markedBook
