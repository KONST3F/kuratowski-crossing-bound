import Kuratowski.MarkedCertificate
import Kuratowski.MarkedSketch

/-! Interface for two paths with a common marked terminal. Their
sources need not differ. Only distinct owners require a voucher. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable {α : Type} [DecidableEq α]

def InversionOK (A : P.Address α) (st : P.Lanes) (a : P.Pick) : Prop :=
  ∀ (r s : P.Thread), r ≠ s → ∀ i, A.Alt st i r s →
    ∀ b c, P.stump r b = P.stump s c → MarkOf P.D (P.stump r b).val →
      P.stump r (!b) ≠ P.stump s (!c) →
      (b = true → c = true → False) ∧
        (P.componentOf r ≠ P.componentOf s → ∃ S, P.MixedProof a r s S)

end
end Kuratowski.OnePart.Plan

