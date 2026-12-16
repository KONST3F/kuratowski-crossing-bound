import Kuratowski.MarkedSketch

/-! The old endpoints of immediate returns form a consecutive block
just after the root, in reverse order of the exterior ports. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

def Seating.Returns (U : P.Seating) : Prop :=
  ∀ C, ∀ l : P.Return C, [(.inl C), .inr (.inr (.inr ⟨C,l⟩))].Sublist U.order ∧
   (∀ s, [.inl C,s,.inr (.inr (.inr ⟨C,l⟩))].Sublist U.order →
       ∃ t : P.Return C, s = .inr (.inr (.inr ⟨C,t⟩)) ∧ P.legIndex C l.val < P.legIndex C t.val)

end
end Kuratowski.OnePart.Plan
