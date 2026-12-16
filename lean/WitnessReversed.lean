import Kuratowski.MarkedSketch

/-! Threads from a common terminal are ordered by mouth, then by the
physical leg rank within a mouth. At a repeated destination this total
order is read backwards. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

def Seating.Reversed (U : P.Seating) : Prop :=
  ∀ r s : P.Thread, r ≠ s → P.source r = P.source s → P.target r = P.target s →
    ([P.deck r,P.deck s].Sublist U.order ∨
      (P.deck r=P.deck s ∧ P.portRank r<P.portRank s)) →
    [P.person s true,P.person r true].Sublist U.order

theorem portRank_injective (P : Plan G F k) {r s : P.Thread}
    (hd : P.deck r=P.deck s) (h : P.portRank r=P.portRank s) : r=s := by
  rcases r with ⟨C,l⟩|e <;> rcases s with ⟨C',m⟩|f
  · have eq : C=C' := Sum.inl.inj hd
    subst C'
    have hm : (l.val.val.edge.val,footSide P.D F C l.val.val) ∈ P.ports C :=
      (physicalPorts_exact P.D F C (P.tree C) (P.a C) P.simple.1 _ _).mpr
        (.inr ⟨l.val.val,rfl,l.val.property,rfl⟩)
    have hh := (List.idxOf_inj (y:=(m.val.val.edge.val,footSide P.D F C m.val.val)) hm).mp h
    exact P.edge_inj (congrArg Prod.fst hh)
  · contradiction
  · contradiction
  · rw [Sum.inl.inj (Sum.inr.inj hd)]

end
end Kuratowski.OnePart.Plan
