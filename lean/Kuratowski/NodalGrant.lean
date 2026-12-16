import Kuratowski.MarkedApart

/-! A pair of nodal parts. We allocate one actual support per eligible
pair of outgoing physical legs, not just a numerical bound on their
total price. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev Clash (C N : P.Com) :=
  {z : P.Out C × P.Out N // z.1.val.val.label.val ≠ z.2.val.val.label.val}

def CrossGrant (C N : P.Com) : Prop :=
  ∃ W : P.Clash C N ↪ Finset E, ∀ z, IsKuratowski G (W z) ∧
    W z \ P.D.edges ⊆ P.zone (.inl C) ∪ P.zone (.inl N) ∧
    z.val.1.val.val.edge.val ∈ W z ∧ z.val.2.val.val.edge.val ∈ W z

theorem flip_grant {C N : P.Com} (h : P.CrossGrant N C) : P.CrossGrant C N := by
  obtain ⟨W,hW⟩ := h
  let f : P.Clash C N → P.Clash N C := fun z => ⟨z.val.swap,z.property.symm⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val he))
  refine ⟨⟨fun z => W (f z),W.injective.comp hf⟩,fun z => ?_⟩
  obtain ⟨hk,hs,hl,hr⟩ := hW (f z)
  rw [Finset.union_comm] at hs
  exact ⟨hk,hs,hr,hl⟩
end
end Kuratowski.OnePart.Plan
