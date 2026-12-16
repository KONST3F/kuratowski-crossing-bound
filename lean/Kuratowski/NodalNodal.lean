import Kuratowski.NodalSparse

/-! Two nodal components: inject the actual distinct-arrival pairs
into Kuratowski edge sets. No scalar estimate is required. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V]

theorem nodal_six (P : Plan G F .K33) (C N : P.Com) (d : C≠N)
    (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N) :
    P.CrossGrant C N := by
  by_cases h : P.BothRows C
  · by_cases g : P.BothRows N
    · by_cases hw : P.Slim N
      · by_cases hv : P.Slim C
        · exact P.sparse_grant d hc hn hv hw
        · exact P.flip_grant (P.wide_grant d.symm hn hc g h hv)
      · exact P.wide_grant d hc hn h g hw
    · unfold BothRows at g
      push Not at g
      obtain ⟨_,hg⟩ := g
      exact P.path_row d hc h hg
  · unfold BothRows at h
    push Not at h
    obtain ⟨s,h⟩ := h
    by_cases g : P.BothRows N
    · exact P.flip_grant (P.path_row d.symm hn g h)
    · unfold BothRows at g
      push Not at g
      obtain ⟨t,g⟩ := g
      rcases (by cases s <;> cases t <;> simp : t=s ∨ t= !s) with rfl|rfl
      · exact P.same_rows d h g
      · exact P.opposite_rows d h g

theorem nodal_nodal {k : Kind} (P : Plan G F k) (C N : P.Com) (d : C≠N)
    (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N) : P.CrossGrant C N := by
  cases k
  · exact P.nodal_five d hc hn
  · exact P.nodal_six C N d hc hn

#print axioms nodal_nodal
end
end Kuratowski.OnePart.Plan
