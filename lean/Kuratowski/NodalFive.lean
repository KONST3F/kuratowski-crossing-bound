import Kuratowski.NodalBasis

/-! Any second nodal part of a complete five-node core can avoid
one specified branch. This removes the need to sum over all leg
pairs or compare aggregate weights. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

theorem Via.unique {D : Subdivision k.graph G} {i : k.Edge} {x y z : V}
    (h : Via D i x y) (g : Via D i x z) : y=z := by
  rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rcases g with ⟨r,s⟩|⟨r,s⟩ <;> grind

theorem via_five {D : Subdivision Kind.K5.graph G} {x y : V}
    (hx : BranchOf D x) (hy : BranchOf D y) (hne : x≠y) : ∃i,Via D i x y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rcases lt_or_gt_of_ne (α:=Fin 5) (show (a : Fin 5) ≠ b from fun e => hne (e ▸ rfl)) with h|h
  · exact ⟨⟨(a,b),h⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(b,a),h⟩,.inr ⟨rfl,rfl⟩⟩

namespace Plan
variable [Fintype V] [LinearOrder V]

theorem branch_label (P : Plan G F k) {C : P.Com} (hc : ¬Arrange.mixed P.D F C)
    {x : V} (hx : x∈footLabels P.D F C) : BranchOf P.D x := by
  obtain ⟨f,rfl⟩ := (mem_footLabels P.D F C x).mp hx
  exact nodal P.D F C hc f

variable (P : Plan G F .K5) {C N : P.Com}

theorem basis_five (hc : ¬Arrange.mixed P.D F C) (i : Kind.K5.Edge)
    (keep : Kind.K5.Edge → Prop) (hk : ∀j,i≠j → keep j) : Nonempty (P.Basis C keep) := by
  apply P.basis_of_reach C keep (fun x y => ¬Via P.D i x y)
  · apply cut_dense (three_labels P.D F C P.conn)
    · exact fun _ _ h g => h g.symm
    · intro x _ y _ z _ _ _ h g
      exact Via.unique (not_not.mp h) (not_not.mp g)
  intro x hx y hy hne h
  obtain ⟨j,hj⟩ := via_five (P.branch_label hc hx) (P.branch_label hc hy) hne
  exact ⟨j,hk j (fun e => h (e.symm ▸ hj)),hj⟩

theorem nodal_five (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N) :
    P.CrossGrant C N := by
  obtain ⟨B⟩ := P.basis_five hc ⟨(0,1),by decide⟩ (fun _ => True) (fun _ _ => trivial)
  exact P.basis_grant d B (fun i => P.basis_five hn i _ (fun _ h => h))

#print axioms nodal_five
end Plan
end
end Kuratowski.OnePart
