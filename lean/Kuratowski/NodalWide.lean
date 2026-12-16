import Kuratowski.NodalFive

/-! A bichromatic nodal part has a path basis crossing the two old
classes. Unless its anchor is the sole representative of its class,
the basis can also avoid any one specified old branch. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

theorem Via.opposite {D : Subdivision Kind.K33.graph G} {x y : V}
    (hx : BranchOf D x) (hy : BranchOf D y) (hne : shade D x≠shade D y) :
    ∃i,Via D i x y := by
  obtain ⟨a|a,rfl⟩ := hx
  · obtain ⟨b|b,rfl⟩ := hy
    · exact (hne ((shaded D false a).trans (shaded D false b).symm)).elim
    · exact ⟨(a,b),Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨b|b,rfl⟩ := hy
    · exact ⟨(b,a),Or.inr ⟨rfl,rfl⟩⟩
    · exact (hne ((shaded D true a).trans (shaded D true b).symm)).elim

theorem Via.opposite_shade {D : Subdivision Kind.K33.graph G} {x y : V}
    {i : Kind.K33.Edge} (h : Via D i x y) : shade D x≠shade D y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change shade D (seat D false i.1) ≠ shade D (seat D true i.2)
    simp [shaded]
  · change shade D (seat D true i.2) ≠ shade D (seat D false i.1)
    simp [shaded]

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F .K33) {C N : P.Com}

def BothRows (C : P.Com) : Prop := ∀s,¬AllRow P.D F C s

def Slim (C : P.Com) : Prop :=
  Arrange.uniqueColour P.D F C (shade P.D) (P.a C).label.val

theorem row_mem (hc : ¬Arrange.mixed P.D F C) (h : P.BothRows C) (s : Bool) :
    ∃ i, seat P.D s i ∈ footLabels P.D F C := by
  simpa only [Bool.not_not] using has_other hc (h (!s))

theorem second_mem (hc : ¬Arrange.mixed P.D F C) (h : P.BothRows C) (hw : ¬P.Slim C)
    (s : Bool) (i : Fin 3) : ∃ j,seat P.D s j∈footLabels P.D F C ∧ j≠i := by
  obtain ⟨j,hj⟩ := P.row_mem hc h s
  by_contra hn
  have eq (z : Fin 3) (hz : seat P.D s z∈footLabels P.D F C) : z=i :=
    by_contra fun hzi => hn ⟨z,hz,hzi⟩
  have hu : Arrange.uniqueColour P.D F C (shade P.D) (seat P.D s j) := by
    refine ⟨hj,?_⟩
    intro x hx hs
    obtain ⟨z,rfl⟩ := by_shade hc hx (hs.trans (shaded _ _ _))
    exact congrArg (seat P.D s) ((eq z hx).trans (eq j hj).symm)
  apply hw
  rw [Slim,a,depart_unique P.D F C P.conn hc _ hu]
  exact hu

theorem basis_hubs (hc : ¬Arrange.mixed P.D F C) (i j : Fin 3)
    (hi : seat P.D false i ∈ footLabels P.D F C)
    (hj : seat P.D true j ∈ footLabels P.D F C)
    (keep : Kind.K33.Edge → Prop)
    (hk : ∀u : Kind.K33.Edge,u.1=i ∨ u.2=j → keep u) :
    Nonempty (P.Basis C keep) := by
  let R := fun x y => ∃u,keep u ∧ Via P.D u x y
  apply P.basis_of_reach C keep R _ (fun _ _ _ _ _ h => h)
  apply cut_bipartite (shade P.D) _ _ hi hj (by simp [shaded])
  intro x hx y hy hs
  have hy' : y ∈ footLabels P.D F C := by rcases hy with rfl|rfl <;> assumption
  obtain ⟨u,hu⟩ := Via.opposite (P.branch_label hc hx) (P.branch_label hc hy') hs
  have hku : keep u := by
    apply hk
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change seat P.D true u.2 = _ ∨ seat P.D true u.2 = _ at hy
      rcases hy with h|h
      · have := seat_class h; contradiction
      · exact .inr (seat_inj h)
    · change seat P.D false u.1 = _ ∨ seat P.D false u.1 = _ at hy
      rcases hy with h|h
      · exact .inl (seat_inj h)
      · have := seat_class h; contradiction
  exact ⟨⟨u,hku,hu⟩,⟨u,hku,hu.symm⟩⟩

theorem basis_plain (hc : ¬Arrange.mixed P.D F C) (h : P.BothRows C) :
    Nonempty (P.Basis C (fun _ => True)) := by
  obtain ⟨i,hi⟩ := P.row_mem hc h false
  obtain ⟨j,hj⟩ := P.row_mem hc h true
  exact P.basis_hubs hc _ _ hi hj _ (fun _ _ => trivial)

theorem basis_skip (hc : ¬Arrange.mixed P.D F C) (h : P.BothRows C) (hw : ¬P.Slim C)
    (e : Kind.K33.Edge) : Nonempty (P.Basis C (fun i => e≠i)) := by
  obtain ⟨i,hi,hi'⟩ := P.second_mem hc h hw false e.1
  obtain ⟨j,hj,hj'⟩ := P.second_mem hc h hw true e.2
  apply P.basis_hubs hc _ _ hi hj
  rintro u hu rfl
  exact hu.elim hi'.symm hj'.symm

theorem wide_grant (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N)
    (h : P.BothRows C) (g : P.BothRows N) (hw : ¬P.Slim N) : P.CrossGrant C N := by
  obtain ⟨A⟩ := P.basis_plain hc h
  exact P.basis_grant d A (P.basis_skip hn g hw)

#print axioms wide_grant
end Plan
end
end Kuratowski.OnePart
