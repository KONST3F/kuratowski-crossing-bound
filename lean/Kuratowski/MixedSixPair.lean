import Kuratowski.MixedCredit
import Kuratowski.NodalSparse

/-! A mixed path against a nodal part touching both classes:
at most one carrier is forbidden. When neither class is a singleton,
the rooted basis can be chosen to avoid this carrier. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33)
open Bank
variable {C : P.Com} {r : P.Thread} {i j : Kind.K33.Edge} {s : Bool}
    {x y z : V}

open Pass
attribute [local instance] FiniteWitness.edgeDE

def gap6 (i : Kind.K33.Edge) (j : Site .K33) : Kind.K33.Edge :=
  match j with
  | .inl (.inl a) => (a,i.2)
  | .inl (.inr b) => (i.1,b)
  | .inr _ => i

theorem credit6 (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire i).Interior (P.source r).val) (j : Kind.K33.Edge)
    (ok : allow6 i (P.toSite r) j.1 j.2=true) :
    P.Credit C r (seat P.D false j.1) (seat P.D true j.2) := by
  apply P.credit_pair d ⟨i,hi⟩ (left j.1) (right j.2)
  rw [fromSite,site_mark _ _ hi]
  exact test6 _ _ _ _ ok

theorem gap_avoids (hi : (P.D.wire i).Interior (P.source r).val)
    (t : P.Clients C r) (ne : gap6 i (P.toSite r) ≠ j) :
    allow6 i (P.toSite r) j.1 j.2 = true := by
  have hn := (t.property.2 rfl).1 i (site_mark P.D _ hi)
  cases q : P.toSite r with
  | inl c =>
    rw [q] at ne
    cases c with
    | inl a =>
      simp only [allow6,Bool.or_eq_true,bne_iff_ne]
      exact or_iff_not_imp_left.mpr (fun h g => ne (Prod.ext (not_not.mp h).symm g.symm))
    | inr b =>
      simp only [allow6,Bool.or_eq_true,bne_iff_ne]
      exact or_iff_not_imp_left.mpr (fun h g => ne (Prod.ext g.symm (not_not.mp h).symm))
  | inr h =>
    change (i != h) = true
    exact bne_iff_ne.mpr (fun e => hn (e.symm ▸ q))

theorem mixed_wide (d : P.componentOf r ≠ .inl C) (hc : ¬Arrange.mixed P.D F C)
    (hi : (P.D.wire i).Interior (P.source r).val) (h : P.BothRows C) (hw : ¬P.Slim C) :
    P.MixedGrant C r := by
  obtain ⟨B⟩ := P.basis_skip hc h hw (gap6 i (P.toSite r))
  apply P.mixed_by d (fun t => B.row t.val) (fun _ => (0 : Fin 1))
    (fun t => B.zone _) (fun t => B.contains _)
  · intro t
    exact P.credit6 d hi (B.label t.val) (P.gap_avoids hi t (B.eligible t.val))
      (B.link t.val) (B.zone t.val)
  · exact fun _ _ e _ => Subtype.ext (B.row.injective e)

theorem slim_paid (d : P.componentOf r ≠ .inl C) (hc : ¬Arrange.mixed P.D F C)
    (hi : (P.D.wire i).Interior (P.source r).val) (h : P.Slim C)
    (l : P.Clients C r)
    (avoid : ¬ Via P.D (gap6 i (P.toSite r)) (P.dest l.val) (P.origin C)) :
    P.Credit C r (P.origin C) (P.dest l.val) := by
  obtain ⟨j,hj⟩ := P.slim_via hc h l.val
  have ok := P.gap_avoids (j:=j) hi l (fun e => avoid (e.symm ▸ hj))
  have g : P.Credit C r (P.D.branch (Kind.K33.graph.ends j).1)
      (P.D.branch (Kind.K33.graph.ends j).2) := P.credit6 d hi j ok
  rcases hj with ⟨he,hf⟩|⟨he,hf⟩
  · rw [←he,←hf]
    exact fun {_} l s => g l.symm s
  · rw [←he,←hf]
    exact fun {_} l s => g l s

#print axioms mixed_wide
#print axioms slim_paid
end
end Kuratowski.OnePart.Plan
