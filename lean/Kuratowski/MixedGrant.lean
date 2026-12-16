import Kuratowski.MarkedPlan

/-! The exact scope of a mixed/nodal two-part account. Two-terminal
arrivals and the two bipartite routing exclusions are omitted before
any choice of witnesses. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

def Run (C : P.Com) (r : P.Thread) (l : P.Out C) : Prop :=
  (P.target r).val ≠ l.val.val.label.val ∧
  (k=.K33 →
    (∀ i,P.fromSite r=.inr i → P.toSite r≠.inr i) ∧
    ((P.target r).val = (P.a C).label.val →
      ∀ i,P.fromSite r=.inr i → ∀ u v,k.graph.Joins i u v →
        P.D.branch u = (P.a C).label.val → P.D.branch v ≠ l.val.val.label.val))

def MixedGrant (C : P.Com) (r : P.Thread) : Prop :=
  ∃ S : {l : P.Out C // P.Run C r l} ↪ Finset E, ∀ t,
    IsKuratowski G (S t) ∧ S t \ P.D.edges ⊆ P.zone (.inl C) ∪ P.zone (P.componentOf r) ∧
    (S t \ P.D.edges) ∩ P.zone (P.componentOf r) = P.trace r ∧ t.val.val.val.edge.val ∈ S t

end
end Kuratowski.OnePart.Plan
