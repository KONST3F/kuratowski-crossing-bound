import WitnessStraight
import Kuratowski.MarkedCertificate

/-! A purely geometric acceptance condition for four distinct endpoints.
Only the interactions involving an auxiliary link parallel to one old
branch can require a geometric argument. -/
namespace Kuratowski.OnePart
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Pass
variable [LinearOrder V] {X : Subdivision k.graph G} {a b c d : On X}
theorem Forward.four_match (h : Forward X a b c d) {e f : k.Edge}
    (ord : Arrange.Ordered X)
    (ha : site X a = .inr e) (hc : site X c = .inr f)
    (one : localAt e (site X b) → saves e f (site X d))
    (two : localAt f (site X d) → saves f e (site X b))
    (both : e=f → localAt e (site X b) → localAt f (site X d) →
      Straight e (site X b) (site X d) (b.val < c.val) (b.val < d.val))
    (test : Check e f) : Match X a b c d := by
  by_cases same : e=f ∧ localAt e (site X b) ∧ localAt f (site X d)
  · obtain ⟨rfl,hb,hd⟩ := same
    exact h.straight ord ha hc hb hd (both rfl hb hd)
  · exact h.regular ha hc ⟨distinct_node h.bd,same,one,two⟩ test
end Pass

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem marked_ascends (r : P.Thread) (hr : P.marked (P.componentOf r)) :
    (P.source r).val < (P.target r).val := by
  refine lt_of_le_of_ne ?_ (P.trace_link r).ne
  rcases r with ⟨C,l⟩|e
  · exact depart_le P.D F C P.conn hr l.val.val
  · exact min_le_max (a:=(G.ends e.val).1) (b:=(G.ends e.val).2)

theorem marked_origin (r : P.Thread) (hr : P.marked (P.componentOf r)) :
    ∃ e, P.fromSite r = .inr e := by
  obtain ⟨e,he⟩ := (P.marked_iff r).mp hr
  exact ⟨e,site_mark P.D _ he⟩

theorem pair_matched (pick : P.Pick) (r s : P.Thread) (d : P.componentOf r ≠ P.componentOf s)
    (ok : Pass.Match P.D (P.source r) (P.target r) (P.source s) (P.target s)) :
    ∃ S, P.MixedProof pick r s S := by
  obtain ⟨cmp,he,ha⟩ := ok
  obtain ⟨A,B,hA,hB,ho,ho',hd,hi⟩ := P.separate r s d
  obtain ⟨S,hk,hs⟩ := Pass.resolve_with P.D P.ord _ _ _ _ A B ho ho' hd hi cmp he ha
  rw [hA,hB] at hs
  exact ⟨S,P.ordinary d hk hs⟩

end Plan
end
end Kuratowski.OnePart
