import Kuratowski.CommonRanks
import Kuratowski.CommonCheck5
import Kuratowski.CommonCheck6
import Kuratowski.CommonContact
import Kuratowski.CommonSpecial

/-! Payment of a crossing with a common marked terminal, including
the support substitution and the exceptional bipartite tripod. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Pass.Common
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

private theorem checked (e : k.Edge) (u v : Site k) : Test e u v := by
  cases k
  · exact five e u v
  · exact six e u v

private theorem from_other (s : P.Thread) (t v : On P.D)
    (hs : (P.source s=t ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=t)) :
    ∃ B : G.Path t.val v.val, B.edges=P.trace s ∧ Outside P.D B ∧
       ∀ z,B.Interior z → P.resident (P.componentOf s) z := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.trace_resident s
  · obtain ⟨B,hb,ho,hr⟩ := P.trace_resident s
    exact ⟨B.reverse,B.reverse_edges.trans hb,Pass.revOut ho,
      fun z hz => hr _ ((B.reverse_interior z).mp hz)⟩

private theorem on_offer (C : P.Com) (s : P.Thread) (t x u v : On P.D)
    (hd : P.componentOf s ≠ .inl C)
    (hs : (P.source s=t ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=t))
    {R : Finset E} (link : Link P.D x.val u.val R) (sub : R ⊆ P.zone (.inl C))
    (ok : Offer P.D x u t v) :
    ∃ S, IsKuratowski G S ∧ S \ P.D.edges = R ∪ P.trace s := by
  obtain ⟨A,hA,hout⟩ := link
  obtain ⟨B,hB,hout',hres⟩ := P.from_other s t v hs
  obtain ⟨cmp,elt,agr⟩ := ok
  have ha := hA.symm ▸ sub
  rw [← hA,← hB]
  apply Pass.resolve_with P.D P.ord x u t v A B hout hout' _ _ cmp elt agr
  · rw [hB]
    exact Disjoint.mono ha (P.trace_zone s) (P.apart hd.symm)
  · intro z hz h
    exact P.resident_apart hd (hres _ h) (outside_inside hout ha hz)

private theorem common_out (a : P.Pick) (C : P.Com) (l m : P.Out C) (s : P.Thread)
    (d : P.componentOf s ≠ .inl C) (pick : a (.inl C)=some m.val.val.edge.val)
    (ht : MarkOf P.D (P.a C).label.val) (v : On P.D)
    (hs : (P.source s=(P.a C).label ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=(P.a C).label))
    (inv : Pass.NotSkipped P.D (P.a C).label m.val.val.label v l.val.val.label) :
    ∃ S, P.MixedProof a (P.out C l) s S := by
  have hm : Arrange.mixed P.D F C := ⟨_,in_labels P.D F C (P.a C),ht⟩
  have lt (n : P.Out C) : (P.a C).label.val < n.val.val.label.val :=
    lt_of_le_of_ne (depart_le P.D F C P.conn hm n.val.val) n.property.symm
  obtain ⟨e,he⟩ := ht
  have ht' := site_mark P.D (P.a C).label he
  rcases alternatives inv (lt m) (lt l) ht' (checked e _ _) with ok|other
  · obtain ⟨S,hS,h⟩ := P.on_offer C s _ _ _ _ d hs (P.trace_link (P.out C l))
      (P.trace_zone (P.out C l)) ok
    exact ⟨S,P.ordinary d.symm hS h⟩
  obtain ⟨R,link,sub,hm,hl,read⟩ := P.common_link C l m inv.xu.symm
  rcases other with ok|sp
  · obtain ⟨S,hS,h⟩ := P.on_offer C s _ _ _ _ d hs link sub ok
    exact ⟨S,P.common_ident C l m R S d pick sub hl read hS h⟩
  obtain ⟨U,hu⟩ := Six.augment P.simple.1 link sub m.val.val.label.property l.val.val.label.property
    (in_labels P.D F C (P.a C)) m.property l.property
  have h := P.common_special C _ _ _ _ s d hs U hu e ht' sp
  exact ⟨_,P.common_ident C l m _ _ d pick hu (U.sub hl) (P.common_tripod C l m hm hl U)
    (h.data 0).1 (h.data 0).2⟩

theorem common_mixed (a : P.Pick) (r s w : P.Thread)
    (d : P.componentOf r≠P.componentOf s) (hw : P.componentOf w=P.componentOf r)
    (pick : a (P.componentOf w)=some (P.edge w)) (ht : MarkOf P.D (P.source r).val) (v : On P.D)
    (hs : (P.source s=P.source r ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=P.source r))
    (inv : Pass.NotSkipped P.D (P.source r) (P.target w) v (P.target r)) :
    ∃ S,P.MixedProof a r s S := by
  rcases r with ⟨C,l⟩|e <;> rcases w with ⟨D,m⟩|f
  · have eq : D=C := Sum.inl.inj hw
    subst D
    exact P.common_out a C l m s d.symm pick ht v hs inv
  · contradiction
  · contradiction
  · have eq : f=e := Sum.inr.inj hw
    subst f
    exact (inv.xu rfl).elim

#print axioms common_mixed
end
end Kuratowski.OnePart.Plan
