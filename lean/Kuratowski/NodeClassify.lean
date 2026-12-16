import Kuratowski.MarkedBudget
import Kuratowski.NodeClear
import Kuratowski.NodeInversion
import Kuratowski.LaneNodal
import WitnessOrdinary
import WitnessParallel
/-! A crossing between two threads is either a permissible request
within a notch, or it receives a two-owner grant. The test uses
actual physical edges and a single protected support choice per
owner. In particular it never charges a pair of legs at the same
destination. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable {α : Type} [DecidableEq α]

variable {P} {U : P.Seating} {A : P.Address α} {st : P.Lanes} {a : P.Pick}

private theorem on_label {C : P.Com} (l : P.Out C) {x : V} (hx : OnCore P.D x)
    (hi : G.Incident l.val.val.edge.val x) : l.val.val.label.val = x := by
  have hn : l.val.val.inner.val ≠ x := fun e => l.val.val.inner.property (e.symm ▸ hx)
  rcases l.val.val.joins with he|he
  · rw [Graph.Incident,he] at hi
    exact hi.resolve_left hn
  · rw [Graph.Incident,he] at hi
    exact hi.resolve_right hn

theorem internal_of_outgoing {r s : P.Thread} (d : r ≠ s)
    (same : P.componentOf r = P.componentOf s) (diff : P.target r ≠ P.target s) :
    P.internal {P.edge r,P.edge s} := by
  have ne := P.edge_inj.ne d
  rcases r with ⟨C,l⟩|e <;> rcases s with ⟨N,m⟩|f
  · have eq : C=N := Sum.inl.inj same
    subst N
    refine ⟨⟨C,⟨_,⟨_,_,rfl,ne,⟨.inr l.val,rfl⟩,⟨.inr m.val,rfl⟩,?_⟩⟩⟩,rfl⟩
    exact fun _ hx hi hj => diff (Subtype.ext ((on_label (P:=P) l hx hi).trans
      (on_label (P:=P) m hx hj).symm))
  · contradiction
  · contradiction
  · exact (d (congrArg Sum.inr (Sum.inr.inj same))).elim

private theorem target_separated (sk : A.Sketch U) (hg : A.Good st)
    (ord : U.NodeOrder) (rev : U.Reversed) (common : P.InversionOK A st a)
    {r s : P.Thread} (d : r ≠ s) {i : ℕ} (h : A.Alt st i r s) : P.target r ≠ P.target s := by
  intro eq
  by_cases same : P.source r = P.source s
  · exact sk.parallel hg rev d same eq i h
  rcases (on_iff_branch_or_mark _ _).mp (P.target r).property with ⟨v,hv⟩|hm
  · have ht : P.toSite r = .inl v := site_branch P.D _ hv
    have hu : P.toSite s = .inl v := by rw [toSite,← eq]; exact ht
    exact sk.node_clear ord hg ht hu same h
  · exact (common r s d i h true true eq hm same).1 rfl rfl

private theorem mixed_receipt (sk : A.Sketch U) (hg : A.Good st)
    (common : P.InversionOK A st a) {r s : P.Thread} (d : r ≠ s)
    {i : ℕ} (h : A.Alt st i r s) (diff : P.target r ≠ P.target s)
    (de : P.componentOf r ≠ P.componentOf s)
    (hr : P.marked (P.componentOf r)) (hs : P.marked (P.componentOf s)) :
    ∃ S, P.MixedProof a r s S := by
  have mr := (P.marked_iff r).mp hr
  have ms := (P.marked_iff s).mp hs
  have crossed (rs : P.source r = P.target s) (sr : P.target r = P.source s) : False := by
    have hr' := P.marked_ascends r hr
    rw [rs,sr] at hr'
    exact lt_asymm hr' (P.marked_ascends s hs)
  by_cases d1 : P.source r = P.source s
  · exact (common r s d i h false false d1 mr diff).2 de
  by_cases d2 : P.source r = P.target s
  · exact (common r s d i h false true d2 mr (crossed d2)).2 de
  by_cases d3 : P.target r = P.source s
  · have mx : MarkOf P.D (P.target r).val := by rw [d3]; exact ms
    exact (common r s d i h true false d3 mx (fun e => crossed e d3)).2 de
  exact sk.ordinary hg a r s de mr ms d1 d2 d3 diff ⟨i,h⟩

private theorem as_nodal {r : P.Thread} (h : ¬P.marked (P.componentOf r)) :
    ∃ (C : P.Com) (l : P.Out C), r=P.out C l ∧ ¬Arrange.mixed P.D F C := by
  rcases r with ⟨C,l⟩|e
  · exact ⟨C,l,rfl,h⟩
  · exact (h trivial).elim

private theorem grant_of_meeting (sk : A.Sketch U) (hg : A.Good st) (gap : U.Gaps)
    (common : P.InversionOK A st a) {r s : P.Thread} (d : r ≠ s)
    {i : ℕ} (h : A.Alt st i r s) (diff : P.target r ≠ P.target s)
    (de : P.componentOf r ≠ P.componentOf s) : P.Granted a r s := by
  have valdiff : (P.target r).val ≠ (P.target s).val := fun e => diff (Subtype.ext e)
  by_cases hr : P.marked (P.componentOf r)
  · by_cases hs : P.marked (P.componentOf s)
    · exact .both _ _ hr hs (mixed_receipt sk hg common d h diff de hr hs)
    · obtain ⟨C,l,rfl,hc⟩ := as_nodal hs
      exact .right _ C l hr hc (sk.run gap hg hc h valdiff)
  obtain ⟨C,l,rfl,hc⟩ := as_nodal hr
  by_cases hs : P.marked (P.componentOf s)
  · exact .left C l _ hc hs (sk.run gap hg hc (h.reversed d) valdiff.symm)
  obtain ⟨N,m,rfl,hn⟩ := as_nodal hs
  exact .neither C N l m hc hn valdiff

variable (P)
theorem classified (sk : A.Sketch U) (hg : A.Good st) (ord : U.NodeOrder)
    (gap : U.Gaps) (rev : U.Reversed) (a : P.Pick) (common : P.InversionOK A st a)
    {r s : P.Thread} (d : r ≠ s) {i : ℕ} (h : A.Alt st i r s) :
    P.allowed a {P.edge r,P.edge s} := by
  have diff := target_separated sk hg ord rev common d h
  by_cases de : P.componentOf r=P.componentOf s
  · exact .inl (internal_of_outgoing d de diff)
  · exact .inr ⟨r,s,de,rfl,grant_of_meeting sk hg gap common d h diff de⟩

#print axioms internal_of_outgoing
#print axioms classified
end
end Kuratowski.OnePart.Plan

