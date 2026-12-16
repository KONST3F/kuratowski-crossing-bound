import Kuratowski.MixedSixPair
import Kuratowski.MixedSixMarks

/-! A sparse nodal part has only one departure class representative.
The unique unavailable ordinary carrier has the mixed target at
one endpoint. The arrival rule excludes that endpoint on the paying
leg; the nonlocal case then uses exactly one three-arm payment. -/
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

attribute [local instance] FiniteWitness.edgeDE
variable {a b c : Fin 3}

theorem mixed_slim_marks (d : P.componentOf r ≠ .inl C)
    (hc : ¬Arrange.mixed P.D F C) (h : P.Slim C)
    (hi : (P.D.wire i).Interior (P.source r).val) (hj : (P.D.wire j).Interior (P.target r).val) :
    P.MixedGrant C r := by
  apply P.credit_grant d
  intro t
  have ne : i≠j := by
    intro eq;subst j
    exact (t.property.2 rfl).1 i (site_mark P.D _ hi) (site_mark P.D _ hj)
  obtain ⟨u,hu⟩ := P.slim_via hc h t.val
  have ok : Pass.allow6 i (P.toSite r) u.1 u.2=true := by
    rw [toSite,site_mark _ _ hj,Pass.allow6]
    exact bne_iff_ne.mpr ne
  have g : P.Credit C r (P.D.branch (Kind.K33.graph.ends u).1)
      (P.D.branch (Kind.K33.graph.ends u).2) := P.credit6 d hi u ok
  change P.Credit C r (P.origin C) (P.dest t.val)
  rcases hu with ⟨he,hf⟩|⟨he,hf⟩
  · rw [←he,←hf]
    exact fun {_} l s => g l.symm s
  · rw [←he,←hf]
    exact fun {_} l s => g l s

theorem host6_join (s : Bool) (a b : Fin 3) :
    Kind.K33.graph.Joins (host6 s a b) (bank s a) (bank (!s) b) := by
  cases s
  · exact .inl rfl
  · exact .inr rfl

theorem host6_gap (s : Bool) (a b c : Fin 3) :
    gap6 (host6 s a b) (.inl (bank s c))=host6 s c b := by cases s <;> rfl

theorem mixed_slim_nodes (d : P.componentOf r ≠ .inl C)
    (hc : ¬Arrange.mixed P.D F C) (h : P.Slim C)
    (hi : (P.D.wire (host6 s a b)).Interior (P.source r).val)
    (ht : seat P.D s c=(P.target r).val) : P.MixedGrant C r := by
  let i := host6 s a b
  let hole := gap6 i (P.toSite r)
  have link : Via P.D hole (P.target r).val (seat P.D (!s) b) := by
    have hu : P.D.branch (bank s c)=(P.target r).val := ht
    unfold hole i
    rw [toSite,site_branch _ _ hu,host6_gap,←ht]
    cases s
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have classify (l : P.Clients C r)
      (e : Via P.D hole (P.dest l.val) (P.origin C)) :
      P.origin C = (P.target r).val ∧ P.dest l.val = seat P.D (!s) b := by
    have hh : (P.target r).val ≠ P.dest l.val := l.property.1
    rcases e with ⟨a,b⟩|⟨a,b⟩ <;> rcases link with ⟨u,v⟩|⟨u,v⟩ <;> grind
  by_cases anchor : P.origin C=(P.target r).val
  · apply P.single_grant d (seat P.D (!s) b)
    · intro l hl A L S
      exact P.slim_paid d hc hi h l (fun e => hl (classify l e).2) L S
    intro l hl
    have ac : a≠c := by
      intro e; subst c
      exact (l.property.2 rfl).2 anchor.symm _ (site_mark P.D _ hi)
        _ _ (host6_join s a b) (ht.trans anchor.symm) hl.symm
    have sh : shade P.D (P.origin C)=s := by rw [anchor,←ht,shaded]
    obtain ⟨t,mt,bt⟩ : ∃ t, seat P.D (!s) t ∈ footLabels P.D F C ∧ b≠t := by
      by_contra hn
      have sub : footLabels P.D F C ⊆ {P.origin C, P.dest l.val} := by
        intro z hz
        rw [Finset.mem_insert,Finset.mem_singleton]
        by_cases ez : z=P.origin C
        · exact .inl ez
        have sz := P.slim_opposite h hz (Ne.symm ez)
        rw [sh] at sz
        obtain ⟨t,rfl⟩ := by_shade hc hz sz
        have eq : b=t := by_contra fun ne => hn ⟨t,hz,ne⟩
        exact .inr ((congrArg (seat P.D (!s)) eq.symm).trans hl.symm)
      have le := (three_labels P.D F C P.conn).trans (Finset.card_le_card sub)
      rw [Finset.card_pair (P.leg l.val).ne] at le
      omega
    refine ⟨_,mt,?_,fun e => bt (seat_inj e),?_⟩
    · intro eq
      have q := (congrArg (shade P.D) eq.symm).trans sh
      rw [shaded] at q
      cases s <;> contradiction
    · change P.Third C r (P.origin C) _ _ 1
      rw [anchor,←ht]
      intro A U hs
      exact P.mixed_special d hi ht ac bt U hs
  apply P.credit_grant d
  intro l A L S
  exact P.slim_paid d hc hi h l (fun e => anchor (classify l e).1) L S

theorem mixed_six (d : P.componentOf r ≠ .inl C)
    (hc : ¬Arrange.mixed P.D F C) (hr : MarkOf P.D (P.source r).val) :
    P.MixedGrant C r := by
  obtain ⟨i,hi⟩ := hr
  by_cases h : P.BothRows C
  · by_cases slim : P.Slim C
    · rcases (on_iff_branch_or_mark _ _).mp (P.target r).property with ⟨c,ht⟩|⟨j,hj⟩
      · obtain ⟨a,b⟩ := i
        cases c with
        | inl c => exact P.mixed_slim_nodes (s:=false) (a:=a) (b:=b) (c:=c) d hc slim hi ht
        | inr c => exact P.mixed_slim_nodes (s:=true) (a:=b) (b:=a) (c:=c) d hc slim hi ht
      · exact P.mixed_slim_marks d hc slim hi hj
    exact P.mixed_wide d hc hi h slim
  unfold BothRows at h
  obtain ⟨s,hs⟩ := not_forall.mp h
  exact P.mixed_row d hi (not_not.mp hs)

#print axioms mixed_six
end
end Kuratowski.OnePart.Plan
