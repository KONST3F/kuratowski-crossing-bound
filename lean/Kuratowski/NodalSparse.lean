import Kuratowski.NodalRows

/-! If each part has a unique terminal of one class, their anchors
are those terminals. Two standard paths either replace distinct
branches or approach a common branch in opposite directions. The
latter case has its own double-tripod support, unambiguously
distinguished from every two-path support. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
  FiniteWitness Bank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33) {C N : P.Com}
    {U B : Finset E} {s : Bool}

theorem slim_opposite (h : P.Slim C) {x : V} (hx : x∈footLabels P.D F C)
    (hne : P.origin C≠x) : shade P.D x= !shade P.D (P.origin C) := by
  have hh : shade P.D x ≠ shade P.D (P.origin C) := fun he => hne (h.2 _ hx he).symm
  cases h₁ : shade P.D x <;> cases h₂ : shade P.D (P.origin C) <;> simp_all only [Bool.not_true,
    Bool.not_false,ne_eq,not_true_eq_false]

theorem slim_via (hc : ¬Arrange.mixed P.D F C) (h : P.Slim C) (l : P.Out C) :
    ∃i, Via P.D i (P.dest l) (P.origin C) :=
  Via.opposite (nodal P.D F C hc l.val.val) (nodal P.D F C hc (P.a C))
    (fun e => l.property (h.2 _ (foot_mem l.val.val) e))

theorem slim_third (hc : ¬Arrange.mixed P.D F C) (h : P.Slim C) (l : P.Out C)
    (hs : shade P.D (P.origin C)=s) {b : Fin 3} (hb : seat P.D (!s) b=P.dest l) :
    ∃e : Fin 3, b≠e ∧ ∃T, P.Hat l T ∧
       Trip P.D T (TripodAttach.leaves (P.origin C) (P.dest l) (seat P.D (!s) e)) := by
  have third : ∃z∈footLabels P.D F C,P.origin C≠z ∧ P.dest l≠z := by
    by_contra hn
    have sub : footLabels P.D F C ⊆ {P.origin C,P.dest l} := by
      intro z hz
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr fun h₁ => by_contra fun h₂ => hn ⟨z,hz,Ne.symm h₁,Ne.symm h₂⟩
    have hcard := (three_labels P.D F C P.conn).trans (Finset.card_le_card sub)
    rw [Finset.card_pair (P.leg l).ne] at hcard
    omega
  obtain ⟨z,hz,h₁,h₂⟩ := third
  have hsh := P.slim_opposite h hz h₁
  rw [hs] at hsh
  obtain ⟨e,rfl⟩ := by_shade hc hz hsh
  exact ⟨e,fun he => h₂ (hb.symm.trans (congrArg _ he)),P.cover_leg l hz h₁ h₂⟩

def SparseMark (N : P.Com) (l : P.Out C) (U : Finset E) :=
  P.nodalLine l=U ∨ P.Hat l U ∧ P.dest l=P.origin N

theorem marked_zone {l : P.Out C} (h : P.SparseMark N l U) : U ⊆ P.zone (.inl C) := by
  rcases h with rfl|h
  · exact P.leg_in _
  · exact h.1.zone

theorem marked_edge {l : P.Out C} (h : P.SparseMark N l U) :
    l.val.val.edge.val ∈ U := by
  rcases h with rfl|h
  · exact P.leg_edge _
  · exact h.1.sub (P.leg_edge _)

theorem marked_decode {l m : P.Out C} (h : P.SparseMark N l U) (g : P.SparseMark N m B)
    (e : U=B) : l=m := by
  subst B
  rcases h with rfl|⟨h,hh⟩ <;> rcases g with g|⟨g,hg⟩
  · exact P.line_inj g.symm
  · exact (g.no_link _ _ (P.leg l)).elim
  · exact (h.no_link _ _ (g ▸ P.leg m)).elim
  · exact h.read _ (hh.trans hg.symm) g.sub

theorem slim_reverse (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N)
    (h : P.Slim C) (g : P.Slim N)
    (l : P.Out C) (r : P.Out N) (he : P.dest l=P.origin N) (hf : P.dest r=P.origin C) :
    ∃ U B, P.SparseMark N l U ∧ P.SparseMark C r B ∧ Payout P.D (U∪B) 1 := by
  let s := shade P.D (P.origin C)
  have hs : shade P.D (P.origin N)= !s := by
    rw [← he]; exact P.slim_opposite h (foot_mem l.val.val) (P.leg l).ne
  obtain ⟨a,ha⟩ := by_shade (s:=s) hc (foot_mem (P.a C)) rfl
  obtain ⟨b,hb⟩ := by_shade hn (foot_mem (P.a N)) hs
  change seat P.D s a=P.origin C at ha
  change seat P.D (!s) b=P.origin N at hb
  obtain ⟨e,hbe,U,hU,hu⟩ := P.slim_third (s:=s) hc h l rfl (hb.trans he.symm)
  obtain ⟨c,hac,B,hB,hv⟩ := P.slim_third hn g r hs (b:=a)
    (by rw [Bool.not_not]; exact ha.trans hf.symm)
  rw [he,← ha,← hb] at hu
  rw [hf,← hb,← ha,Bool.not_not] at hv
  exact ⟨U,B,.inr ⟨hU,he⟩,.inr ⟨hB,hf⟩,Trip.reversed d hac hbe hu hU.zone hv hB.zone⟩

theorem sparse_choice (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N)
    (h : P.Slim C) (g : P.Slim N) (z : P.Clash C N) :
    ∃ U B, P.SparseMark N z.val.1 U ∧ P.SparseMark C z.val.2 B ∧ Payout P.D (U∪B) 1 := by
  obtain ⟨⟨l,r⟩,hd⟩ := z
  change P.dest l≠P.dest r at hd
  obtain ⟨i,hi⟩ := P.slim_via hc h l
  obtain ⟨j,hj⟩ := P.slim_via hn g r
  by_cases eq : i=j
  · subst j
    apply P.slim_reverse d hc hn h g l r
    · rcases hi with ⟨p,q⟩|⟨p,q⟩ <;> rcases hj with ⟨u,v⟩|⟨u,v⟩ <;> grind
    · rcases hi with ⟨p,q⟩|⟨p,q⟩ <;> rcases hj with ⟨u,v⟩|⟨u,v⟩ <;> grind
  · exact ⟨_,_,.inl rfl,.inl rfl,P.pair_paths d eq (over_via hi (P.leg l))
      (over_via hj (P.leg r)) (P.leg_in l) (P.leg_in r)⟩

theorem sparse_grant (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N)
    (h : P.Slim C) (g : P.Slim N) : P.CrossGrant C N := by
  choose L R hL hR pay using P.sparse_choice d hc hn h g
  exact P.grant_by C N d L R (fun _ => (0 : Fin 1))
    (fun z => P.marked_zone (hL z)) (fun z => P.marked_zone (hR z))
    (fun z => P.marked_edge (hL z)) (fun z => P.marked_edge (hR z)) pay
    (fun z z' e f _ => Subtype.ext (Prod.ext (P.marked_decode (hL z) (hL z') e)
      (P.marked_decode (hR z) (hR z') f)))

#print axioms sparse_grant
end
end Kuratowski.OnePart.Plan
