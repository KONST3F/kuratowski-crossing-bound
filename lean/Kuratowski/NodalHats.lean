import Kuratowski.NodalMenus

/-! A selected outgoing path can be extended to a tripod. Its trace
then identifies the outgoing leg once the target label is specified.
For a one-row part this extra label takes only two possible values. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
  FiniteWitness Bank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33) {C N : P.Com}
    {U B : Finset E} {s : Bool}

abbrev origin (C : P.Com) := (P.a C).label.val
abbrev dest {C : P.Com} (l : P.Out C) := l.val.val.label.val
abbrev nodalLine {C : P.Com} (l : P.Out C) := P.trace (.inl ⟨C,l⟩)

theorem line_inj {l m : P.Out C} (h : P.nodalLine l=P.nodalLine m) : l=m :=
  Sum.inl.inj ((P.alloc C).trace.injective h)

theorem leg (l : P.Out C) : Link P.D (P.origin C) (P.dest l) (P.nodalLine l) :=
  P.trace_link (.inl ⟨C,l⟩)

theorem leg_in (l : P.Out C) : P.nodalLine l ⊆ P.zone (.inl C) :=
  P.trace_zone (.inl ⟨C,l⟩)

theorem leg_edge (l : P.Out C) : l.val.val.edge.val ∈ P.nodalLine l :=
  P.trace_contains (.inl ⟨C,l⟩)

structure Hat (l : P.Out C) (U : Finset E) : Prop where
  zone : U ⊆ P.zone (.inl C)
  sub : P.nodalLine l ⊆ U
  no_link : ∀u v, ¬Link P.D u v U
  read : ∀m : P.Out C,P.dest l=P.dest m → P.nodalLine m ⊆ U → l=m

theorem cover_leg (l : P.Out C) {z : V} (hz : z∈footLabels P.D F C)
    (xz : P.origin C≠z) (yz : P.dest l≠z) :
    ∃ U, P.Hat l U ∧ Trip P.D U (TripodAttach.leaves (P.origin C) (P.dest l) z) := by
  have hx : OnCore P.D (P.origin C) := (P.a C).label.property
  have hy : OnCore P.D (P.dest l) := l.val.val.label.property
  have hz' : OnCore P.D z := by
    obtain ⟨f,rfl⟩ := (mem_footLabels P.D F C z).mp hz
    exact f.label.property
  obtain ⟨T,ht⟩ := augment P.simple.1 (P.leg l) (P.leg_in l) hx hy hz xz yz
  refine ⟨_,⟨ht,T.sub,T.not_link hx hy hz' (P.leg l).ne xz yz,?_⟩,Trip.from_fork T⟩
  intro m he sub
  exact P.line_inj (T.decode (P.leg l) (he.symm ▸ P.leg m) sub)

theorem row_cover (h : AllRow P.D F C s) (l : P.Out C) :
    ∃U,P.Hat l U ∧ Trip P.D U (seat P.D s) := by
  obtain ⟨a,ha⟩ := h _ (foot_mem (P.a C))
  obtain ⟨b,hb⟩ := h _ (foot_mem l.val.val)
  change seat P.D s a=P.origin C at ha
  change seat P.D s b=P.dest l at hb
  obtain ⟨p,h₀,h₁⟩ := perm2 (by decide : 2≤3) a b (by
    intro e; exact (P.leg l).ne (ha.symm.trans (e ▸ hb)))
  change p 0=a at h₀
  change p 1=b at h₁
  rw [← h₀] at ha
  rw [← h₁] at hb
  obtain ⟨U,hu,ht⟩ := P.cover_leg l (all_row_full P.conn h (p 2))
    (ha ▸ seat_ne P.D s p (by decide : (0 : Fin 3)≠2))
    (hb ▸ seat_ne P.D s p (by decide : (1 : Fin 3)≠2))
  refine ⟨U,hu,ht.row p ?_⟩
  intro i
  fin_cases i
  · exact ha.symm
  · exact hb.symm
  · rfl

theorem row_origin (h : AllRow P.D F C s) :
    ∃ p : Perm3,seat P.D s (p 0)=P.origin C := by
  obtain ⟨a,ha⟩ := h _ (foot_mem (P.a C))
  exact ⟨Equiv.swap 0 a,(congrArg (seat P.D s) (Equiv.swap_apply_left _ _)).trans ha⟩

theorem row_equal (h : AllRow P.D F C s) (g : AllRow P.D F N s) :
    P.origin C=P.origin N := by
  apply common_departure
  ext x
  constructor
  · intro hx; obtain ⟨i,rfl⟩ := h _ hx; exact all_row_full P.conn g i
  · intro hx; obtain ⟨i,rfl⟩ := g _ hx; exact all_row_full P.conn h i

def bit (s : Bool) (p : Perm3) (x : V) : Fin 2 :=
  if x=seat P.D s (p 1) then 0 else 1

theorem read_bit (h : AllRow P.D F C s) {p : Perm3}
    (hp : seat P.D s (p 0)=P.origin C) (l : P.Out C) :
    P.dest l = if P.bit s p (P.dest l)=0 then seat P.D s (p 1) else seat P.D s (p 2) := by
  by_cases hx : P.dest l=seat P.D s (p 1)
  · simp [bit,hx]
  have hi : P.bit s p (P.dest l)=1 := by rw [bit,ite_eq_right hx]
  rw [hi,ite_eq_right (by decide : (1 : Fin 2)≠0)]
  obtain ⟨i,hi⟩ := h _ (foot_mem l.val.val)
  change seat P.D s i=P.dest l at hi
  rcases three_cases p i with rfl|rfl|rfl
  · exact ((P.leg l).ne (hp.symm.trans hi)).elim
  · exact (hx hi.symm).elim
  · exact hi.symm

theorem same_bit (h : AllRow P.D F C s) (g : AllRow P.D F N s)
    {p : Perm3} (hp : seat P.D s (p 0)=P.origin C)
    {l : P.Out C} {m : P.Out N}
    (he : P.bit s p (P.dest l)=P.bit s p (P.dest m)) : P.dest l=P.dest m := by
  have hr := P.read_bit h hp l
  rw [he] at hr
  exact hr.trans (P.read_bit g (hp.trans (P.row_equal h g)) m).symm

#print axioms row_cover
#print axioms same_bit
end
end Kuratowski.OnePart.Plan
