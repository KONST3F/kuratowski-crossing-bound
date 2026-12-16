import Kuratowski.MixedLedger

/-! The two exceptional policies need either two choices on each
three-labelled trace, or a single choice for just one target. The
third arm is not prescribed: a complete trace determines the paid
path by its two labels, and ordinary path payments have a different
number of contacts. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

variable {C : P.Com} {r : P.Thread} {n : ℕ}

def Third (C : P.Com) (r : P.Thread) (x y z : V) (n : ℕ) : Prop :=
  ∀ {A : Finset E} (U : Fork P.D x y z A), U.tree.trace ⊆ P.zone (.inl C) →
      Payout P.D (P.trace r ∪ U.tree.trace) n

def Extended (C : P.Com) (r : P.Thread) (l : P.Out C) (T : Finset E) (n : ℕ) : Prop :=
  T ⊆ P.zone (.inl C) ∧ (P.alloc C).trace (.inl l) ⊆ T ∧
  Payout P.D (P.trace r ∪ T) n ∧ (∀ x y,¬Link P.D x y T) ∧
  ∀ l' : P.Out C, l.val.val.label.val=l'.val.val.label.val →
    (P.alloc C).trace (.inl l') ⊆ T → l=l'

theorem extension (l : P.Out C) {z : V} (hz : z∈footLabels P.D F C)
    (xz : (P.a C).label.val ≠ z) (yz : l.val.val.label.val≠z)
    (offer : P.Third C r (P.a C).label.val l.val.val.label.val z n) :
    ∃ T,P.Extended C r l T n := by
  have p := Link.outgoing (P.alloc C) l
  obtain ⟨U,hu⟩ := augment P.simple.1 p (P.trace_zone (.inl ⟨C,l⟩))
    (P.a C).label.property l.val.val.label.property hz xz yz
  obtain ⟨f,rfl⟩ := (mem_footLabels _ _ _ _).mp hz
  refine ⟨_,hu,U.sub,offer U hu,U.not_link (P.a C).label.property l.val.val.label.property
    f.label.property p.ne xz yz,?_⟩
  intro l' he hs
  have q := Link.outgoing (P.alloc C) l'
  rw [←he] at q
  exact Sum.inl.inj ((P.alloc C).trace.injective (U.decode p q hs))

theorem double_grant (d : P.componentOf r ≠ .inl C)
    (hcard : (footLabels P.D F C).card ≤ 3)
    (offer : ∀ i : P.Clients C r, ∀ z ∈ footLabels P.D F C,
      (P.a C).label.val≠z → i.val.val.val.label.val≠z →
      P.Third C r (P.a C).label.val i.val.val.val.label.val z 2) :
    P.MixedGrant C r := by
  let S := (footLabels P.D F C).erase (P.a C).label.val
  have hn : S.card=2 := by
    have := three_labels P.D F C P.conn
    unfold S
    rw [Finset.card_erase_of_mem (foot_mem _)]
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  have he : S=({a,b} : Finset V) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    · rw [hn,Finset.card_pair ab]
  let t (i : P.Clients C r) := i.val.val.val.label.val
  have ht (i : P.Clients C r) : t i = a ∨ t i = b := by
    have h : t i∈S := Finset.mem_erase.mpr ⟨i.val.property,foot_mem _⟩
    simpa [he] using h
  have hel (i : P.Clients C r) : ∃ T,P.Extended C r i.val T 2 := by
    obtain ⟨z,hz,hne⟩ : ∃ z ∈ S, t i ≠ z :=
      (ht i).elim (fun h => ⟨b,hb,h ▸ ab⟩) (fun h => ⟨a,ha,h ▸ ab.symm⟩)
    obtain ⟨hx,hz⟩ := Finset.mem_erase.mp hz
    exact P.extension i.val hz hx.symm hne (offer i z hz hx.symm hne)
  choose T hT using hel
  let bit (i : P.Clients C r) : Fin 2 := if t i=a then 0 else 1
  apply P.mixed_by d T bit (fun i => (hT i).1)
    (fun i => (hT i).2.1 (P.trace_contains (.inl ⟨C,i.val⟩))) (fun i => (hT i).2.2.1)
  intro i j h e
  have ht' : t i=t j := by
    rcases ht i with hi|hi <;> rcases ht j with hj|hj
    · exact hi.trans hj.symm
    · simp [bit,hi,hj,ab.symm] at e
    · simp [bit,hi,hj,ab.symm] at e
    · exact hi.trans hj.symm
  exact Subtype.ext ((hT i).2.2.2.2 _ ht' (h.symm ▸ (hT j).2.1))

theorem single_grant (d : P.componentOf r ≠ .inl C)
    (b : V) (free : ∀ i : P.Clients C r,i.val.val.val.label.val≠b →
      P.Credit C r (P.a C).label.val i.val.val.val.label.val)
    (offer : ∀ i : P.Clients C r,i.val.val.val.label.val=b →
      ∃ z ∈ footLabels P.D F C,(P.a C).label.val≠z ∧ b≠z ∧
      P.Third C r (P.a C).label.val b z 1) :
    P.MixedGrant C r := by
  let A (i : P.Clients C r) := (P.alloc C).trace (.inl i.val)
  let t (i : P.Clients C r) := i.val.val.val.label.val
  have hel (i : P.Clients C r) : ∃ T,T ⊆ P.zone (.inl C) ∧ A i ⊆ T ∧
      Payout P.D (P.trace r ∪ T) 1 ∧
      ((t i=b ∧ P.Extended C r i.val T 1) ∨ (t i ≠ b ∧ A i=T)) := by
    by_cases h : t i=b
    · obtain ⟨z,hz,hx,hy,u⟩ := offer i h
      rw [←h] at hy u
      obtain ⟨T,ht⟩ := P.extension i.val hz hx hy u
      exact ⟨T,ht.1,ht.2.1,ht.2.2.1,.inl ⟨h,ht⟩⟩
    have hs : A i ⊆ P.zone (.inl C) := P.trace_zone (.inl ⟨C,i.val⟩)
    exact ⟨_,hs,Finset.Subset.refl _,free i h (Link.outgoing _ _) hs,.inr ⟨h,rfl⟩⟩
  choose T hT using hel
  apply P.mixed_by d T (fun _ => (0 : Fin 1)) (fun i => (hT i).1)
    (fun i => (hT i).2.1 (P.trace_contains (.inl ⟨C,i.val⟩))) (fun i => (hT i).2.2.1)
  intro i j h _
  rcases (hT i).2.2.2 with ⟨a,g⟩|⟨_,g⟩ <;> rcases (hT j).2.2.2 with ⟨b,f⟩|⟨_,f⟩
  · exact Subtype.ext (g.2.2.2.2 _ (a.trans b.symm) (h.symm ▸ f.2.1))
  · have l : Link P.D (P.a C).label.val _ (A j) := Link.outgoing _ j.val
    rw [f,←h] at l
    exact (g.2.2.2.1 _ _ l).elim
  · have l : Link P.D (P.a C).label.val _ (A i) := Link.outgoing _ i.val
    rw [g,h] at l
    exact (f.2.2.2.1 _ _ l).elim
  · exact Subtype.ext (Sum.inl.inj ((P.alloc C).trace.injective (g.trans (h.trans f.symm))))

#print axioms double_grant
#print axioms single_grant
end
end Kuratowski.OnePart.Plan
