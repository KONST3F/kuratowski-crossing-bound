import Kuratowski.MarkedFunds
import Kuratowski.TripodPayment

/-! Disjoint one-owner payments. For a fixed exterior component the
tripod receipts cannot be confused with ordinary path receipts: a path
has exactly two touched core vertices, a tripod has three. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}


namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (C : P.Com) (B : Physical P.D)

abbrev requires (r : P.Key C) :=
  required P.D F C (P.tree C) (P.a C) r

def debit : P.Key C → List E
  | .inl l => P.old B (.inl ⟨C,l⟩)
  | .inr _ => []

theorem debit_old (r : P.Key C) : ∀ e∈P.debit C B r, e∈P.D.edges := by
  rcases r with l|r
  · exact B.paid_old _ _ _
  · simp [debit]

theorem debit_paid (r : P.Key C) (h : ¬Exceptional P.D ((P.alloc C).trace r)) :
    Settles G P.D.edges ((P.alloc C).trace r) (P.debit C B r) := by
  rcases r with l|r
  · exact P.settles B (.inl ⟨C,l⟩) h
  · obtain ⟨s,t,L⟩ := Link.request (P.alloc C) (.inr r)
    exact plain_payment s t L h

theorem path_zone (r : P.Key C) : (P.alloc C).trace r ⊆ P.zone (.inl C) := by
  obtain ⟨s,t,L,eq,h,_⟩ := (P.alloc C).link r
  rw [← eq]; exact h

theorem path_hit (r : P.Key C) : ((P.alloc C).trace r).Nonempty := by
  apply Finset.Nonempty.mono ((P.alloc C).contains r)
  rcases r with l|r
  · exact Finset.singleton_nonempty _
  · obtain ⟨e,f,ef,_⟩ := r.property
    change r.val.Nonempty
    rw [ef]
    exact Finset.insert_nonempty _ _

theorem extra_regular (e : P.Extra) : ¬Exceptional P.D {e.val} := by
  cases k
  · exact id
  intro h
  obtain ⟨s,p,l⟩ := Six.bank_norm h
  rcases Six.touch_link l (P.lo e).property (Six.touch_start (P.extra_link e)) with h|h
  · exact branch_not_mark P.D ⟨_,h.symm⟩ (P.lo_mark e)
  · exact branch_not_mark P.D ⟨_,h.symm⟩ (P.lo_mark e)

theorem triple_cells :
    ∃ S : {r : P.Key C // Exceptional P.D ((P.alloc C).trace r)} ↪ Finset E,
      ∀ r, IsKuratowski G (S r) ∧ (P.alloc C).trace r.val ⊆ S r \ P.D.edges ∧
        S r \ P.D.edges ⊆ P.zone (.inl C) ∧
        (∀ x y,¬Link P.D x y (S r \ P.D.edges)) ∧
        ∀ w : E → ℕ, (∀ e, 1 ≤ w e) →
          faceValue w (P.requires C r.val) (P.debit C B r.val) ≤ edgeMass w (S r) := by
  cases k
  · exact ⟨⟨fun r => False.elim r.property,fun r _ _ => False.elim r.property⟩,
      fun r => False.elim r.property⟩
  obtain ⟨S,hs⟩ := Six.tripod_payment (P.alloc C) B P.M P.ord P.conn P.simple.1 rfl
  refine ⟨S,?_⟩
  intro r
  obtain ⟨h0,h1,h2,h3,h4⟩ := hs r
  refine ⟨h0,h1,h2,h4,?_⟩
  intro w hw
  have eq : P.debit C B r.val = Six.due B P.M r.val := by cases r.val <;> rfl
  apply one_retained w hw (((P.alloc C).contains _).trans h1) _ (P.debit_old C B _) _
  · obtain ⟨s,p,l⟩ := Six.bank_norm r.property
    rw [eq,Six.due_map,List.length_map]
    by_cases hn : Six.carriers P.M r.val = []
    · simp [hn]
    obtain ⟨_,_,_,_,_,_,hr⟩ := Six.carrier_data (P.alloc C) P.M l hn
    rw [hr]
    exact (Mode.sixNodes _ _ _).1
  · rwa [eq]

#print axioms triple_cells
end Plan
end
end Kuratowski.OnePart
