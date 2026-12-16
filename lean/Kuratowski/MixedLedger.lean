import Kuratowski.MixedGrant
import Kuratowski.NodalFive

/-! Payment of a fixed mixed thread against all the legs of a different
nodal part. The private key read from a support is its restriction to
the nodal piece together with (only for double offers) a single bit. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

variable {C : P.Com} {r : P.Thread}

abbrev Clients (C : P.Com) (r : P.Thread) := {l : P.Out C // P.Run C r l}

theorem mixed_by (d : P.componentOf r ≠ .inl C)
    (T : P.Clients C r → Finset E) {n : ℕ} (u : P.Clients C r → Fin n)
    (hs : ∀ i, T i ⊆ P.zone (.inl C))
    (he : ∀ i, i.val.val.val.edge.val ∈ T i)
    (pay : ∀ i,Payout P.D (P.trace r ∪ T i) n)
    (recover : ∀ i j,T i=T j → u i=u j → i=j) : P.MixedGrant C r := by
  let f i := (pay i).take (u i)
  have cut (i : P.Clients C r) :
      (P.trace r ∪ T i) ∩ P.zone (.inl C) = T i ∧
      (P.trace r ∪ T i) ∩ P.zone (P.componentOf r) = P.trace r := by
    constructor
    · ext e
      rw [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left (fun g =>
        Finset.disjoint_left.mp (P.apart d) (P.trace_zone r g) h.2),
        fun h => ⟨.inr h,hs _ h⟩⟩
    · ext e
      rw [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right (fun g =>
        Finset.disjoint_left.mp (P.apart d) h.2 (hs _ g)),
        fun h => ⟨.inl h,P.trace_zone r h⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨eq,h⟩ := (pay i).distinguish (pay j) e
    exact recover _ _ (by rw [←(cut i).1,eq,(cut j).1]) h
  refine ⟨⟨f,inj⟩,fun i => ?_⟩
  obtain ⟨hk,ho⟩ := (pay i).data (u i)
  have sub : P.trace r ∪ T i ⊆ f i := by rw [←ho]; exact Finset.sdiff_subset
  refine ⟨hk,?_,?_,sub (Finset.mem_union_right _ (he _))⟩
  · rw [show (Function.Embedding.mk f inj) i = (pay i).take (u i) from rfl,ho,Finset.union_comm]
    exact Finset.union_subset_union (hs i) (P.trace_zone r)
  · rw [show (Function.Embedding.mk f inj) i = (pay i).take (u i) from rfl,ho]
    exact (cut i).2

def Credit (C : P.Com) (r : P.Thread) (x y : V) : Prop :=
  ∀ {T : Finset E},Link P.D x y T → T ⊆ P.zone (.inl C) → Payout P.D (P.trace r ∪ T) 1

theorem credit_symm {x y : V} (h : P.Credit C r x y) : P.Credit C r y x :=
  fun l s => h l.symm s

theorem reach_grant (d : P.componentOf r ≠ .inl C)
    (reach : Reach (footLabels P.D F C) (P.a C).label.val (P.Credit C r)) :
    P.MixedGrant C r := by
  obtain ⟨t,ht⟩ := rooted_bank (P.tree C) (chord P.D) (a:=P.a C) reach
  apply P.mixed_by d (fun i => t i.val) (fun _ => (0 : Fin 1))
    (fun i => (ht _).2.1) (fun i => (ht _).1)
  · intro i
    obtain ⟨_,hs,_,h,hL,_⟩ := ht i.val
    exact h hL.symm hs
  · exact fun _ _ h _ => Subtype.ext (t.injective h)

theorem credit_grant (d : P.componentOf r ≠ .inl C)
    (h : ∀ i : P.Clients C r,P.Credit C r (P.a C).label.val i.val.val.val.label.val) :
    P.MixedGrant C r := by
  apply P.mixed_by d (fun i => (P.alloc C).trace (.inl i.val)) (fun _ => (0 : Fin 1))
    (fun i => P.trace_zone (.inl ⟨C,i.val⟩)) (fun i => P.trace_contains (.inl ⟨C,i.val⟩))
  · exact fun i => h i (Link.outgoing _ _) (P.trace_zone (.inl ⟨C,i.val⟩))
  · exact fun _ _ e _ => Subtype.ext (Sum.inl.inj ((P.alloc C).trace.injective e))

#print axioms mixed_by
#print axioms reach_grant
#print axioms credit_grant
end
end Kuratowski.OnePart.Plan
