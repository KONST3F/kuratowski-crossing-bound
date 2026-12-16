import Kuratowski.RoomUniqueness
import Kuratowski.GraftPrivate
import GraftWorkroomBill

/-! Discharge the sum of all face bills using a globally injective
map into the two physical-payment pools. -/
namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable {P : Plan G F k} (M : P.Mounted) (st : P.Lanes)

theorem raw_allowed (a : P.Pick) (hr : M.U.Returns)
    (thread : ∀ t u, t ≠ u → ∀ i, M.address.Alt st i t u → P.allowed a {P.edge t,P.edge u})
    {i : ℕ} (u v : P.RoomJob i) (hd : P.jobEdge i u ≠ P.jobEdge i v)
    (x : M.rawAlt st i u v) (y : M.rawAlt st i v u) :
    P.allowed a {(P.jobEdge i u).val,(P.jobEdge i v).val} := by
  rcases u with u|u
  · rcases v with v|v
    · have h : u.val ≠ v.val := fun e => hd (congrArg (fun t => P.jobEdge i (.inl t)) (Subtype.ext e))
      exact thread u.val v.val h i (M.public_alt st u v x)
    · rw [Finset.pair_comm]
      exact Or.inl (M.private_internal hr st i v.val v.property (.inl u) hd.symm y)
  · exact Or.inl (M.private_internal hr st i u.val u.property v hd x)

variable [Fintype E]

theorem voucher_allowed (a : P.Pick) (hr : M.U.Returns)
    (thread : ∀ t u, t ≠ u → ∀ i, M.address.Alt st i t u → P.allowed a {P.edge t,P.edge u})
    (p : M.Crossing st) : P.allowed a (M.voucher st p) := by
  rcases p with ⟨r,p⟩
  obtain ⟨hp,ha⟩ := M.crossing_data st p
  exact M.raw_allowed st a hr thread (M.jobAt st r p.val.1) (M.jobAt st r p.val.2)
    ((P.jobEdge_inj _).ne ((M.jobAt st r).injective.ne hp.ne)) ((M.job_alt st r _ _).mp ha)
      ((M.job_alt st r _ _).mp (M.flip_alt st r ha))

theorem pool_bound (a : P.Pick) (hg : M.address.Good st)
    (allowed : ∀ p : M.Crossing st, P.allowed a (M.voucher st p)) (w : E → ℕ) :
    (∑ p : M.Crossing st,edgeMass w (M.voucher st p)) ≤ P.roomCost a w := by
  let read : P.InsidePair ⊕ P.OutsidePair a → Finset E := Sum.elim Subtype.val Subtype.val
  have one (p : M.Crossing st) : ∃ q, read q = M.voucher st p := by
    rcases allowed p with h|h
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    · exact ⟨.inr ⟨_,h⟩,rfl⟩
  choose B hB using one
  have inj : Function.Injective B := by
    intro p q e
    exact M.voucher_inj st hg ((hB p).symm.trans ((congrArg read e).trans (hB q)))
  have eq : P.roomCost a w = ∑ q,edgeMass w (read q) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [eq]
  exact sum_vouchers Finset.univ (fun q => edgeMass w (read q)) _ B
    (fun _ => Finset.mem_univ _) inj (fun p => by rw [hB p])

theorem room_bound_cost (hW : M.W = P.windowPaint st) (a : P.Pick)
    (hg : M.address.Good st) (hr : M.U.Returns)
    (thread : ∀ t u, t ≠ u → ∀ i, M.address.Alt st i t u → P.allowed a {P.edge t,P.edge u})
    (w : E → ℕ) :
    ((List.finRange M.B.fs.length).map fun r => M.actualRoomCharge st r w).sum ≤ P.roomCost a w := by
  apply le_trans _ (M.pool_bound st a hg (M.voucher_allowed st a hr thread) w)
  rw [← M.sum_vouchers_eq st hW w]
  apply le_of_eq
  congr 1
  apply List.map_congr_left
  intro r _
  exact (M.actualRoomCharge_exact st hW r w).symm

#print axioms room_bound_cost
end
end Kuratowski.OnePart.Plan.Mounted
