import Kuratowski.MarkedWindows

/-! The exact old-and-rib bill covers all live joints, uniformly
over the permutations of parallel lanes, with blank joints free. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter FiniteRoutes PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 65536
attribute [local instance] feetFintype Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev OldKey := (t : P.Thread) × ↥((P.M.old (P.fromSite t) (P.toSite t)).toFinset)
abbrev Charge := P.OldKey ⊕ P.RibKey

def issuer : P.Charge → P.Thread
  | .inl z => z.1
  | .inr z => z.val.1

def detail : P.Charge → k.Edge ⊕ P.M.Rib
  | .inl z => .inl z.2.val
  | .inr z => .inr z.val.2.1

def unitPrice (w : E → ℕ) : P.Charge → ℕ
  | .inl z => w (P.edge z.1) * w (P.tollEdge z.2.val).val
  | .inr z => w (P.edge z.val.1) * w z.val.2.2.val

def padFee (st : P.Lanes) (w : E → ℕ) (z : P.Pads) : ℕ :=
  Pieces.ticket F w (P.segmentInk z.1) * Pieces.ticket F w (P.windowPaint st z)

def Active (st : P.Lanes) (z : P.Pads) : Prop :=
  (P.segmentInk z.1).isSome ∧ (P.windowPaint st z).isSome

theorem absent_free (st : P.Lanes) (z : P.Pads) (h : ¬P.Active st z) (w : E → ℕ) :
    P.padFee st w z = 0 := by
  unfold Active at h
  unfold padFee
  cases hs : P.segmentInk z.1 <;> cases hw : P.windowPaint st z <;>
    simp [hs,hw,Pieces.ticket] at *

theorem collect (st : P.Lanes) (z : {i : P.Pads // P.Active st i}) :
    ∃ c : P.Charge,P.issuer c=P.rider st z.val ∧ P.detail c=P.M.inkId z.val.1 ∧
      ∀ w,P.padFee st w z.val=P.unitPrice w c := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp z.property.1
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp z.property.2
  obtain ⟨hz,he'⟩ := P.window_info st he
  let t := P.rider st z.val
  have H := (P.M.charge (P.fromSite t) (P.toSite t) z.val.1 hz).1
  have fee (w) : P.padFee st w z.val = w (P.edge t) * w x.val := by
    rw [padFee,hx,he,Nat.mul_comm]
    unfold t
    rw [he']
    rfl
  rcases hs : z.val.1 with i|b|j <;> rw [hs] at hx H
  · have eq : P.tollEdge i=x := Option.some.inj hx
    refine ⟨.inl ⟨t,⟨i,List.mem_toFinset.mpr H⟩⟩,rfl,?_,fun w => ?_⟩
    · rfl
    · rw [fee,← eq]; rfl
  · have eq : P.tollEdge (Mode.diagonals k b)=x := Option.some.inj hx
    refine ⟨.inl ⟨t,⟨Mode.diagonals k b,List.mem_toFinset.mpr H⟩⟩,rfl,?_,fun w => ?_⟩
    · rfl
    · rw [fee,← eq]; rfl
  · refine ⟨.inr ⟨(t,j,x),hx,H⟩,rfl,?_,fee⟩
    rfl

theorem collect_inj (st : P.Lanes) :
    Function.Injective (fun z => (P.collect st z).choose) := by
  intro z u h
  obtain ⟨zt,zs,_⟩ := (P.collect st z).choose_spec
  obtain ⟨ut,us,_⟩ := (P.collect st u).choose_spec
  change (P.collect st z).choose=(P.collect st u).choose at h
  rw [h,ut] at zt
  rw [h,us] at zs
  obtain ⟨_,hz⟩ := Option.isSome_iff_exists.mp z.property.2
  obtain ⟨_,hu⟩ := Option.isSome_iff_exists.mp u.property.2
  have h₀ := (P.window_info st hz).1
  have h₁ := (P.window_info st hu).1
  rw [zt] at h₁
  exact Subtype.ext (P.pad_inj st ((P.M.charge _ _ _ h₀).2 _ h₁ zs.symm) zt.symm)

variable [Fintype E]
theorem price_total (w : E → ℕ) :
    (∑ c : P.Charge,P.unitPrice w c) = P.oldCost (P.M.physical P.D) w + P.ribCost w := by
  rw [Fintype.sum_sum_type]
  apply congrArg (· + P.ribCost w)
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  let f (i : k.Edge) := w (P.tollEdge i).val
  let L := P.M.old (P.fromSite t) (P.toSite t)
  change (∑ i : ↥L.toFinset,w (P.edge t) * f i.val) = _
  rw [← Finset.sum_subtype L.toFinset (fun _ => Iff.rfl) (fun i => w (P.edge t) * f i),
    List.sum_toFinset _ (P.old_distinct _ _ (P.valid t)),List.sum_map_mul_left]
  simp only [old,Physical.pay,List.map_map]
  rfl

theorem pad_budget (st : P.Lanes) (w : E → ℕ) :
    (∑ z : P.Pads,P.padFee st w z) ≤ P.oldCost (P.M.physical P.D) w + P.ribCost w := by
  have eq := Fintype.sum_subtype_add_sum_subtype (P.Active st) (P.padFee st w)
  have he : (∑ z : {z // ¬P.Active st z},P.padFee st w z.val) = 0 :=
    Finset.sum_eq_zero (fun z _ => P.absent_free st _ z.property w)
  rw [← P.price_total,← eq,he,Nat.add_zero]
  exact sum_vouchers Finset.univ (P.unitPrice w) _ _ (fun _ => Finset.mem_univ _)
    (P.collect_inj st) (fun z => le_of_eq ((P.collect st z).choose_spec.2.2 w))

def jointFee (st : P.Lanes) (w : E → ℕ) : Unit ⊕ P.Pads → ℕ
  | .inl _ => w (P.tollEdge (Mode.diagonals k false)).val * w (P.tollEdge (Mode.diagonals k true)).val
  | .inr z => P.padFee st w z

theorem joint_budget (st : P.Lanes) (w : E → ℕ) :
    (∑ z : Unit ⊕ P.Pads,P.jointFee st w z) ≤ P.fixedCost w := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique,fixedCost,Nat.add_assoc]
  exact Nat.add_le_add_left (P.pad_budget st w) _

#print axioms joint_budget
end
end Kuratowski.OnePart.Plan
