import Kuratowski.ScoreFree
import Kuratowski.MarkedKeyOrder
import Kuratowski.NodeClassify
import WitnessPredict
import Kuratowski.CommonMixed
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] {P : Plan G F k}

variable {α : Type} [DecidableEq α] {A : P.Address α} {st : P.Lanes}

namespace Address.Sketch
variable (sk : A.Sketch P.sorted) (hg : A.Good st)
include sk hg

theorem inverted {r s : P.Thread} (d : r≠s) {z : ℕ} (h : A.Alt st z r s)
    {b c : Bool} (he : P.stump r b=P.stump s c)
    {i : k.Edge} (hm : site P.D (P.stump r b)=.inr i)
    (ne : P.stump r (!b)≠P.stump s (!c)) (ord : P.sorted.through i r b s c) :
    b = false ∧ (P.componentOf r ≠ P.componentOf s → ∃ S,P.MixedProof P.selection r s S) := by
  have inv : P.score i (P.stump r b) (P.stump s (!c)) <
      P.score i (P.stump r b) (P.stump r (!b)) := by
    rcases lt_or_gt_of_ne (show P.score i (P.stump r b) (P.stump r (!b)) ≠
        P.score i (P.stump r b) (P.stump s (!c)) from fun H => ne (P.score_inj _ _ H)) with bad|ok
    · exact (sk.directed_predict hg d he hm ne (sk.through_slot he ord) h
        (P.score_free hm (stump_contrast _ _) (he ▸ stump_contrast s c) bad)).elim
    · exact ok
  have early := through_le he hm ord
  have out : b = false := by
    cases b
    · rfl
    · exact (not_lt.mpr early inv).elim
  refine ⟨out,?_⟩
  subst b
  intro diff
  let w := P.lead (P.componentOf r)
  have own : P.componentOf w=P.componentOf r := P.owned _
  have hx : P.selection (P.componentOf w)=some (P.edge w) := by rw [own]; rfl
  have hy : MarkOf P.D (P.source r).val := P.markAt hm
  refine P.common_mixed P.selection r s w diff own hx hy (P.stump s (!c)) ?_ ?_
  · cases c
    · exact .inl ⟨he.symm,rfl⟩
    · exact .inr ⟨rfl,he.symm⟩
  · exact P.not_skipped hm (P.aim_early (r:=r) hm) (P.later r hy) early inv

theorem inversion_of_contour :
    P.InversionOK A st P.selection := by
  intro r s d z h b c he mar ne
  obtain ⟨i,hi⟩ := mar
  have hm := site_mark P.D (P.stump r b) hi
  rcases P.sorted.through_total i d b c with ord|ord
  · obtain ⟨hb,pay⟩ := sk.inverted hg d h he hm ne ord
    exact ⟨fun h _ => Bool.false_ne_true (hb.symm.trans h),pay⟩
  · obtain ⟨hc,pay⟩ := sk.inverted hg d.symm (h.reversed d) he.symm (he ▸ hm) ne.symm ord
    refine ⟨fun _ h => Bool.false_ne_true (hc.symm.trans h),fun diff => ?_⟩
    obtain ⟨S,hS⟩ := pay diff.symm
    exact ⟨S,P.mixed_flip hS⟩

#print axioms inversion_of_contour
end Address.Sketch
end
end Kuratowski.OnePart.Plan
