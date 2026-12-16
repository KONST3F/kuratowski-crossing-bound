import Kuratowski.MarkedInterval
import Kuratowski.MarkedCertificate
import Kuratowski.NodeContour
import Kuratowski.GraftReturns
import WitnessReversed
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)

/-- The suffix of the component's physical block pointing at its
earliest admissible target. Nodes have no such constraint. -/
def preference (r : P.Thread) : ℕ ×ₗ ℕ :=
  match P.fromSite r with
  | .inl _ => cat 0 0
  | .inr i => P.score i (P.source r) (P.target r)

def members (p : P.Part) : Finset P.Thread :=
  Finset.univ.filter (fun r => P.componentOf r=p)

theorem members_full (p : P.Part) : (P.members p).Nonempty := by
  rcases p with C|e
  · obtain ⟨l⟩ := P.out_exists C
    exact ⟨P.out C l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  · exact ⟨.inr e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

def lead (p : P.Part) : P.Thread :=
  ((P.members p).exists_min_image P.preference (P.members_full p)).choose

def selection : P.Pick := fun p => some (P.edge (P.lead p))

theorem owned (p : P.Part) : P.componentOf (P.lead p) = p :=
  (Finset.mem_filter.mp
    ((P.members p).exists_min_image P.preference (P.members_full p)).choose_spec.1).2

theorem earliest (r : P.Thread) :
    P.preference (P.lead (P.componentOf r)) ≤ P.preference r :=
  ((P.members _).exists_min_image P.preference (P.members_full _)).choose_spec.2 r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

def station : P.Part → On P.D
  | .inl C => (P.a C).label
  | .inr e => P.lo e

def desk : P.Part → P.MouthSlot
  | .inl C => .inl C
  | .inr e => .inr (.inl e)

omit [Fintype E] in
theorem station_eq (r : P.Thread) : P.station (P.componentOf r) = P.source r := by
  rcases r with ⟨C,l⟩|e <;> rfl
omit [Fintype E] in
theorem desk_eq (r : P.Thread) : P.desk (P.componentOf r) = P.deck r := by
  rcases r with ⟨C,l⟩|e <;> rfl
theorem leader_start (p : P.Part) : P.source (P.lead p)=P.station p := by
  rw [← P.station_eq,P.owned]

theorem leader_score (r : P.Thread) {i : k.Edge} (h : P.fromSite r=.inr i) :
    P.score i (P.source r) (P.target (P.lead (P.componentOf r))) ≤
      P.score i (P.source r) (P.target r) := by
  have he := P.earliest r
  change site _ _ = _ at h
  simp only [preference,fromSite,P.leader_start,P.station_eq,h] at he
  exact he

omit [Fintype E] in
theorem later (r : P.Thread) (h : MarkOf P.D (P.source r).val) :
    (P.source r).val < (P.target r).val := by
  have hn := (P.trace_link r).ne
  refine lt_of_le_of_ne ?_ hn
  rcases r with ⟨C,l⟩|e
  · exact depart_le P.D F C P.conn ⟨_,in_labels P.D F C (P.a C),h⟩ _
  · exact min_le_max

omit [Fintype E] in
theorem markAt {x : On P.D} {i : k.Edge} (h : site P.D x = .inr i) : MarkOf P.D x.val := by
  refine ⟨i,?_⟩
  have l := lives P.D x
  rwa [h] at l

def aim (r : P.Thread) (b : Bool) :=
  if b then P.source r else P.target (P.lead (P.componentOf r))

theorem aim_le (r : P.Thread) (b : Bool) {i : k.Edge} (h : site P.D (P.stump r b)=.inr i) :
    P.score i (P.stump r b) (P.aim r b) ≤ P.score i (P.stump r b) (P.stump r (!b)) := by
  cases b
  · exact P.leader_score r h
  · exact le_rfl

theorem aim_early {r : P.Thread} {i : k.Edge} (h : site P.D (P.source r)=.inr i) :
    (P.source r).val < (P.aim r false).val := by
  have hs : P.source (P.lead (P.componentOf r)) = P.source r := by
    rw [P.leader_start,P.station_eq]
  have hl := P.later (P.lead (P.componentOf r)) (P.markAt (hs.symm ▸ h))
  rw [hs] at hl
  exact hl

#print axioms leader_score
end
end Kuratowski.OnePart.Plan
