import Kuratowski.MarkedBudget
import Kuratowski.LaneRoutes
import ResumeGeometryFlow

/-! Match every physical strip in use to its old-edge or real-rib
charge. Both halves of a diagonal have the same physical label; the
itinerary check below proves that a single thread cannot bill it twice. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter FiniteRoutes PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 10000
attribute [local instance] feetFintype Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
variable (M : Mode k)

def inkId : M.Segment → k.Edge ⊕ M.Rib
  | .inl i => .inl i
  | .inr (.inl b) => .inl (diagonals k b)
  | .inr (.inr j) => .inr j

def doors (p : Route) : List M.Segment :=
  (pairSteps p).map (fun ab => (M.gate ab.1 ab.2).1)

def invoice (p : Route) : Bool :=
  let Z := M.doors p
  let L := routeLabels M.dual p
  Z.all (fun s =>
    (match M.inkId s with
    | .inl i => (L.filterMap (carrier k)).contains i
    | .inr j => (L.filter (fun c => (carrier k c).isNone)).contains (M.ribCode j)) &&
      Z.all (fun t => M.inkId s != M.inkId t || s == t))

theorem invoices : M.catalogue.all M.invoice = true := by
  cases M <;> decide +kernel

theorem charge (s t : Site k) (p : M.Segment) (h : p∈M.doors (M.route s t)) :
    (match M.inkId p with
    | .inl i => i ∈ M.old s t
    | .inr j => M.ribCode j ∈ M.chords s t) ∧
    ∀ q∈M.doors (M.route s t), M.inkId p=M.inkId q → p=q := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp M.invoices _ (M.in_catalogue s t)) p h
  simp only [Bool.and_eq_true] at H
  constructor
  · have H' := H.1
    cases e : M.inkId p <;> rw [e] at H' <;> exact List.contains_iff_mem.mp H'
  intro q hq he
  have eq := List.all_eq_true.mp H.2 q hq
  simpa only [he,bne_self_eq_false,Bool.false_or,beq_iff_eq] using eq

theorem neighbours : (M.catalogue.all fun p => p.all fun r =>
    [false,true].all fun b => match Lanes.neighbour p r b with
    | none => true
    | some s => (M.doors p).contains (M.gate r s).1) = true := by
  cases M <;> decide +kernel

theorem neighbour_door {p : Route} (hp : p∈M.catalogue) {r s : ℕ} (hr : r∈p)
    {b : Bool} (h : Lanes.neighbour p r b = some s) : (M.gate r s).1 ∈ M.doors p := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp M.neighbours _ hp) _ hr) b (by cases b <;> simp)
  simp only [h] at H
  exact List.contains_iff_mem.mp H

#print axioms charge
end Mode
end
end Kuratowski.OnePart
