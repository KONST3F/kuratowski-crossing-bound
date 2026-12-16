import GraftJobIdentity

namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes PL.FragmentRecovery
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V] [Fintype E]
variable {P : Plan G F k} (M : P.Mounted) (st : P.Lanes)

theorem job_edge_inj (r : Fin M.B.fs.length) :
    Function.Injective (fun i : (M.input st r).Key => P.jobEdge r.val (M.jobAt st r i)) :=
  (P.jobEdge_inj r.val).comp (M.jobAt st r).injective

theorem different (hW : M.W = P.windowPaint st) : (M.blueprint st hW).Different := by
  intro r _ i j h e hi hj
  have H := M.job_edge_inj st r (Option.some.inj (((M.job_colour st hW r i).symm.trans hi).trans
    (hj.symm.trans (M.job_colour st hW r j))))
  subst j
  unfold Input.alternates RouteCatalogue.alternate RouteCatalogue.inside at h
  omega

def actualRoomCharge (r : Fin M.B.fs.length) (w : E → ℕ) :=
  ∑ pair ∈ (M.input st r).charges,
    w (P.jobEdge r.val (M.jobAt st r pair.1)).val * w (P.jobEdge r.val (M.jobAt st r pair.2)).val

theorem actualRoomCharge_exact (hW : M.W = P.windowPaint st) (r : Fin M.B.fs.length) (w : E → ℕ) :
    ((M.workrooms st hW).room r).total (M.workrooms st hW).colour (Pieces.ticket F w) =
      M.actualRoomCharge st r w := by
  unfold actualRoomCharge Input.total
  apply Finset.sum_congr rfl
  intro ij hij
  change Pieces.ticket F w ((M.workrooms st hW).shade r ij.1) *
      Pieces.ticket F w ((M.workrooms st hW).shade r ij.2) = _
  rw [M.job_colour st hW r ij.1,M.job_colour st hW r ij.2]
  rfl

theorem decorate (hW : M.W = P.windowPaint st) :
    ∃ D : SupportCuts.Decorated G F, ∀ w : E → ℕ,
      D.bill w ≤ fee (M.Q.allColour P) (Pieces.ticket F w) M.roster.joints +
        ((List.finRange M.B.fs.length).map (fun r => M.actualRoomCharge st r w)).sum := by
  obtain ⟨D,H⟩ := (M.blueprint st hW).decorate M.roster (M.blueprint_input st hW).1
    (M.blueprint_input st hW).2 (M.different st hW)
  refine ⟨D,fun w => (H w).trans_eq ?_⟩
  change fee (M.Q.allColour P) (Pieces.ticket F w) M.roster.joints +
      ((List.finRange M.B.fs.length).map (fun r =>
        ((M.workrooms st hW).room r).total (M.workrooms st hW).colour (Pieces.ticket F w))).sum = _
  congr 2
  apply List.map_congr_left
  intro r _
  exact M.actualRoomCharge_exact st hW r w

#print axioms decorate
end
end Kuratowski.OnePart.Plan.Mounted
