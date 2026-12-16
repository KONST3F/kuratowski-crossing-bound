import ProtectedRows

/-! Full C3 to a protected weighted injection on literal physical path
supports. The only linear-algebra input is the full C3 equality for this frame. -/
namespace Kuratowski.CoreBridges.Omega.Protected
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter Trace LabelContraction BinaryCycles

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
variable (TD : TreeData (frame X F C).inside) (anchor : Foot X F C)
variable [LinearOrder (FC X F C TD anchor)]

local instance : DecidableEq (TraceCoord X F C) :=
  @instDecidableEqSum (InsideE X F C) (Foot X F C) (Classical.decEq _) (Classical.decEq _)

omit [LinearOrder (FC X F C TD anchor)] in
theorem physical_freeIndicator (p : TreeData.CleanSets (frame X F C)) :
    PortCoordinates.freeIndicator (K := ZMod 2) (physicalInc X F C TD anchor) (physicalSet X F C p) =
      PortCoordinates.freeIndicator (K := ZMod 2) (TD.inc anchor) p.val := by
  funext i
  simp only [PortCoordinates.freeIndicator,physicalInc,Function.Embedding.trans_apply,
    physicalSet,mem_physical_map]

section Matching
variable [Fintype (InsideV X F C)] [Fintype (InsideE X F C)] [Fintype (Foot X F C)]
local instance : DecidableEq (InsideV X F C) := Classical.decEq _

theorem physical_free_C3 (hG : (frame X F C).inside.Loopless)
    (hC3 : C3Gram (frame X F C) = C3Target (frame X F C))
    (A : FC X F C TD anchor → FC X F C TD anchor → ZMod 2)
    (hA : PortCoordinates.admissible (TD.legs (frame X F C) anchor)
      (Ret X F C TD anchor) (Allowed X F C TD anchor) A) :
    A∈Submodule.span (ZMod 2) (Set.range (fun p : TreeData.CleanSets (frame X F C) =>
      PortCoordinates.square (PortCoordinates.freeIndicator (K := ZMod 2)
        (physicalInc X F C TD anchor) (physicalSet X F C p)))) := by
  have he : (fun p : TreeData.CleanSets (frame X F C) => PortCoordinates.square
      (PortCoordinates.freeIndicator (K := ZMod 2) (physicalInc X F C TD anchor) (physicalSet X F C p))) =
      (fun p : TreeData.CleanSets (frame X F C) => PortCoordinates.square
        (PortCoordinates.freeIndicator (K := ZMod 2) (TD.inc anchor) p.val)) := by
    funext p
    rw [physical_freeIndicator X F C TD anchor]
  rw [he]
  exact TD.free_C3 (frame X F C) anchor hG hC3 A hA

open scoped BigOperators

theorem protected_matching [Fintype (Query X F C TD anchor)]
    [Fintype (TreeData.CleanSets (frame X F C))]
    (hG : (frame X F C).inside.Loopless)
    (hC3 : C3Gram (frame X F C) = C3Target (frame X F C))
    (w : E → ℝ) (hw : ∀ e, 1≤w e) :
    ∃ g : Query X F C TD anchor ↪ TreeData.CleanSets (frame X F C),
      (∀ q, q.support.map (physicalInc X F C TD anchor)⊆physicalSet X F C (g q)) ∧
      (∀ q : reserved X F C TD anchor, g q.val=fixed X F C TD anchor q) ∧
      (∑ q : Query X F C TD anchor, PortMatching.weight w
        (q.support.map (physicalInc X F C TD anchor))) ≤
        ∑ p : TreeData.CleanSets (frame X F C), PortMatching.weight w (physicalSet X F C p) :=
  PortCoordinates.paths_matched (K := ZMod 2) (TD.legs (frame X F C) anchor)
    (TD.returnLeg_in_legs (frame X F C) anchor) (TD.allowed_symm (frame X F C) anchor)
    (physicalInc X F C TD anchor) (physicalSet X F C)
    (physical_free_C3 X F C TD anchor hG hC3) (reserved X F C TD anchor)
    (fixed X F C TD anchor) (fixed_matches X F C TD anchor) w hw

end Matching

end
end Kuratowski.CoreBridges.Omega.Protected

