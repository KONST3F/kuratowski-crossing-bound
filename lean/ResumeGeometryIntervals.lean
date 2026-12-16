import ResumeGeometryStation

/-! Each traversed segment contributes one contiguous ordered interval.
An old corner uses the last position.  Every subdividing vertex uses
the incoming position, so reversing the face also reverses all slots. -/
namespace Kuratowski.OnePart.Mode
open Classical CoreBridges Rotation NativeLanes LaneSubdivision RoomSplice
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind}
variable (M : Mode k) (D : Subdivision k.graph G) (n : M.Segment → ℕ)

def travel (h : M.Half) (i : Fin (M.depth D n h.1.val + 1)) : M.End D n :=
  newDartEquiv (M.depth D n) (LaneSubdivision.traverse (M.depth D n) h.1.val h.2 i)
def run (h : M.Half) : List (M.End D n) := List.ofFn (M.travel D n h)
def leg (r : ℕ) := (M.here r).flatMap (M.run D n)

theorem unwind (h : M.Half) :
    (M.halfLift D n h :: (pads (M.depth D n)
        (lift (M.depth D n) (oldDartEquiv.symm h))).map (newDartEquiv (M.depth D n))) =
      M.run D n h := by
  let d := M.depth D n
  change (lift d (oldDartEquiv.symm h) :: pads d (lift d (oldDartEquiv.symm h))).map
    (newDartEquiv d) = _
  rw [lift_pads_eq_block,block,List.map_ofFn]
  rfl

theorem breaks :
    M.perimeters (M.depth D n) = M.plates.map (List.flatMap (M.run D n)) := by
  simp only [perimeters,refinedFaces,spliced,expandBook,expandWord,List.map_map,Function.comp_def,
    List.map_flatMap,List.flatMap_map]
  apply List.map_congr_left
  intro l _
  apply congrArg (fun f => l.flatMap f)
  funext h
  exact M.unwind D n h

theorem local_leg (r : ℕ) :
    ((M.perimeters (M.depth D n))[r]?).getD [] = M.leg D n r := by
  rw [breaks,List.getElem?_map,leg,here]
  cases M.plates[r]? <;> rfl

theorem leg_live : ∀ u ∈ M.perimeters (M.depth D n), u ≠ [] := by
  rw [breaks]
  intro u hu
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (M.plate_live _ hl)
  rw [List.flatMap_cons,←M.unwind]
  exact List.cons_ne_nil _ _

theorem run_pair (h : M.Half) {i j : Fin (M.depth D n h.1.val + 1)} (lt : i < j) :
    [M.travel D n h i,M.travel D n h j].Sublist (M.run D n h) :=
  (List.pairwise_ofFn (R:=fun a b => [a,b].Sublist (M.run D n h))
    (f:=M.travel D n h)).mp (List.pairwise_iff_forall_sublist.mpr (fun he => he)) lt

theorem rung {r : ℕ} {h : M.Half} (hh : h ∈ M.here r) :
    (M.run D n h).Sublist (M.leg D n r) := by
  have H := (List.singleton_sublist.mpr hh).flatMap (M.run D n)
  rw [List.flatMap_singleton] at H
  exact H

theorem end_at (h : M.Half) :
    M.travel D n h (Fin.last _) = opposite (M.halfLift D n (opposite h)) := by
  have H := congrArg (newDartEquiv (M.depth D n))
    (lift_flip_final (M.depth D n) (oldDartEquiv.symm (opposite h)))
  rcases h with ⟨s,(_|_)⟩ <;> exact H.symm

def stepNumber {l : ℕ} (i : Fin l) (b : Bool) : Fin (l+1) :=
  if b then i.succ.rev else i.castSucc

def along (s : M.Segment) (i : Fin (M.depth D n s)) (b : Bool) :=
  M.travel D n (M.half s b) (stepNumber i b)

theorem along_false (s : M.Segment) (i : Fin (M.depth D n s)) :
    M.along D n s i false = opposite (M.laneLeft D n s i) := rfl
theorem along_true (s : M.Segment) (i : Fin (M.depth D n s)) :
    M.along D n s i true = opposite (M.laneRight D n s i) := by
  change newDartEquiv (M.depth D n) (backward (M.depth D n) s i.succ.rev.rev) = _
  rw [Fin.rev_rev]
  rfl

theorem along_in (s : M.Segment) (i : Fin (M.depth D n s)) (b : Bool) :
    M.along D n s i b ∈ M.leg D n (M.roomId s b) :=
  (M.rung D n (M.side_in s b)).mem (List.mem_ofFn.mpr ⟨_,rfl⟩)

theorem along_loc (s : M.Segment) (i : Fin (M.depth D n s)) (b : Bool) :
    dartVertex (M.ground (M.depth D n)) (opposite (M.along D n s i b)) = .inr ⟨s,i⟩ := by
  apply ((M.socket D n).contents _ _).mp
  cases b
  · rw [M.socket_edge,along_false,Sweep.Scatter.opposite_twice]
    exact List.mem_cons_self
  · rw [M.socket_edge,along_true,Sweep.Scatter.opposite_twice]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem along_order (s : M.Segment) (i j : Fin (M.depth D n s)) (b : Bool)
    (lt : if b then j < i else i < j) :
    [M.along D n s i b,M.along D n s j b].Sublist (M.leg D n (M.roomId s b)) := by
  refine List.Sublist.trans (M.run_pair D n (M.half s b) ?_) (M.rung D n (M.side_in s b))
  change stepNumber i b < stepNumber j b
  cases b <;> simp [stepNumber] at lt ⊢ <;> exact lt

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.along_order
#print axioms Kuratowski.OnePart.Mode.local_leg
