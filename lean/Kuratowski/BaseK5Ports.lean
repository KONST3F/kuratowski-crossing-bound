import Kuratowski.BaseK5Plane
import Kuratowski.BaseK33Ports
import RouteCatalogue

/-! The exact physical cube strips, all designated mark carriers, and
the two split U/V alternatives on the old room boundary. -/
namespace Kuratowski.PL.BaseK5
open Kuratowski.Rotation RationalDiagram
open Classical
noncomputable section

def cornerIds (f : List PDart) : List ℕ :=
  (f.map fun d => (dartVertex physical d).val).filter (fun v => v<5 ∨ v=6)

def oldCarrier (d : PDart) : FiniteRoutes.Side :=
  let e := (label (sourcePiece d.1.val)).1
  FiniteRoutes.side e.val.1.val e.val.2.val

def physicalDual (u : ℕ) : List (ℕ×FiniteRoutes.Side) :=
  (((faceWords)[u]!).map fun d =>
    (faceWords.findIdx (fun f => f.contains (flippedDart d)),oldCarrier d)).eraseDups

theorem cube_faces : BaseK33.sameFaces (faceWords.map cornerIds) FiniteRoutes.k5 := by decide +kernel

theorem physical_cube (i : Fin 8) : (physicalDual i.val).Perm FiniteRoutes.g5[i.val]! :=
  (by decide +kernel : ∀ i : Fin 8, (physicalDual i.val).Perm FiniteRoutes.g5[i.val]!) i

structure Reserve where
  code : ℕ
  forwardFace : ℕ
  reverseFace : ℕ
  time : ℚ
  deriving DecidableEq, Inhabited

def Reserve.Valid (r : Reserve) : Prop :=
  r.code<32 ∧ r.forwardFace<8 ∧ r.reverseFace<8 ∧ r.forwardFace≠r.reverseFace ∧
  dart r.code ∈ faceWords[r.forwardFace]! ∧ flippedDart (dart r.code) ∈ faceWords[r.reverseFace]! ∧ openQ r.time

instance (r : Reserve) : Decidable r.Valid := by unfold Reserve.Valid; infer_instance

def Reserve.key (r : Reserve) : ℕ×ℕ :=
  (min r.forwardFace r.reverseFace,max r.forwardFace r.reverseFace)

def Reserve.carrier (r : Reserve) : FiniteRoutes.Side := oldCarrier (dart r.code)

/-- One chosen physical fragment per dual adjacency. Starting at the
crossing, the two I exits are at one quarter before their mark band. -/
def stripMouths : List Reserve := [⟨0,0,4,1/2⟩,⟨12,0,1,3/4⟩,⟨3,0,3,1/4⟩,⟨5,1,2,1/2⟩,⟨10,1,5,1/2⟩,⟨18,2,6,1/2⟩,⟨15,2,3,1/2⟩,⟨7,3,7,1/2⟩,⟨8,4,7,1/2⟩,⟨17,4,5,1/2⟩,⟨25,5,6,1/2⟩,⟨31,6,7,1/2⟩]

theorem stripMouths_valid : ∀ r∈stripMouths,r.Valid := by decide +kernel
theorem stripMouths_distinct : (stripMouths.map Reserve.key).Nodup := by decide +kernel

theorem stripMouths_cover :
    ∀ a b : Fin 8,a<b → b.val ∈ FiniteRoutes.neighbors FiniteRoutes.g5 a.val →
      ∃ r∈stripMouths,r.forwardFace=a.val ∧ r.reverseFace=b.val ∧
        FiniteRoutes.routeLabels FiniteRoutes.g5 [a.val,b.val]=[r.carrier] := by decide +kernel

def markMouths : List Reserve := [⟨0,0,4,1/2⟩,⟨3,0,3,1/2⟩,⟨12,0,1,1/2⟩,⟨18,2,6,1/2⟩,⟨11,5,1,1/2⟩,⟨16,5,4,1/2⟩,⟨25,5,6,1/2⟩,⟨6,7,3,1/2⟩,⟨9,7,4,1/2⟩,⟨26,7,6,1/2⟩]
theorem markMouths_valid : ∀ r∈markMouths,r.Valid := by decide +kernel

theorem markMouths_cover_exact :
    markMouths.map (fun r => (r.carrier,r.forwardFace))=FiniteRoutes.carriers5 := by decide +kernel

def locationOn (d : PDart) (t : ℚ) : Plane :=
  realPoint (qaffine t (planeRaw.coord (dartVertex physical d))
    (planeRaw.coord (dartVertex physical (flippedDart d))))

theorem locationOn_inj (d : PDart) : Function.Injective (locationOn d) := by
  rcases d with ⟨e,(_|_)⟩ <;> intro i j h <;> apply Rat.cast_injective (α:=ℝ)
  · have H := plane_checked.ends_ne e.val
    rw [locationOn,locationOn,realPoint_affine,realPoint_affine] at h
    exact affine_parameter_injective (fun h => H (realPoint_inj h)) h
  · have H := plane_checked.ends_ne e.val
    rw [locationOn,locationOn,realPoint_affine,realPoint_affine] at h
    exact affine_parameter_injective (fun h => H (realPoint_inj h.symm)) h

def crossingRays (i : Fin 2) : PDart := if i=0 then dart 3 else dart 13

theorem crossingRays_at_origin :
    ∀ i : Fin 2,(dartVertex physical (crossingRays i)).val=6 := by decide +kernel

theorem crossingRays_labels :
    oldCarrier (crossingRays 0)=FiniteRoutes.side 0 2 ∧ oldCarrier (crossingRays 1)=FiniteRoutes.side 1 3 := by decide +kernel

theorem exits_physical_points :
    locationOn (crossingRays 0) (1/4) = locationOn (dart 3) (1/4) ∧
    locationOn (crossingRays 1) (1/4) = locationOn (dart 12) (3/4) := by
  constructor
  · rfl
  · norm_num [crossingRays,locationOn,qaffine,realPoint,castPoint,planeRaw,planeCoords,planeSegments,
      dartVertex,physical,dart,pEdge,flippedDart]

theorem mark_after_exit (k : Fin 2) {q : ℕ} (i : Fin q) :
    locationOn (crossingRays k) (1/4) ≠ locationOn (crossingRays k) (BaseK33.markTime i) :=
  fun h => ((show (1/4:ℚ)<1/3 by norm_num).trans (BaseK33.markTime_bounds i).1).ne (locationOn_inj _ h)

def innerCarrier (k : Fin 2) : FiniteRoutes.Side :=
  if k=0 then FiniteRoutes.side 1 2 else FiniteRoutes.side 0 3
def splitFace (k : Fin 2) : Fin 8 := if k=0 then 5 else 7
def innerDart (k : Fin 2) : PDart := if k=0 then dart 11 else dart 6
def innerMid (k : Fin 2) : Fin 8 := if k=0 then 1 else 3
def outerMid : Fin 8 := 4

/-- U and V are the two *actual* terminal rooms. The two middle-room
choices really enter through the tested four physical strips. -/
theorem split_rooms_exact :
    ∀ k : Fin 2,
      (faceWords[(splitFace k).val]!).head?=some (innerDart k) ∧
      oldCarrier (innerDart k)=innerCarrier k ∧
      (∀ d∈(faceWords[(splitFace k).val]!).tail,oldCarrier d≠innerCarrier k) ∧
      flippedDart (innerDart k)∈faceWords[(innerMid k).val]! ∧
      FiniteRoutes.routeLabels FiniteRoutes.g5 [(splitFace k).val,(innerMid k).val]=[innerCarrier k] ∧
      (∃ r∈stripMouths,r.forwardFace=outerMid.val ∧ r.reverseFace=(splitFace k).val ∧
        r.carrier≠innerCarrier k) := by decide +kernel

theorem genuine_split_catalogue :
    RouteCatalogue.splitU [0,1,5] [0,4,5]=true ∧ RouteCatalogue.splitV [0,3,7] [0,4,7]=true := by
  decide +kernel

section ExpandedSlots
open LaneSubdivision NativeLanes

def faceNativeDarts (f : Fin 8) : List (OldDart (Fin 16)) :=
  faceWords[f.val]!.map oldDartEquiv.symm

def laneCarrierWords (lanes : Fin 16→ℕ) (f : Fin 8) : List FiniteRoutes.Side :=
  (spliced lanes [faceNativeDarts f]).flatten.map (fun d => oldCarrier (oldDartEquiv (root lanes d)))

theorem laneCarrierWords_exact (lanes : Fin 16→ℕ) (f : Fin 8) :
    laneCarrierWords lanes f = faceWords[f.val]!.flatMap (fun d =>
      List.replicate (lanes d.1.val+1) (oldCarrier d)) := by
  simp only [laneCarrierWords,spliced_flatten,List.flatten_cons,List.flatten_nil,List.append_nil,
    faceNativeDarts,List.flatMap_map,List.map_flatMap]
  congr 1
  funext d
  unfold block
  rw [List.map_ofFn]
  simp only [Function.comp_def]
  rw [← List.ofFn_const]
  congr 1

def innerSpan (lanes : Fin 16→ℕ) (k : Fin 2) : ℕ := lanes (innerDart k).1.val+1

def outerTags (lanes : Fin 16→ℕ) (k : Fin 2) : List FiniteRoutes.Side :=
  faceWords[(splitFace k).val]!.tail.flatMap (fun d => List.replicate (lanes d.1.val+1) (oldCarrier d))

theorem lane_split_word (lanes : Fin 16→ℕ) (k : Fin 2) :
    laneCarrierWords lanes (splitFace k)=List.replicate (innerSpan lanes k) (innerCarrier k) ++ outerTags lanes k := by
  have h : faceWords[(splitFace k).val]! = (innerDart k)::faceWords[(splitFace k).val]!.tail := by
    fin_cases k <;> rfl
  rw [laneCarrierWords_exact]
  conv_lhs => rw [h,List.flatMap_cons]
  dsimp only [innerSpan,outerTags]
  rw [(split_rooms_exact k).2.1]

theorem outerTags_avoid (lanes : Fin 16→ℕ) (k : Fin 2) :
    innerCarrier k∉outerTags lanes k := by
  intro hi
  obtain ⟨d,hd,hE⟩ := List.mem_flatMap.mp hi
  exact (split_rooms_exact k).2.2.1 d hd (List.eq_of_mem_replicate hE).symm

/-- All the strips and marks on side 12 of U (respectively side 03
of V) occupy a single interval in the *literal* finite boundary
word after any carrier subdivision. -/
theorem lane_split_interval (lanes : Fin 16→ℕ) (k : Fin 2)
    (i : ℕ) (hi : i<(laneCarrierWords lanes (splitFace k)).length) :
    (laneCarrierWords lanes (splitFace k))[i]=innerCarrier k ↔ i < innerSpan lanes k := by
  have hLen : i<(List.replicate (innerSpan lanes k) (innerCarrier k)++outerTags lanes k).length :=
    (lane_split_word lanes k) ▸ hi
  have hTag : (laneCarrierWords lanes (splitFace k))[i] =
      (List.replicate (innerSpan lanes k) (innerCarrier k)++outerTags lanes k)[i] := by
    apply List.getElem_of_eq (lane_split_word lanes k)
  rw [hTag]
  constructor
  · intro hm
    by_contra h
    rw [List.getElem_append_right (by simpa only [List.length_replicate] using le_of_not_gt h)] at hm
    exact outerTags_avoid lanes k (hm ▸ List.getElem_mem _)
  · intro h
    rw [List.getElem_append_left (by simpa only [List.length_replicate] using h)]
    simp

/-- The nonalternation used by the two exceptional split routes now
has literal shared-carrier slot indices, rather than a free interval
or a guessed local order. -/
theorem split_native_no_alternation (lanes : Fin 16→ℕ) (k : Fin 2)
    (a b c d : Fin (laneCarrierWords lanes (splitFace k)).length)
    (ha : (laneCarrierWords lanes (splitFace k))[a]=innerCarrier k)
    (hb : (laneCarrierWords lanes (splitFace k))[b]=innerCarrier k)
    (hc : (laneCarrierWords lanes (splitFace k))[c]≠innerCarrier k)
    (hd : (laneCarrierWords lanes (splitFace k))[d]≠innerCarrier k) :
    ¬ RouteCatalogue.alternate a.val b.val c.val d.val :=
  RouteCatalogue.one_side_no_alternation (Nat.zero_le _) ((lane_split_interval lanes k _ a.isLt).mp ha)
    (Nat.zero_le _) ((lane_split_interval lanes k _ b.isLt).mp hb)
    (Or.inr (le_of_not_gt fun h => hc ((lane_split_interval lanes k _ c.isLt).mpr h)))
    (Or.inr (le_of_not_gt fun h => hd ((lane_split_interval lanes k _ d.isLt).mpr h)))

end ExpandedSlots
end
end Kuratowski.PL.BaseK5

#print axioms Kuratowski.PL.BaseK5.physical_cube
#print axioms Kuratowski.PL.BaseK5.stripMouths_cover
#print axioms Kuratowski.PL.BaseK5.mark_after_exit
#print axioms Kuratowski.PL.BaseK5.split_rooms_exact
#print axioms Kuratowski.PL.BaseK5.lane_split_interval
#print axioms Kuratowski.PL.BaseK5.split_native_no_alternation

