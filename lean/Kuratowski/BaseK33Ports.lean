import Kuratowski.BaseK33Faces

/-! Exact correspondence to the published route-table face names and
the physically reserved mark and strip mouths in both K3,3 modes. -/
namespace Kuratowski.PL.BaseK33

open Kuratowski.Rotation
open RationalDiagram
open Classical
noncomputable section

def cornerIds (mode : Mode) (f : List (PDart mode)) : List ℕ :=
  (f.map fun d => (dartVertex (physical mode) d).val).filter (·<7)

def contracted (mode : Mode) : List (List ℕ) := (faceWords mode).map (cornerIds mode)

def rotate (n : ℕ) (l : List ℕ) : List ℕ := l.drop n ++ l.take n

def cycleMatch (a b : List ℕ) : Bool :=
  (List.range a.length).any (fun i => rotate i a == b || (rotate i a).reverse == b)

def sameFaces (A B : List (List ℕ)) : Prop :=
  A.length=B.length ∧ (A.zipWith cycleMatch B).all id=true

instance (A B : List (List ℕ)) : Decidable (sameFaces A B) := by unfold sameFaces; infer_instance

theorem modeI_original_face_names : sameFaces (contracted .plain) FiniteRoutes.k331 := by decide +kernel
theorem modeII_face_names : sameFaces (contracted .two) FiniteRoutes.k332 := by decide +kernel

/-- Distinguishes the six-face virtual metric of Mode I from the eight
actual faces after the chord insertions; the first of each split pair is
the thread triangle. -/
theorem modeI_physical_face_names :
    sameFaces (contracted .one)
      [[0,6,1],[1,6,3],[1,3,2],[3,6,4],[4,6,0],[4,0,5],[2,3,4,5],[5,0,1,2]] := by
  decide +kernel

def segmentCarriers (mode : Mode) : List ℕ :=
  ((planeWires mode).zipIdx).flatMap (fun p => (links p.1).map (fun _ => p.2))

def oldCarrier (mode : Mode) (d : PDart mode) : FiniteRoutes.Side :=
  let e := index (segmentCarriers mode)[d.1.val.val]! (by cases mode <;> decide : 0<p mode)
  let uv := (original mode).ends e
  FiniteRoutes.side uv.1.val uv.2.val

def physicalDual (mode : Mode) (u : ℕ) : List (ℕ×FiniteRoutes.Side) :=
  (((faceWords mode)[u]!).map fun d =>
    ((faceWords mode).findIdx (fun f => f.contains (flippedDart mode d)),oldCarrier mode d)).eraseDups

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem modeI_metric_dual (i : Fin 6) : (physicalDual .plain i.val).Perm FiniteRoutes.g331[i.val]! := by
  have H : ∀ i : Fin 6, (physicalDual .plain i.val).Perm FiniteRoutes.g331[i.val]! := by decide +kernel
  exact H i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem modeII_physical_dual (i : Fin 9) : (physicalDual .two i.val).Perm FiniteRoutes.g332[i.val]! := by
  have H : ∀ i : Fin 9, (physicalDual .two i.val).Perm FiniteRoutes.g332[i.val]! := by decide +kernel
  exact H i

structure Reserve where
  code : ℕ
  forwardFace : ℕ
  reverseFace : ℕ
  time : ℚ
  deriving DecidableEq, Inhabited

def Reserve.Valid (mode : Mode) (r : Reserve) : Prop :=
  r.code<2*pk mode ∧ r.forwardFace<(faceWords mode).length ∧ r.reverseFace<(faceWords mode).length ∧
  r.forwardFace≠r.reverseFace ∧
  dart mode r.code ∈ (faceWords mode)[r.forwardFace]! ∧
  flippedDart mode (dart mode r.code) ∈ (faceWords mode)[r.reverseFace]! ∧ openQ r.time

instance (mode : Mode) (r : Reserve) : Decidable (r.Valid mode) := by unfold Reserve.Valid; infer_instance

/-- Orientation is from the crossing for the two reserved mark carriers.
Other entries are fixed strip mouths away from original endpoints. -/
def reserves : Mode→List Reserve
  | .plain => [⟨13,0,3,1/4⟩,⟨17,1,0,1/4⟩,⟨0,0,5,1/2⟩,⟨21,5,4,1/2⟩]
  | .one => [⟨13,0,4,1/4⟩,⟨17,1,0,1/4⟩,⟨0,0,7,1/2⟩,⟨21,7,6,1/2⟩]
  | .two => [⟨13,0,5,1/4⟩,⟨18,5,2,1/4⟩,⟨16,0,1,1/2⟩,⟨15,1,2,1/2⟩,
      ⟨30,3,6,1/2⟩,⟨36,4,7,1/2⟩,⟨43,5,8,1/2⟩]

theorem reserves_valid (mode : Mode) : ∀ r∈reserves mode, r.Valid mode := by
  cases mode <;> decide +kernel

def Reserve.key (r : Reserve) : ℕ×ℕ := (min r.forwardFace r.reverseFace,max r.forwardFace r.reverseFace)

theorem reserved_corridors_distinct (mode : Mode) : ((reserves mode).map Reserve.key).Nodup := by
  cases mode <;> decide +kernel

def markedRay (mode : Mode) (j : Fin 2) : PDart mode := dart mode ((reserves mode)[j.val]!.code)

theorem mark_ray_at_crossing (mode : Mode) :
    ∀ j : Fin 2, dartVertex (physical mode) (markedRay mode j)=index 6 (pn_pos mode) := by
  cases mode <;> decide +kernel

theorem first_reserve_quarter (mode : Mode) :
    ∀ j : Fin 2, ((reserves mode)[j.val]!.time) = 1/4 := by
  cases mode <;> decide +kernel

theorem marked_ray_labels (mode : Mode) :
    oldCarrier mode (markedRay mode 0)=FiniteRoutes.side 0 3 ∧
    oldCarrier mode (markedRay mode 1)=FiniteRoutes.side 1 4 := by
  cases mode <;> decide +kernel

def markTime {q : ℕ} (i : Fin q) : ℚ :=
  1/3 + ((i.val:ℚ)+1)/(3*((q:ℚ)+1))

theorem markTime_bounds {q : ℕ} (i : Fin q) : 1/3<markTime i ∧ markTime i<2/3 := by
  have hQ : 0<3*((q:ℚ)+1) := by positivity
  have hI : ((i.val:ℚ)+1)<(q:ℚ)+1 := by exact_mod_cast (Nat.succ_lt_succ i.isLt)
  unfold markTime
  constructor
  · have H : 0<((i.val:ℚ)+1)/(3*((q:ℚ)+1)) := by positivity
    linarith only [H]
  · have H : ((i.val:ℚ)+1)/(3*((q:ℚ)+1))<1/3 :=
      (div_lt_iff₀ hQ).mpr (by linarith only [hI])
    linarith only [H]

theorem markTime_order {q : ℕ} : StrictMono (markTime (q:=q)) := by
  intro i j h
  have h0 : (i.val:ℚ)<j.val := by exact_mod_cast (show i.val<j.val from h)
  exact (add_lt_add_iff_left _).mpr (div_lt_div_of_pos_right (by linarith only [h0]) (by positivity))

theorem corridor_before_all_marks (mode : Mode) (k : Fin 2) {q : ℕ} (i : Fin q) :
    (reserves mode)[k.val]!.time<markTime i := by
  rw [first_reserve_quarter]
  exact (show (1/4:ℚ)<1/3 by norm_num).trans (markTime_bounds i).1

def locationOn (mode : Mode) (d : PDart mode) (t : ℚ) : Plane :=
  realPoint (qaffine t ((planeRaw mode).coord (dartVertex (physical mode) d))
    ((planeRaw mode).coord (dartVertex (physical mode) (flippedDart mode d))))

theorem locationOn_inj (mode : Mode) (d : PDart mode) : Function.Injective (locationOn mode d) := by
  rcases d with ⟨e,(_|_)⟩ <;> intro i j h <;> apply Rat.cast_injective (α:=ℝ)
  · have H := (plane_checked mode).ends_ne e.val
    rw [locationOn,locationOn,realPoint_affine,realPoint_affine] at h
    exact affine_parameter_injective (fun h => H (realPoint_inj h)) h
  · have H := (plane_checked mode).ends_ne e.val
    rw [locationOn,locationOn,realPoint_affine,realPoint_affine] at h
    exact affine_parameter_injective (fun h => H (realPoint_inj h.symm)) h

theorem corridor_mark_separation (mode : Mode) (k : Fin 2) {q : ℕ} (i : Fin q) :
    locationOn mode (markedRay mode k) (reserves mode)[k.val]!.time ≠
      locationOn mode (markedRay mode k) (markTime i) :=
  fun h => (corridor_before_all_marks mode k i).ne (locationOn_inj mode _ h)

def markPlacement (mode : Mode) (k : Fin 2) {q : ℕ} (i : Fin q) : Plane :=
  locationOn mode (markedRay mode k) (markTime i)

theorem markPlacement_inj (mode : Mode) (k : Fin 2) {q : ℕ} :
    Function.Injective (markPlacement mode k (q:=q)) :=
  fun _ _ h => markTime_order.injective (locationOn_inj mode _ h)

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.modeI_metric_dual
#print axioms Kuratowski.PL.BaseK33.modeII_physical_dual
#print axioms Kuratowski.PL.BaseK33.reserves_valid
#print axioms Kuratowski.PL.BaseK33.corridor_mark_separation

