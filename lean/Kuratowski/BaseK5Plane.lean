import Kuratowski.BaseK5Drawing
import Kuratowski.RationalDiagram
import Kuratowski.NativeLaneRotation
import FiniteRoutes

/-! Exact rational planarization of the checked K5 figure. Insert the
origin as a vertex on the two original diagonals and retain every
existing true polyline bend. The eight face words below are dual to
the literal cube used in the routing catalogue. -/
namespace Kuratowski.PL.BaseK5
open Kuratowski.Rotation
open RationalDiagram
open Classical
noncomputable section

def planeCoords : List QPt := [(-4,4),(4,4),(4,-4),(-4,-4),(0,8),(7,-4),(0,0),(7,7),(-7,-4),(-7,7)]
def planeSegments : List (ℕ×ℕ) := [(0,1),(0,6),(6,2),(0,3),(0,4),(1,2),(1,6),(6,3),(1,4),(2,3),(2,5),(5,7),(7,4),(3,8),(8,9),(9,4)]

def planeRaw : RationalDiagram.Data 10 16 0 where
  coord v := planeCoords[v.val]!
  source i := ⟨planeSegments[i.val]!.1 % 10, by omega⟩
  target i := ⟨planeSegments[i.val]!.2 % 10, by omega⟩
  cross := Fin.elim0
  crossAt := Fin.elim0
  param := Fin.elim0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem plane_pairs : ∀ i j,i≠j → planeRaw.PairCheck i j := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem plane_vertices : ∀ i j,planeRaw.VertexCheck i j := by decide +kernel

theorem plane_checked : planeRaw.Checked where
  coords := by decide +kernel
  ends := by decide +kernel
  points := fun a => Fin.elim0 a
  pairs := plane_pairs
  vertices := plane_vertices
  cross_param := fun k => Fin.elim0 k

/-- This is the identical rational base diagram (with only its
crossed original pieces split in two at exact parameter one-half). -/
def oldPiece : List ℕ := [0,1,1,2,3,4,5,5,6,7,8,9,10,11,12,13]
def oldParam : List (ℚ×ℚ) :=
  [(0,1),(0,1/2),(1/2,1),(0,1),(0,1),(0,1),(0,1/2),(1/2,1),
   (0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]
def sourcePiece (e : Fin 16) : Fin 14 := ⟨oldPiece[e.val]! % 14,by omega⟩
def sourceParams (e : Fin 16) : ℚ×ℚ := oldParam[e.val]!

theorem plane_exact_split :
    ∀ e : Fin 16, let (u,v) := sourceParams e
      planeRaw.S e=qaffine u (segment (sourcePiece e)).1 (segment (sourcePiece e)).2 ∧
      planeRaw.T e=qaffine v (segment (sourcePiece e)).1 (segment (sourcePiece e)).2 := by decide +kernel

def physical : Graph (Fin 10) (Fin 16) := ⟨fun e => (planeRaw.source e,planeRaw.target e)⟩
theorem physical_loopless : physical.Loopless := plane_checked.ends

abbrev allPhysical : Finset (Fin 16) := Finset.univ
abbrev PEdge := ↥allPhysical
abbrev PDart := Dart allPhysical

def pEdge (code : ℕ) : PEdge := ⟨⟨code%16,by omega⟩,Finset.mem_univ _⟩
def dart (code : ℕ) : PDart := (pEdge (code/2),decide (code%2=1))
def origins : List (List ℕ) := [[0,8,6,2],[16,1,12,10],[20,11,5,18],[19,15,7,26],[31,9,17,25],[22,21],[13,3,14,4],[24,23],[27,28],[30,29]]
def rawFaces : List (List ℕ) := [[0,12,3],[5,13,10],[4,18,15],[2,14,7],[1,8,17],[11,16,25,23,21],[19,20,22,24,31,29,27],[6,26,28,30,9]]
def flippedDart (d : PDart) : PDart := (d.1,!d.2)
def word (v : Fin 10) : List PDart := origins[v.val]!.map dart
def faceWords : FaceBook PDart := rawFaces.map (List.map dart)
def exactInitial : FaceBook PDart := (List.finRange 10).map word

theorem word_nodup : ∀ v,(word v).Nodup := by decide +kernel
theorem word_nonempty : ∀ v,word v≠[] := by decide +kernel
theorem word_incidence : ∀ v d,d∈word v ↔ dartVertex physical d=v := by decide +kernel

def rotation : DartRotation physical allPhysical where
  word := word
  nodup := word_nodup
  nonempty := word_nonempty
  contents := word_incidence

def directionQ (d : PDart) : QPt :=
  qsub (planeRaw.coord (dartVertex physical d)) (planeRaw.coord (dartVertex physical (flippedDart d)))
def upperHalf (p : QPt) : Bool := decide (0<p.2 ∨ p.2=0 ∧ 0≤p.1)
def polarLess (p q : QPt) : Bool :=
  if upperHalf p then if upperHalf q then decide (0<qdet p q) else true
  else if upperHalf q then false else decide (0<qdet p q)

theorem word_actual_polar :
    ∀ v,(word v).Pairwise (fun a b => polarLess (directionQ a) (directionQ b)=true) := by decide +kernel

theorem faceWords_nodup : faceWords.flatten.Nodup := by decide +kernel
theorem faceWords_nonempty : ∀ f∈faceWords,f≠[] := by decide +kernel

theorem face_corner_incidence :
    ∀ ab∈faceArcs faceWords,dartVertex physical (flippedDart ab.1)=dartVertex physical ab.2 := by decide +kernel

def esNative : List (Fin 16) := List.finRange 16
def es : List PEdge := NativeLanes.oldEdgeList esNative
theorem esNative_nodup : esNative.Nodup := by exact List.nodup_finRange _
theorem esNative_complete (e : Fin 16) : e∈esNative := by exact List.mem_finRange e

theorem rotation_book_perm : rotation.initial.Perm exactInitial := by
  apply List.Perm.map
  exact nodup_perm_same_members _ _ (Finset.nodup_toList _) (List.nodup_finRange _) (by simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem face_eq_exact : (weave (ribbons es) (faceArcs exactInitial)).Perm (faceArcs faceWords) := by
  decide +kernel

theorem face_eq : (weave (ribbons es) (faceArcs rotation.initial)).Perm (faceArcs faceWords) :=
  (weave_preserves_perm _ (rotation_book_perm.flatMap_right cycleArcs)).trans face_eq_exact

theorem euler : faceWords.length+rotation.initial.length=(ribbons es).length+2 := by
  rw [rotation_book_perm.length_eq]
  decide +kernel

def planeDrawing : Drawing plane_checked.fragments.opened Data.Checked.allEdges :=
  plane_checked.segment_drawing

theorem plane_zero : planeDrawing.crossings=0 := rfl

end
end Kuratowski.PL.BaseK5

#print axioms Kuratowski.PL.BaseK5.plane_exact_split
#print axioms Kuratowski.PL.BaseK5.word_actual_polar
#print axioms Kuratowski.PL.BaseK5.face_eq
#print axioms Kuratowski.PL.BaseK5.plane_zero
