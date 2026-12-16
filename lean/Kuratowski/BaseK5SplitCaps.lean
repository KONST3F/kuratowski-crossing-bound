import Kuratowski.BaseK5Assemble

/-! Literal auxiliary cuts inside the two split terminal rooms. Each
cut has two rational bends. The cuts are temporary chamber boundaries,
not edges or witnesses of the original K5 support. They split U and V
once each, preserve the original corridors, and isolate the entire
allowed mark band of side 12 or 03. -/
namespace Kuratowski.PL.BaseK5.SplitCaps
open Kuratowski.PL Kuratowski.Rotation RationalDiagram NativeLanes
noncomputable section

def coords : List QPt := [(-4,4),(4,4),(4,-4),(-4,-4),(0,8),(7,-4),(0,0),(7,7),(-7,-4),(-7,7),(4,-2),(4,2),(5,-1),(5,1),(-4,2),(-4,-2),(-5,1),(-5,-1)]
def segments : List (ℕ×ℕ) := [(0,1),(0,6),(6,2),(0,14),(14,15),(15,3),(0,4),(1,11),(11,10),(10,2),(1,6),(6,3),(1,4),(2,3),(2,5),(5,7),(7,4),(3,8),(8,9),(9,4),(10,12),(12,13),(13,11),(14,16),(16,17),(17,15)]

def raw : RationalDiagram.Data 18 26 0 where
  coord v := coords[v.val]!
  source i := ⟨segments[i.val]!.1%18,by omega⟩
  target i := ⟨segments[i.val]!.2%18,by omega⟩
  cross := Fin.elim0
  crossAt := Fin.elim0
  param := Fin.elim0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem pairs : ∀ i j,i≠j → raw.PairCheck i j := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem vertices : ∀ i j,raw.VertexCheck i j := by decide +kernel

theorem checked : raw.Checked where
  coords := by decide +kernel
  ends := by decide +kernel
  points := fun a => Fin.elim0 a
  pairs := pairs
  vertices := vertices
  cross_param := fun a => Fin.elim0 a

def drawing : Drawing checked.fragments.opened Data.Checked.allEdges := checked.segment_drawing

theorem crossings_zero : drawing.crossings=0 := rfl

def parentEdge (e : Fin 20) : Fin 16 :=
  ⟨([0,1,2,3,3,3,4,5,5,5,6,7,8,9,10,11,12,13,14,15])[e.val]!%16,by omega⟩
def parentInterval (e : Fin 20) : ℚ×ℚ :=
  ([((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(1/4:ℚ)),((1/4:ℚ),(3/4:ℚ)),((3/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(1/4:ℚ)),((1/4:ℚ),(3/4:ℚ)),((3/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ)),((0/4:ℚ),(4/4:ℚ))])[e.val]!

def embedInherited (e : Fin 20) : Fin 26 := ⟨e.val,by have := e.isLt; omega⟩

theorem inherited_exact :
    ∀ e : Fin 20,let (u,v) := parentInterval e
      raw.S (embedInherited e)=qaffine u (planeRaw.S (parentEdge e)) (planeRaw.T (parentEdge e)) ∧
      raw.T (embedInherited e)=qaffine v (planeRaw.S (parentEdge e)) (planeRaw.T (parentEdge e)) := by
  decide +kernel

def physical : Graph (Fin 18) (Fin 26) := ⟨fun e => (raw.source e,raw.target e)⟩
abbrev allPhysical : Finset (Fin 26) := Finset.univ
abbrev Edge := ↥allPhysical
abbrev Dart := Rotation.Dart allPhysical

def pEdge (code : ℕ) : Edge := ⟨⟨code%26,by omega⟩,Finset.mem_univ _⟩
def dart (code : ℕ) : Dart := (pEdge (code/2),decide (code%2=1))
def origins : List (List ℕ) := [[0,12,6,2],[24,1,20,14],[28,19,5,26],[27,23,11,34],[39,13,25,33],[30,29],[21,3,22,4],[32,31],[35,36],[38,37],[40,17,18],[15,16,45],[42,41],[44,43],[7,46,8],[9,51,10],[47,48],[49,50]]
def faceCodes : List (List ℕ) := [[0,20,3],[5,21,14,16,18],[4,26,23],[2,22,11,9,7],[1,12,25],[15,24,33,31,29,19,40,42,44],[27,28,30,32,39,37,35],[6,46,48,50,10,34,36,38,13],[17,45,43,41],[8,51,49,47]]
def opposite (d : Dart) : Dart := (d.1,!d.2)

def word (v : Fin 18) : List Dart := origins[v.val]!.map dart
def faces : FaceBook Dart := faceCodes.map (List.map dart)
def exactInitial : FaceBook Dart := (List.finRange 18).map word

theorem word_nodup : ∀ v,(word v).Nodup := by decide +kernel
theorem word_nonempty : ∀ v,word v≠[] := by decide +kernel
theorem word_incidence : ∀ v d,d∈word v ↔ dartVertex physical d=v := by decide +kernel

def rotation : DartRotation physical allPhysical where
  word := word
  nodup := word_nodup
  nonempty := word_nonempty
  contents := word_incidence

def polarDir (d : Dart) : QPt := qsub (raw.coord (dartVertex physical d))
  (raw.coord (dartVertex physical (opposite d)))

theorem word_polar :
    ∀ v,(word v).Pairwise (fun a b => BaseK5.polarLess (polarDir a) (polarDir b)=true) := by
  decide +kernel

def esNative : List (Fin 26) := List.finRange 26
def es : List Edge := oldEdgeList esNative

theorem rotation_book_perm : rotation.initial.Perm exactInitial := by
  apply List.Perm.map
  exact nodup_perm_same_members _ _ (Finset.nodup_toList _) (List.nodup_finRange _) (by simp)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem face_eq_exact : (weave (ribbons es) (faceArcs exactInitial)).Perm (faceArcs faces) := by
  decide +kernel

theorem face_eq : (weave (ribbons es) (faceArcs rotation.initial)).Perm (faceArcs faces) :=
  (weave_preserves_perm _ (rotation_book_perm.flatMap_right cycleArcs)).trans face_eq_exact

theorem euler : faces.length+rotation.initial.length=(ribbons es).length+2 := by
  rw [rotation_book_perm.length_eq]
  decide +kernel

def capMouth (k : Fin 2) : Dart := if k=0 then dart 17 else dart 8
def capFace (k : Fin 2) : Fin 10 := if k=0 then 8 else 9
def firstCapDart (k : Fin 2) : Dart := if k=0 then dart 40 else dart 46

/-- The about-to-be cut inner side is still adjacent to the catalogue's
I1/I3 room and now to the artificial cap, not to the outer-mark room.
The two cap sides are recorded in opposite directions. -/
theorem cap_incidence_exact :
    ∀ k : Fin 2,
      capMouth k ∈ faces[(capFace k).val]! ∧
      opposite (capMouth k) ∈ faces[(innerMid k).val]! ∧
      firstCapDart k ∈ faces[(splitFace k).val]! ∧
      opposite (firstCapDart k) ∈ faces[(capFace k).val]! ∧
      capMouth k∉faces[(splitFace k).val]! := by
  intro k
  fin_cases k <;> decide +kernel

theorem cap_sizes : faces.length=10 ∧ faces[8]!.length=4 ∧ faces[9]!.length=4 := by decide +kernel

def rawLocation (d : Dart) (t : ℚ) : QPt :=
  qaffine t (raw.coord (dartVertex physical d)) (raw.coord (dartVertex physical (opposite d)))

/-- The parameter interval [1/4,3/4] from the original carrier is
the central, actual boundary segment of the separate cap room. -/
theorem cap_band_exact (k : Fin 2) (t : ℚ) :
    rawLocation (capMouth k) (2*t-1/2)=
      qaffine t (planeRaw.coord (dartVertex BaseK5.physical (innerDart k)))
        (planeRaw.coord (dartVertex BaseK5.physical (flippedDart (innerDart k)))) := by
  fin_cases k <;> apply Prod.ext <;>
    norm_num [rawLocation,capMouth,innerDart,dart,pEdge,physical,dartVertex,raw,coords,segments,
      opposite,BaseK5.physical,BaseK5.dart,BaseK5.pEdge,flippedDart,planeRaw,planeCoords,planeSegments,qaffine] <;> ring

theorem real_mark_inside_cap_side (k : Fin 2) {q : ℕ} (i : Fin q) :
    ∃ t : ℚ,openQ t ∧ realPoint (rawLocation (capMouth k) t)=
      locationOn (innerDart k) (BaseK33.markTime i) := by
  refine ⟨2*BaseK33.markTime i-1/2,?_,?_⟩
  · have H := BaseK33.markTime_bounds i
    exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
  · rw [cap_band_exact]
    rfl

end
end Kuratowski.PL.BaseK5.SplitCaps

#print axioms Kuratowski.PL.BaseK5.SplitCaps.crossings_zero
#print axioms Kuratowski.PL.BaseK5.SplitCaps.inherited_exact
#print axioms Kuratowski.PL.BaseK5.SplitCaps.face_eq
#print axioms Kuratowski.PL.BaseK5.SplitCaps.cap_incidence_exact
#print axioms Kuratowski.PL.BaseK5.SplitCaps.real_mark_inside_cap_side
