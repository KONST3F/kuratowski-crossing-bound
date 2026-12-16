import Kuratowski.BaseK33
import FiniteRoutes

/-! Exact physical rotations and Euler face books for the three K3,3
base layouts. Every face corner is checked against the actual ordering
of rational direction vectors at a graph vertex. -/
namespace Kuratowski.PL.BaseK33
open Kuratowski.Rotation
open RationalDiagram
open Classical
noncomputable section

def physical (mode : Mode) : Graph (Fin (pn mode)) (Fin (pk mode)) :=
  ⟨fun e => ((planeRaw mode).source e,(planeRaw mode).target e)⟩

abbrev allPhysical (mode : Mode) : Finset (Fin (pk mode)) := Finset.univ

abbrev PEdge (mode : Mode) := ↥(allPhysical mode)
abbrev PDart (mode : Mode) := Dart (allPhysical mode)

def pEdge (mode : Mode) (code : ℕ) : PEdge mode := ⟨index code (pk_pos mode),Finset.mem_univ _⟩

def dart (mode : Mode) (code : ℕ) : PDart mode := (pEdge mode (code/2),decide (code%2=1))

def origins : Mode→List (List ℕ)
  | .plain =>
    [[0,10,12],[1,16,2],[20,3,4],[5,15,6],[7,19,8],[11,29,9],
      [17,13,18,14],[22,21],[24,23],[25,26],[27,28]]
  | .one =>
    [[0,10,32,12],[1,16,30,2],[20,3,4],[5,31,15,6],[7,19,33,8],[11,29,9],
      [17,13,18,14],[22,21],[24,23],[25,26],[27,28]]
  | .two =>
    [[0,30,10,42,12],[1,16,2],[20,35,3,4,36],[5,15,6],[7,19,43,8,41],[11,29,9],
      [17,13,18,14],[22,21],[24,23],[25,26],[27,28],[32,31],[33,34],[37,38],[39,40]]

def rawFaces : Mode→List (List ℕ)
  | .plain =>
    [[0,16,13],[2,4,15,17],[6,19,14],[8,11,12,18],
      [5,20,22,24,26,28,9,7],[1,10,29,27,25,23,21,3]]
  | .one =>
    [[0,16,13],[15,17,30],[2,4,31],[6,19,14],[12,18,33],[8,11,32],
      [5,20,22,24,26,28,9,7],[1,10,29,27,25,23,21,3]]
  | .two =>
    [[0,16,13],[2,4,15,17],[6,19,14],[1,30,32,34,3],[5,36,38,40,7],[12,18,43],
      [10,29,27,25,23,21,35,33,31],[9,41,39,37,20,22,24,26,28],[8,11,42]]

def flippedDart (mode : Mode) (d : PDart mode) : PDart mode := (d.1,!d.2)

def word (mode : Mode) (v : Fin (pn mode)) : List (PDart mode) :=
  (origins mode)[v.val]!.map (dart mode)

def faceWords (mode : Mode) : FaceBook (PDart mode) := (rawFaces mode).map (List.map (dart mode))

def exactInitial (mode : Mode) : FaceBook (PDart mode) := (List.finRange (pn mode)).map (word mode)

theorem word_nodup (mode : Mode) : ∀ v, (word mode v).Nodup := by
  cases mode <;> decide +kernel

theorem word_nonempty (mode : Mode) : ∀ v, word mode v≠[] := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem word_incidence (mode : Mode) :
    ∀ v d, d∈word mode v ↔ dartVertex (physical mode) d=v := by
  cases mode <;> decide +kernel

def rotation (mode : Mode) : DartRotation (physical mode) (allPhysical mode) where
  word := word mode
  nodup := word_nodup mode
  nonempty := word_nonempty mode
  contents := word_incidence mode

def directionQ (mode : Mode) (d : PDart mode) : QPt :=
  qsub ((planeRaw mode).coord (dartVertex (physical mode) d))
    ((planeRaw mode).coord (dartVertex (physical mode) (flippedDart mode d)))

def upperHalf (p : QPt) : Bool := decide (0<p.2 ∨ p.2=0 ∧ 0≤p.1)

/-- The exact polar comparison: half-plane first, then strict
determinant within either half-plane. -/
def polarLess (p q : QPt) : Bool :=
  if upperHalf p then if upperHalf q then decide (0<qdet p q) else true
  else if upperHalf q then false else decide (0<qdet p q)

theorem word_actual_polar (mode : Mode) :
    ∀ v, (word mode v).Pairwise (fun a b => polarLess (directionQ mode a) (directionQ mode b)=true) := by
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem faceWords_nodup (mode : Mode) : (faceWords mode).flatten.Nodup := by
  cases mode <;> decide +kernel

theorem faceWords_nonempty (mode : Mode) : ∀ f∈faceWords mode, f≠[] := by
  cases mode <;> decide +kernel

theorem face_corner_incidence (mode : Mode) :
    ∀ ab∈faceArcs (faceWords mode),
      dartVertex (physical mode) (flippedDart mode ab.1)=dartVertex (physical mode) ab.2 := by
  cases mode <;> decide +kernel

def treeBase : List ℕ := [0,1,2,3,4,6,10,11,12,13]

def treeIds (mode : Mode) : List ℕ :=
  if mode=.two then treeBase ++ [15,16,18,19] else treeBase

def nonTreeIds (mode : Mode) : List ℕ :=
  (List.range (pk mode)).filter fun i => !(treeIds mode).contains i

def tree (mode : Mode) : List (PEdge mode) := (treeIds mode).map (pEdge mode)
def nonTree (mode : Mode) : List (PEdge mode) := (nonTreeIds mode).map (pEdge mode)

theorem complete_edges (mode : Mode) : ∀ e : PEdge mode, e∈tree mode++nonTree mode := by
  cases mode <;> decide +kernel
theorem distinct_edges (mode : Mode) : (tree mode++nonTree mode).Nodup := by
  cases mode <;> decide +kernel

def commonCuts : List (ℕ×List ℕ) :=
  [(0,[0,6]),(1,[0,1,6]),(2,[0,1,2,6,7,8,9,10]),(3,[0,1,2,3,6,7,8,9,10]),
   (4,[0,1,2,3,4,6,7,8,9,10]),(6,[0,1,2,3,4,5,7,8,9,10]),(10,[0,1,2,3,4,5,6]),
   (11,[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7,8]),(13,[0,1,2,3,4,5,6,7,8,9])]

def largeCuts : List (ℕ×List ℕ) :=
  [(0,[0,6,11,12]),(1,[0,1,6,11,12]),(2,[0,1,2,6,7,8,9,10,11,12,13,14]),
   (3,[0,1,2,3,6,7,8,9,10,11,12,13,14]),(4,[0,1,2,3,4,6,7,8,9,10,11,12,13,14]),
   (6,[0,1,2,3,4,5,7,8,9,10,11,12,13,14]),(10,[0,1,2,3,4,5,6,11,12,13,14]),
   (11,[0,1,2,3,4,5,6,7,11,12,13,14]),(12,[0,1,2,3,4,5,6,7,8,11,12,13,14]),
   (13,[0,1,2,3,4,5,6,7,8,9,11,12,13,14]),(15,[0,1,2,3,4,5,6,7,8,9,10,13,14]),
   (16,[0,1,2,3,4,5,6,7,8,9,10,11,13,14]),(18,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
   (19,[0,1,2,3,4,5,6,7,8,9,10,11,12,13])]

def cutBit (mode : Mode) (e : PEdge mode) (v : Fin (pn mode)) : Bool :=
  match (if mode=.two then largeCuts else commonCuts).find? (fun p => p.1 == e.val.val) with
  | none => false
  | some p => p.2.contains v.val

theorem cut_target_different (mode : Mode) :
    ∀ e ∈ tree mode,
      cutBit mode e ((physical mode).ends e.val).1 ≠ cutBit mode e ((physical mode).ends e.val).2 := by
  cases mode <;> decide +kernel

theorem cut_other_equal (mode : Mode) :
    ∀ e ∈ tree mode, ∀ f ∈ tree mode, e≠f →
      cutBit mode e ((physical mode).ends f.val).1 = cutBit mode e ((physical mode).ends f.val).2 := by
  cases mode <;> decide +kernel

theorem forest (mode : Mode) [d : DecidableEq (PDart mode)] : @AcyclicBook _ d (rotation mode).initial (ribbons (tree mode)) := by
  intro p hp reach
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  let bit (d : PDart mode) := cutBit mode e (dartVertex (physical mode) d)
  have Hr {a b : PDart mode}
      (h : ForestReach (rotation mode).initial
        ((ribbons (tree mode)).filter fun q => decide (q ≠ dartPair e)) a b) : bit a=bit b := by
    induction h with
    | refl => rfl
    | @vertex a b h =>
      obtain ⟨u,hu,ha,hb⟩ := h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact congrArg (cutBit mode e) (((word_incidence mode v a).mp ha).trans ((word_incidence mode v b).mp hb).symm)
    | @edge a b h =>
      obtain ⟨hf,hn⟩ := List.mem_filter.mp h
      obtain ⟨f,hf,hEq⟩ := List.mem_map.mp hf
      have hh : e≠f := fun h => (of_decide_eq_true hn) (hEq.symm.trans (congrArg dartPair h.symm))
      have EF : (a,b)=dartPair f := hEq.symm
      change bit (a,b).1=bit (a,b).2
      rw [EF]
      exact cut_other_equal mode e he f hf hh
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact cut_target_different mode e he (Hr reach)

theorem rotation_book_perm (mode : Mode) :
    (rotation mode).initial.Perm (exactInitial mode) := by
  apply List.Perm.map
  exact nodup_perm_same_members _ _ (Finset.nodup_toList _) (List.nodup_finRange _) (by simp)

theorem spanning_count (mode : Mode) :
    (rotation mode).initial.length=(ribbons (tree mode)).length+1 := by
  rw [(rotation_book_perm mode).length_eq]
  cases mode <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem face_eq_exact (mode : Mode) :
    (weave (ribbons (tree mode) ++ ribbons (nonTree mode)) (faceArcs (exactInitial mode))).Perm
      (faceArcs (faceWords mode)) := by
  cases mode <;> decide +kernel

theorem face_eq (mode : Mode) :
    (weave (ribbons (tree mode) ++ ribbons (nonTree mode)) (faceArcs (rotation mode).initial)).Perm
      (faceArcs (faceWords mode)) :=
  (weave_preserves_perm _ ((rotation_book_perm mode).flatMap_right cycleArcs)).trans (face_eq_exact mode)

theorem euler (mode : Mode) :
    (faceWords mode).length+(rotation mode).initial.length=
      (ribbons (tree mode) ++ ribbons (nonTree mode)).length+2 := by
  rw [(rotation_book_perm mode).length_eq]
  cases mode <;> decide +kernel

def eulerBook (mode : Mode) : EulerBook (rotation mode).initial (ribbons (tree mode)) (ribbons (nonTree mode)) where
  wordNodup := (rotation mode).initial_nodup
  words_nonempty := (rotation mode).initial_nonempty_words
  ribbons_nodup := by rw [← DartRotation.ribbons_append]; exact DartRotation.ribbons_nodup_darts _ (distinct_edges mode)
  ends_admissible := by rw [← DartRotation.ribbons_append]; exact (rotation mode).admissible_ribbons _
  cycle_free_tree := forest mode
  spanning_count := spanning_count mode
  faces := faceWords mode
  faces_nodup := faceWords_nodup mode
  faces_nonempty := faceWords_nonempty mode
  successor_rel := face_eq mode
  euler_two := euler mode

def graphDarts (mode : Mode) :
    GraphDarts (physical mode) (allPhysical mode) (rotation mode).initial
      (ribbons (tree mode)) (ribbons (nonTree mode)) :=
  (rotation mode).graphDarts _ _ (complete_edges mode)

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.word_actual_polar
#print axioms Kuratowski.PL.BaseK33.face_eq
#print axioms Kuratowski.PL.BaseK33.eulerBook
#print axioms Kuratowski.PL.BaseK33.graphDarts

