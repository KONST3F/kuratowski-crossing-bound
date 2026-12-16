import RotationSpacers
import GenericRoom

/-! Sorted-boundary interface from cyclic noninterleaving to actual parabola
chord arcs. This does not claim reverse contraction or a full plane drawing. -/
namespace Kuratowski.Rotation

variable {α : Type}

theorem sliceStep (w : List α) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi < w.length) :
    w.drop lo = (w.drop lo).take (hi-lo) ++ w[hi] :: w.drop (hi+1) := by
  calc
    w.drop lo = (w.drop lo).take (hi-lo) ++ (w.drop lo).drop (hi-lo) :=
      (List.take_append_drop _ _).symm
    _ = _ := by
      rw [List.drop_drop, show lo + (hi-lo) = hi by omega, List.drop_eq_getElem_cons hhi]

/-- Four indices in strict order can be made the four displayed corners of
the circular word by a single cyclic rotation, absorbing the initial prefix
into the last inter-dart interval. -/
theorem interleaves_of_four_indices (w : List α) (ps : List (α × α))
    (i j k l : Fin w.length) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h1 : hasChord ps w[i] w[k]) (h2 : hasChord ps w[j] w[l]) :
    interleaves w ps := by
  let P := w.take i
  let A := (w.drop (i+1)).take (j-(i+1))
  let B := (w.drop (j+1)).take (k-(j+1))
  let C := (w.drop (k+1)).take (l-(k+1))
  let D := w.drop (l+1)
  have hc : w = P ++ w[i] :: (A ++ w[j] :: (B ++ w[k] :: (C ++ w[l] :: D))) := by
    conv_lhs =>
      rw [← List.take_append_drop i.val w, List.drop_eq_getElem_cons i.isLt,
        sliceStep w (i.val+1) j.val (by omega) j.isLt,
        sliceStep w (j.val+1) k.val (by omega) k.isLt,
        sliceStep w (k.val+1) l.val (by omega) l.isLt]
    rfl
  let r := w[i] :: (A ++ w[j] :: (B ++ w[k] :: (C ++ w[l] :: D)))
  refine ⟨w[i],w[j],w[k],w[l],A,B,C,D ++ P,P,r,hc,?_,h1,h2⟩
  simp only [r,List.cons_append,List.append_assoc]

section Geometry
open Kuratowski.GenericRoom
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The noninterleaving conclusion of the rotation certificate implies that
any two different matched straight secants in the sorted parabola room do not
meet in their interiors. -/
theorem no_open_chord_meeting_of_not_interleaves
    (w : List α) (ps : List (α × α)) (h : ¬ interleaves w ps)
    (p : Fin w.length → R) (hp : StrictMono p)
    (e f : Chord w.length) (hef : e ≠ f)
    (he : hasChord ps w[e.val.1] w[e.val.2])
    (hf : hasChord ps w[f.val.1] w[f.val.2]) :
    ¬ ∃ X, OnChord p e X ∧ OnChord p f X := by
  intro hX
  rcases (ordered_pair_meets_iff hp hef).mp hX with (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩)
  · exact h (interleaves_of_four_indices w ps
      e.val.1 f.val.1 e.val.2 f.val.2
      (hp.lt_iff_lt.mp h₁) (hp.lt_iff_lt.mp h₂) (hp.lt_iff_lt.mp h₃) he hf)
  · exact h (interleaves_of_four_indices w ps
      f.val.1 e.val.1 f.val.2 e.val.2
      (hp.lt_iff_lt.mp h₁) (hp.lt_iff_lt.mp h₂) (hp.lt_iff_lt.mp h₃) hf he)

/-- Given the Euler certificate of the original rotation and ordinary tree
incidence data, all residual chords in its retained-boundary secant room are
pairwise disjoint in their interiors. The join log is preserved for the
separate task of geometrically splitting its vertex stars. -/
theorem euler₂_tree_to_disjoint_secants [DecidableEq α]
    (initial : FaceBook α) (tree chords : List (α × α))
    (hN : initial.flatten.Nodup) (hNE : ∀ w ∈ initial, w ≠ [])
    (hD : (pairedDarts (tree ++ chords)).Nodup)
    (hP : admissiblePairs initial.flatten (tree ++ chords))
    (hAcyclic : AcyclicBook initial tree) (hSpan : initial.length = tree.length + 1)
    (gs : FaceBook α) (hG : gs.flatten.Nodup) (hGE : ∀ w ∈ gs, w ≠ [])
    (hBook : (weave (tree ++ chords) (faceArcs initial)).Perm (faceArcs gs))
    (hEuler : gs.length + initial.length = (tree ++ chords).length + 2) :
    ∃ boundary : List α,
      JoinLog initial tree [boundary] ∧
      initial.flatten.Perm boundary ∧ boundary.Nodup ∧ boundary ≠ [] ∧
      ∀ p : Fin boundary.length → R, StrictMono p →
        ∀ e f : Chord boundary.length, e ≠ f →
          hasChord chords boundary[e.val.1] boundary[e.val.2] →
          hasChord chords boundary[f.val.1] boundary[f.val.2] →
          ¬ ∃ X, OnChord p e X ∧ OnChord p f X := by
  obtain ⟨w,hJ,hWord,hWN,hWNE,_,hInt⟩ :=
    euler₂_tree_to_room initial tree chords hN hNE hD hP hAcyclic hSpan gs hG hGE hBook hEuler
  exact ⟨w,hJ,hWord,hWN,hWNE,fun p hp e f hef he hf =>
    no_open_chord_meeting_of_not_interleaves w chords hInt p hp e f hef he hf⟩

end Geometry

end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.interleaves_of_four_indices
#print axioms Kuratowski.Rotation.no_open_chord_meeting_of_not_interleaves

#print axioms Kuratowski.Rotation.euler₂_tree_to_disjoint_secants
