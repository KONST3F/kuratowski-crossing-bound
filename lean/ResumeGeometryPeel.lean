import Kuratowski.RoomSeams
import RouteCatalogue

/-! Sweeping a matched boundary. One move either closes an adjacent
pair, or swaps adjacent *active* ends through a new four-valent vertex.
Arbitrary inactive slots in the gap become part of a completed face. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams
open Classical
noncomputable section

variable {α : Type} [DecidableEq α]

structure Peel (w : List α) where
  next : List α
  dead : List α
  inner : FaceBook α
  add : List (α×α)
  exchange : (weave add (cycleArcs w ++ faceArcs inner)).Perm (cycleArcs dead ++ cycleArcs next)
  count : add.length = inner.length + 1
  nonempty : dead ≠ []

namespace Peel
variable {w : List α} (P : Peel w)

theorem rearrange : (w ++ P.inner.flatten).Perm (P.dead ++ P.next) := by
  have H := P.exchange
  rw [weave_is_treeMate] at H
  have h : ((faceArcs (w :: P.inner)).map (mapSource (treeMate P.add))).Perm
      (faceArcs [P.dead,P.next]) := by
    simpa only [faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil] using H
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
    same_darts_of_src_perm _ _ _ h

theorem next_unique (h : (w ++ P.inner.flatten).Nodup) : P.next.Nodup :=
  (List.nodup_append.mp (P.rearrange.nodup_iff.mp h)).2.1

theorem append_exchange (R : Chamber (α:=α)) (hr : R.boundary = P.next)
    (fresh : ∀ x ∈ R.interior.flatten, x ∉ pairedDarts P.add)
    (quiet : ∀ x ∈ P.dead, x ∉ pairedDarts R.edges) :
    (weave (P.add ++ R.edges) (cycleArcs w ++ faceArcs (P.inner ++ R.interior))).Perm
      (faceArcs (P.dead :: R.faces)) := by
  have h1 : weave P.add (faceArcs R.interior) = faceArcs R.interior := by
    apply weave_fixes
    intro p hp
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp hp
    exact fresh _ (List.mem_flatten.mpr ⟨u,hu,(mem_cycleArcs ha).1⟩)
  have h2 : weave R.edges (cycleArcs P.dead) = cycleArcs P.dead :=
    weave_fixes _ _ (fun _ hp => quiet _ (mem_cycleArcs hp).1)
  have h3 : faceArcs (P.inner ++ R.interior) = faceArcs P.inner ++ faceArcs R.interior :=
    List.flatMap_append
  rw [weave_append,h3,← List.append_assoc,weave_append_arcs,h1]
  apply (weave_preserves_perm _ (P.exchange.append_right _)).trans
  rw [List.append_assoc,weave_append_arcs,h2,← hr]
  exact R.localBook.append_left _

theorem append_count (R : Chamber (α:=α)) :
    (P.dead :: R.faces).length + (P.inner ++ R.interior).length =
      (P.add ++ R.edges).length + 1 := by
  simp only [List.length_cons,List.length_append]
  have h := P.count
  have h' := R.disk_counts
  omega

end Peel

/-- Two consecutive live slots with a possibly nonempty inactive gap. -/
structure Cut (α : Type) where
  front : List α
  x : α
  gap : List α
  y : α
  back : List α

namespace Cut

variable (C : Cut α)

def word := C.front ++ C.x :: (C.gap ++ C.y :: C.back)
def rest := C.back ++ C.front
def step (extra : List α) := C.front ++ C.x :: (extra ++ C.back)
def rim (extra : List α) := C.y :: (extra ++ C.gap)

omit [DecidableEq α] in
theorem rotated : C.word.Perm (C.x :: (C.gap ++ C.y :: C.rest)) := by
  simpa only [List.cons_append,List.append_assoc,word,rest] using
    (List.perm_append_comm (l₁:=C.front) (l₂:=C.x :: (C.gap ++ C.y :: C.back)))

omit [DecidableEq α] in
theorem rotated_arcs : (cycleArcs C.word).Perm (cycleArcs (C.x :: (C.gap ++ C.y :: C.rest))) := by
  simpa only [List.cons_append,List.append_assoc,word,rest] using
    (cycleArcs_rotate C.front (C.x :: (C.gap ++ C.y :: C.back)))

omit [DecidableEq α] in
theorem step_arcs (extra : List α) :
    (cycleArcs (C.x :: (extra ++ C.rest))).Perm (cycleArcs (C.step extra)) := by
  simpa only [List.cons_append,List.append_assoc,step,rest] using
    (cycleArcs_rotate C.front (C.x :: (extra ++ C.back))).symm

def close (hn : C.word.Nodup) : Peel C.word where
  next := C.step []
  dead := C.rim []
  inner := []
  add := [(C.x,C.y)]
  count := rfl
  nonempty := List.cons_ne_nil _ _
  exchange := by
    have H := split_chunks_avoid C.x C.y C.gap C.rest (C.rotated.nodup_iff.mp hn)
    have h := split_face C.x C.y C.gap C.rest H.1 H.2
    have H1 : ((cycleArcs C.word).map (mapSource (swapDart C.x C.y))).Perm
        (cycleArcs (C.x::C.rest) ++ cycleArcs (C.y::C.gap)) :=
      (C.rotated_arcs.map _).trans (by simpa only [faceArcs,List.flatMap_cons,
        List.flatMap_nil,List.append_nil] using h)
    rw [show faceArcs ([] : FaceBook α) = [] from rfl,List.append_nil]
    exact H1.trans (List.perm_append_comm.trans ((C.step_arcs []).append_left _))

def swap (a b c d : α) (hn : (C.word ++ [a,b,c,d]).Nodup) : Peel C.word where
  next := C.step [b,c,d]
  dead := C.rim [a]
  inner := [[a,b,c,d]]
  add := [(C.x,a),(d,C.y)]
  count := rfl
  nonempty := List.cons_ne_nil _ _
  exchange := by
    let r := C.gap ++ C.y :: C.rest
    have hN : ((C.x :: r) ++ [a,b,c,d]).Nodup :=
      (C.rotated.append_right _).nodup_iff.mp hn
    have h := join_chunks_avoid C.x a r [b,c,d] hN
    have join : ((cycleArcs C.word ++ faceArcs [[a,b,c,d]]).map
        (mapSource (swapDart C.x a))).Perm (cycleArcs (C.x :: b :: c :: d :: a :: r)) := by
      have hh : (cycleArcs C.word ++ faceArcs [[a,b,c,d]]).Perm
          (faceArcs [C.x :: r,[a,b,c,d]]) := by
        simpa only [faceArcs,List.flatMap_cons] using
          C.rotated_arcs.append_right (faceArcs [[a,b,c,d]])
      exact (hh.map _).trans (join_faces _ _ _ _ h.1 h.2)
    let L := a :: C.gap
    let R := C.rest ++ [C.x,b,c]
    have hrot : (cycleArcs (C.x :: b :: c :: d :: a :: r)).Perm
        (cycleArcs (d :: (L ++ C.y :: R))) := by
      simpa only [List.cons_append,List.append_assoc,List.nil_append,r,L,R] using
        rotate_prefix_arcs d [C.x,b,c] (a::r)
    have same : ((C.x :: r) ++ [a,b,c,d]).Perm (d :: (L ++ C.y :: R)) := by
      apply List.perm_iff_count.mpr
      intro z
      simp only [L,R,r,List.count_append,List.count_cons,List.count_nil]
      omega
    have hq := split_chunks_avoid d C.y L R (same.nodup_iff.mp hN)
    have hs : ((cycleArcs (d :: (L ++ C.y :: R))).map
        (mapSource (swapDart d C.y))).Perm
        (cycleArcs (d :: R) ++ cycleArcs (C.y :: L)) := by
      simpa only [faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        split_face d C.y L R hq.1 hq.2
    have ht : (cycleArcs (d :: R)).Perm (cycleArcs (C.x :: b :: c :: d :: C.rest)) := by
      simpa only [List.cons_append,List.append_assoc,List.nil_append,R] using
        rotate_prefix_arcs d [C.x,b,c] C.rest |>.symm
    exact (((join.trans hrot).map _).trans hs).trans
      (List.perm_append_comm.trans ((ht.trans (C.step_arcs [b,c,d])).append_left _))

end Cut
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Cut.swap
