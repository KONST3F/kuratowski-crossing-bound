
import Kuratowski.RotationCells
import RoomEuler

/-! Consumer for an oriented cellulation certificate. To use it geometrically,
walk each convex polygon boundary with the cell on a fixed side and check at
each crossing or seam that the next boundary segment is the next outgoing
dart after reversal in the local vertex rotation. No topological invariant
is supplied as an axiom. -/
namespace Kuratowski.RoomRotation

open Rotation RoomEuler

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem pairbook_perm_of_successor (P Q : List (α × α)) (succ : α → α)
    (hSrc : (P.map Prod.fst).Perm (Q.map Prod.fst))
    (hP : ∀ a b, (a,b)∈P → b=succ a) (hQ : ∀ a b, (a,b)∈Q → b=succ a) :
    P.Perm Q := by
  let f := fun a => (a,succ a)
  have Hp : (P.map Prod.fst).map f = P := by
    calc
      _ = P.map (f ∘ Prod.fst) := List.map_map
      _ = P.map id := List.map_congr_left (l:=P) (fun x hx => Prod.ext rfl (hP x.1 x.2 hx).symm)
      _ = P := List.map_id P
  have Hq : (Q.map Prod.fst).map f = Q := by
    calc
      _ = Q.map (f ∘ Prod.fst) := List.map_map
      _ = Q.map id := List.map_congr_left (l:=Q) (fun x hx => Prod.ext rfl (hQ x.1 x.2 hx).symm)
      _ = Q := List.map_id Q
  rw [← Hp,← Hq]
  exact hSrc.map f

theorem mate_dart_perm (darts : List α) (ps : List (α × α)) (hN : darts.Nodup)
    (hD : (pairedDarts ps).Nodup) (hP : admissiblePairs darts ps) :
    (darts.map (treeMate ps)).Perm darts := by
  have H := treeMate_involutive hD
  have hM : (darts.map (treeMate ps)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hN.imp (fun hn he => hn (H.injective he))
  refine (List.perm_ext_iff_of_nodup hM hN).mpr ?_
  intro a
  constructor
  · intro hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact treeMate_mem hD hP hb
  · intro hm
    exact List.mem_map.mpr ⟨treeMate ps a,treeMate_mem hD hP hm,H a⟩

theorem weave_source_perm (vertexWords : List (List α)) (ps : List (α×α))
    (hVN : vertexWords.flatten.Nodup) (hD : (pairedDarts ps).Nodup)
    (hP : admissiblePairs vertexWords.flatten ps) :
    ((weave ps (faceArcs vertexWords)).map Prod.fst).Perm vertexWords.flatten := by
  rw [weave_is_treeMate,List.map_map]
  have H : ((faceArcs vertexWords).map Prod.fst).map (treeMate ps) =
      vertexWords.flatten.map (treeMate ps) := by
    have he : (faceArcs vertexWords).map Prod.fst = vertexWords.flatten := by
      simp [faceArcs,List.map_flatMap,map_src_cycleArcs]
    rw [he]
  rw [List.map_map] at H
  exact H ▸ mate_dart_perm vertexWords.flatten ps hVN hD hP

/-- This is the exact rotation face-book input required by
euler₂_tree_to_room. Checking a cyclic successor at every local geometric
corner suffices: the face lists need not start at any selected root dart. -/
theorem rotation_book_of_oriented_cells
    (vertexWords faceWords : List (List α)) (ps : List (α × α)) (next : α→α)
    (hVN : vertexWords.flatten.Nodup) (hD : (pairedDarts ps).Nodup)
    (hP : admissiblePairs vertexWords.flatten ps)
    (hUsed : vertexWords.flatten.Perm faceWords.flatten)
    (hVertex : ∀ a b, (a,b)∈faceArcs vertexWords → b=next a)
    (hFace : ∀ a b, (a,b)∈faceArcs faceWords → b=next (treeMate ps a)) :
    (weave ps (faceArcs vertexWords)).Perm (faceArcs faceWords) := by
  refine pairbook_perm_of_successor _ _ (next ∘ treeMate ps) ?_ ?_ hFace
  · have H := (weave_source_perm vertexWords ps hVN hD hP).trans hUsed
    have H' : (faceArcs faceWords).map Prod.fst = faceWords.flatten := by
      simp [faceArcs,List.map_flatMap,map_src_cycleArcs]
    exact H'.symm ▸ H
  · intro a b hab
    rw [weave_is_treeMate] at hab
    obtain ⟨⟨c,d⟩,hcd,h⟩ := List.mem_map.mp hab
    change (treeMate ps c,d) = (a,b) at h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    rw [← ha,← hb,Function.comp_apply,treeMate_involutive hD c]
    exact hVertex c d hcd

/-- Add the outside cell to the room ledger. Together with the exact local
oriented successor test, these are literally the two book/Euler premises of
the retained-tree rotation theorem. The Euler proof is independent of the
list chosen to represent each cell boundary. -/
theorem rotation_certificate
    (vertexWords faceWords : List (List α)) (ps : List (α×α)) (next : α→α)
    (boundary : Nat) (events : List Nat)
    (hVN : vertexWords.flatten.Nodup) (hD : (pairedDarts ps).Nodup)
    (hP : admissiblePairs vertexWords.flatten ps)
    (hUsed : vertexWords.flatten.Perm faceWords.flatten)
    (hVertex : ∀ a b, (a,b)∈faceArcs vertexWords → b=next a)
    (hFace : ∀ a b, (a,b)∈faceArcs faceWords → b=next (treeMate ps a))
    (hV : vertexWords.length = (ledger (Counts.initial boundary) events).vertices)
    (hE : ps.length = (ledger (Counts.initial boundary) events).edges)
    (hF : faceWords.length = (ledger (Counts.initial boundary) events).insideFaces+1) :
    (weave ps (faceArcs vertexWords)).Perm (faceArcs faceWords) ∧
      faceWords.length + vertexWords.length = ps.length+2 := by
  refine ⟨rotation_book_of_oriented_cells vertexWords faceWords ps next hVN hD hP hUsed hVertex hFace,?_⟩
  have H := room_euler boundary events
  unfold Counts.diskEuler at H
  omega

end Kuratowski.RoomRotation

#print axioms Kuratowski.RoomRotation.rotation_certificate
