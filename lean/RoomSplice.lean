
import SignCutAssembly

/-! Literal insertion of crossing vertices and reserved new half-darts into
old face boundary words. Inactive slots do not manufacture a new face; their
only effect is to subdivide its cyclic successor path until a chord segment
pairs two selected slots. -/
namespace Kuratowski.RoomSplice
open Rotation SignCutAssembly
variable {α S : Type}

def expandWord (add : α → List α) (w : List α) : List α :=
  w.flatMap (fun x => x :: add x)

def expandBook (add : α → List α) (fs : List (List α)) : List (List α) :=
  fs.map (expandWord add)

theorem pathArcs_expand (add : α → List α) (a b : α) (xs : List α) :
    pathArcs a (add a ++ expandWord add xs) b =
      (pathArcs a xs b).flatMap (fun (u,v) => pathArcs u (add u) v) := by
  induction xs generalizing a with
  | nil => simp [expandWord,pathArcs]
  | cons p ps ih =>
    change pathArcs a (add a ++ p :: (add p ++ expandWord add ps)) b =
      (pathArcs a (p::ps) b).flatMap _
    rw [pathArcs_break]
    simp only [pathArcs,List.flatMap_cons,ih]

theorem cycleArcs_expand (add : α → List α) (w : List α) :
    cycleArcs (expandWord add w) =
      (cycleArcs w).flatMap (fun (u,v) => pathArcs u (add u) v) := by
  cases w with
  | nil => rfl
  | cons a xs => exact pathArcs_expand add a a xs

theorem faceArcs_expand (add : α → List α) (fs : List (List α)) :
    faceArcs (expandBook add fs) =
      (faceArcs fs).flatMap (fun (u,v) => pathArcs u (add u) v) := by
  induction fs with
  | nil => rfl
  | cons w rs ih =>
    simp only [expandBook,faceArcs,List.map_cons,List.flatMap_cons,List.flatMap_append] at *
    rw [cycleArcs_expand,ih]

theorem expandBook_old_face_count (add : α → List α) (fs : List (List α)) :
    (expandBook add fs).length=fs.length := List.length_map _

def signedExpand (add : α → List α) (fs : List (S × List α)) : List (S × List α) :=
  fs.map (fun p => (p.1,expandWord add p.2))

theorem signedExpand_erase_keys (add : α → List α) (fs : List (S × List α)) :
    words (signedExpand add fs)=expandBook add (words fs) := by
  simp [words,signedExpand,expandBook,List.map_map,Function.comp_def]

/-- Every old face key still occupies exactly the same one face, and each
slot included in one of its original dart splices now lies literally in the
expanded boundary list of that face. -/
theorem mem_expandWord (add : α → List α) (w : List α) (x : α) :
    x∈expandWord add w ↔ ∃ k∈w,x=k ∨ x∈add k := by
  rw [expandWord,List.mem_flatMap]
  simp only [List.mem_cons]

def Segment.anchored (add : α → List α) (fs : List (S × List α)) (s : Segment S α) : Prop :=
  ∃ w, (s.sign,w)∈fs ∧
    (∃ k∈w,s.departure=k ∨ s.departure∈add k) ∧
    (∃ k∈w,s.arrival=k ∨ s.arrival∈add k) ∧ s.departure ≠ s.arrival

theorem Segment.matched_after_splice (add : α → List α) (fs : List (S × List α))
    (s : Segment S α) (h : Segment.anchored add fs s) :
    s.matched (signedExpand add fs) := by
  obtain ⟨w,hw,ha,hb,hn⟩ := h
  exact ⟨expandWord add w,List.mem_map.mpr ⟨(s.sign,w),hw,rfl⟩,
    (mem_expandWord _ _ _).mpr ha,(mem_expandWord _ _ _).mpr hb,hn⟩

/-- All oriented successors of a spliced old book are computed even before
the actual new chord pieces are paired. To verify the provisional geometric
turn table it therefore suffices to check only the inserted paths. -/
theorem expanded_local_turn (add : α → List α) (fs : List (List α))
    (turn : α→α)
    (hTurn : ∀ a b, (a,b)∈faceArcs fs →
      ∀ p q, (p,q)∈pathArcs a (add a) b → q=turn p) :
    ∀ p q, (p,q)∈faceArcs (expandBook add fs) → q=turn p := by
  intro p q hp
  rw [faceArcs_expand] at hp
  obtain ⟨⟨a,b⟩,hab,hpq⟩ := List.mem_flatMap.mp hp
  exact hTurn a b hab p q hpq

variable [DecidableEq α]

/-- Verified finite one-chord step: split old darts at the physical
crossing locations without changing the old face inventory, then connect
the pairs of reserved half-darts with their actual contiguous chord
pieces. A sign-cell hypothesis addresses only physical endpoint anchoring,
not rotation or face count. -/
theorem insert_through_spliced_cells (add : α → List α) (fs : List (S × List α))
    (segments : List (Segment S α))
    (hN : (expandBook add (words fs)).flatten.Nodup)
    (hKey : (segments.map Segment.sign).Nodup)
    (hGeo : ∀ s∈segments, Segment.anchored add fs s) :
    ∃ out : List (List α),
      (weave (segments.map Segment.ends)
        ((faceArcs (words fs)).flatMap (fun (u,v) => pathArcs u (add u) v))).Perm (faceArcs out) ∧
      (expandBook add (words fs)).flatten.Perm out.flatten ∧
      out.length = (words fs).length+segments.length := by
  have hn : (words (signedExpand add fs)).flatten.Nodup := by
    rwa [signedExpand_erase_keys]
  obtain ⟨out,hB,hD,hL⟩ := insert_labelled_chord (signedExpand add fs) segments hn hKey
    (fun s hs => Segment.matched_after_splice _ _ _ (hGeo s hs))
  rw [signedExpand_erase_keys,faceArcs_expand] at hB
  rw [signedExpand_erase_keys] at hD
  rw [signedExpand_erase_keys,expandBook_old_face_count] at hL
  exact ⟨out,hB,hD,hL⟩

end Kuratowski.RoomSplice

#print axioms Kuratowski.RoomSplice.insert_through_spliced_cells
