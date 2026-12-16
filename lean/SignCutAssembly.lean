
import RoomBoundary

/-! Assemble a cut along the actual distinct sign cells met by its subsegments.
A sign key selects an old face; the endpoint pair is located in that actual
cyclic boundary list. Rotation of representatives and face reordering are
certified, not assumptions on the resulting crossing count or Euler mark. -/
namespace Kuratowski.SignCutAssembly

open Rotation RoomBoundary

variable {α S : Type} [DecidableEq α]

structure Segment (S α : Type) where
  sign : S
  departure : α
  arrival : α

def Segment.ends (x : Segment S α) : α×α := (x.departure,x.arrival)

def words (faces : List (S × List α)) : List (List α) := faces.map Prod.snd

def Segment.matched (faces : List (S × List α)) (s : Segment S α) : Prop :=
  ∃ w, (s.sign,w) ∈ faces ∧ s.departure ∈ w ∧ s.arrival ∈ w ∧ s.departure ≠ s.arrival

omit [DecidableEq α] in
theorem cut_rotate (w : List α) (a b : α) (ha : a∈w) (hb : b∈w) (hab : a≠b) :
    ∃ l r, w.Perm (CellEdit.cut (α:=α) a b l r).before ∧
      (cycleArcs w).Perm (cycleArcs (CellEdit.cut (α:=α) a b l r).before) := by
  obtain ⟨p,q,hE⟩ := List.mem_iff_append.mp ha
  have H : w.Perm (a :: (q ++ p)) := by
    rw [hE]
    exact List.perm_append_comm
  have hB : b∈q++p := (List.mem_cons.mp (H.mem_iff.mp hb)).resolve_left (fun h => hab h.symm)
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hB
  refine ⟨l,r,?_ ,?_⟩
  · simpa only [CellEdit.before,he] using H
  · rw [hE]
    simpa only [CellEdit.before,he] using rotate_prefix_arcs a p q

omit [DecidableEq α] in
theorem distinct_matched_survives {s t : Segment S α} (hne : t.sign ≠ s.sign)
    {w : List α} {pre post : List (S×List α)}
    (ht : t.matched (pre++(s.sign,w)::post)) : t.matched (pre ++ post) := by
  obtain ⟨v,hv,ha,hb,hab⟩ := ht
  have hIn : (t.sign,v) ∈ pre ++ post := by
    obtain (h | h) := List.mem_append.mp hv
    · exact List.mem_append_left _ h
    · obtain (eq | hh) := List.mem_cons.mp h
      · exact (hne (congrArg Prod.fst eq)).elim
      · exact List.mem_append_right _ hh
  exact ⟨v,hIn,ha,hb,hab⟩

omit [DecidableEq α] in
theorem raw_cut_edits (faces : List (S × List α)) (segments : List (Segment S α))
    (hKey : (segments.map Segment.sign).Nodup) (hMatch : ∀ s∈segments, s.matched faces) :
    ∃ edits : List (CellEdit α),
      (words faces).flatten.Perm (inputBook edits).flatten ∧
      (faceArcs (words faces)).Perm (faceArcs (inputBook edits)) ∧

      actualSegments edits = segments.map Segment.ends ∧
      (inputBook edits).length = faces.length := by
  induction segments generalizing faces with
  | nil =>
    refine ⟨(words faces).map CellEdit.keep,?_ ,?_ ,?_ ,by simp [inputBook,words]⟩
    · simp [inputBook,CellEdit.before,List.map_map,Function.comp_def]
    · simp [inputBook,CellEdit.before,List.map_map,Function.comp_def]
    · simp [actualSegments,CellEdit.segments,List.flatMap_map]
  | cons s ss ih =>
    obtain ⟨w,hw,hf,ht,hn⟩ := hMatch s List.mem_cons_self
    obtain ⟨pre,post,HF⟩ := List.mem_iff_append.mp hw
    have H := List.nodup_cons.mp hKey
    have restMatch (t : Segment S α) (h : t∈ss) : t.matched (pre++post) := by
      have ne : t.sign ≠ s.sign := fun he => H.1 (List.mem_map.mpr ⟨t,h,he⟩)
      exact distinct_matched_survives ne (HF ▸ hMatch t (List.mem_cons_of_mem _ h))
    obtain ⟨rest,hD,hA,hS,hL⟩ := ih (pre++post) H.2 restMatch
    obtain ⟨l,r,hRot,hRotA⟩ := cut_rotate w s.departure s.arrival hf ht hn
    let edit : CellEdit α := .cut s.departure s.arrival l r
    have hBook : (words faces).Perm (w :: words (pre++post)) :=
      (HF ▸ List.perm_middle).map Prod.snd
    refine ⟨edit::rest,?_ ,?_ ,?_ ,?_⟩
    · exact hBook.flatten.trans (hRot.append hD)
    · exact (hBook.flatMap_right cycleArcs).trans (hRotA.append hA)
    · change (s.departure,s.arrival) :: actualSegments rest = (s.departure,s.arrival) :: List.map Segment.ends ss
      rw [hS]
    · simp only [inputBook,List.map_cons,List.length_cons]
      change (inputBook rest).length+1 = faces.length
      simp only [hL,HF,List.length_append,List.length_cons]
      omega

/-- Every actual cut subsegment belongs to its indicated previously
established face, and distinct keys ensure each old face is edited once.
The output contains the real cyclic rotations after activating all pieces
of the chord. -/
theorem insert_labelled_chord (faces : List (S × List α)) (segments : List (Segment S α))
    (hN : (words faces).flatten.Nodup) (hKey : (segments.map Segment.sign).Nodup)
    (hMatch : ∀ s∈segments, s.matched faces) :
    ∃ fs : List (List α),
      (weave (segments.map Segment.ends) (faceArcs (words faces))).Perm (faceArcs fs) ∧
      (words faces).flatten.Perm fs.flatten ∧
      fs.length = (words faces).length + segments.length := by
  obtain ⟨edits,hD,hA,hS,hL⟩ := raw_cut_edits faces segments hKey hMatch
  have H := chord_boundary_step edits (hD.nodup hN)
  have L : (inputBook edits).length = (words faces).length := by simpa [words] using hL
  refine ⟨outputBook edits,?_ ,hD.trans H.2.1,?_⟩
  · rw [← hS]
    exact (weave_preserves_perm _ hA).trans H.1
  · rw [H.2.2,L,hS,List.length_map]

end Kuratowski.SignCutAssembly
#print axioms Kuratowski.SignCutAssembly.insert_labelled_chord
