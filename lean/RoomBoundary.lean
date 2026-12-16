
import Kuratowski.RotationCells

/-! Oriented boundary words after a chord traverses distinct old cells.
Each partial chord segment joins two frozen slots of a single old cell.
Actual planarization at an old edge inserts its new turn slots via the
degree-four computation at the end of this file. -/
namespace Kuratowski.RoomBoundary

open Rotation

variable {α : Type} [DecidableEq α]

inductive CellEdit (α : Type)
  | keep : List α → CellEdit α
  | cut : α → α → List α → List α → CellEdit α

def CellEdit.before : CellEdit α → List α
  | .keep w => w
  | .cut a b l r => a :: (l ++ b :: r)

def CellEdit.after : CellEdit α → List (List α)
  | .keep w => [w]
  | .cut a b l r => [a :: r,b :: l]

def CellEdit.segments : CellEdit α → List (α×α)
  | .keep _ => []
  | .cut a b _ _ => [(a,b)]

omit [DecidableEq α] in
theorem CellEdit.uses_same_darts (d : CellEdit α) : d.before.Perm d.after.flatten := by
  cases d with
  | keep w => simp [CellEdit.before,CellEdit.after]
  | cut a b l r =>
    simp only [CellEdit.before,CellEdit.after,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.cons_append]
    exact ((List.perm_append_comm (l₁:=l) (l₂:=b::r)).trans
      (List.perm_middle (a:=b) (l₁:=r) (l₂:=l)).symm).cons a

theorem CellEdit.own_weave (d : CellEdit α) (hN : d.before.Nodup) :
    (weave d.segments (cycleArcs d.before)).Perm (faceArcs d.after) := by
  cases d with
  | keep w => simp [CellEdit.before,CellEdit.segments,weave,CellEdit.after,faceArcs]
  | cut a b l r =>
    have H := split_chunks_avoid a b l r hN
    exact split_face a b l r H.1 H.2

omit [DecidableEq α] in
theorem CellEdit.paired_mem (d : CellEdit α) {v : α} (h : v∈pairedDarts d.segments) :
    v∈d.before := by
  cases d with
  | keep w => simp [CellEdit.segments,pairedDarts] at h
  | cut a b l r =>
    have h' : v=a ∨ v=b := by simpa [CellEdit.segments,pairedDarts] using h
    obtain (rfl | rfl) := h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

theorem weave_append_arcs (p : List (α×α)) (r s : List (α×α)) :
    weave p (r++s) = weave p r ++ weave p s := by
  simp [weave_is_treeMate,List.map_append]

theorem weave_unchanged_sources (ps : List (α×α)) (arcs : List (α×α))
    (hAvoid : ∀ a b, (a,b)∈arcs → a∉pairedDarts ps) :
    weave ps arcs=arcs := by
  rw [weave_is_treeMate]
  calc
    _ = arcs.map id := by
      exact List.map_congr_left (fun p hp => Prod.ext (treeMate_fixed (hAvoid p.1 p.2 hp)) rfl)
    _ = _ := List.map_id _

def inputBook (edits : List (CellEdit α)) : List (List α) := edits.map CellEdit.before

def outputBook (edits : List (CellEdit α)) : List (List α) := edits.flatMap CellEdit.after

def actualSegments (edits : List (CellEdit α)) : List (α×α) := edits.flatMap CellEdit.segments

omit [DecidableEq α] in
theorem book_darts (edits : List (CellEdit α)) :
    (inputBook edits).flatten.Perm (outputBook edits).flatten := by
  induction edits with
  | nil => exact List.Perm.refl _
  | cons d ds ih =>
    simp only [inputBook,outputBook,List.map_cons,List.flatMap_cons,List.flatten_cons,List.flatten_append]
    exact d.uses_same_darts.append ih

omit [DecidableEq α] in
theorem book_length (edits : List (CellEdit α)) :
    (outputBook edits).length = (inputBook edits).length+(actualSegments edits).length := by
  induction edits with
  | nil => rfl
  | cons d ds ih =>
    simp only [inputBook,outputBook,actualSegments,List.map_cons,List.flatMap_cons,List.length_cons,
      List.length_append] at *
    rw [ih]
    cases d <;> simp only [CellEdit.segments,CellEdit.after,List.length_cons,List.length_nil] <;> omega

omit [DecidableEq α] in
theorem segments_darts_used (edits : List (CellEdit α)) {x : α}
    (h : x ∈ pairedDarts (actualSegments edits)) : x ∈ (inputBook edits).flatten := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,hq⟩ := List.mem_flatMap.mp hp
  have H := d.paired_mem (List.mem_flatMap.mpr ⟨p,hq,hx⟩)
  exact List.mem_flatten.mpr ⟨d.before,List.mem_map.mpr ⟨d,hd,rfl⟩,H⟩

/-- Apply the exact chord-piece rotations in every affected old face. Since
old face darts are disjoint, no selected pair in one face can move a corner
of another face. This constructs all new face words, not just their number. -/
theorem boundary_surgery (edits : List (CellEdit α)) (hN : (inputBook edits).flatten.Nodup) :
    (weave (actualSegments edits) (faceArcs (inputBook edits))).Perm
      (faceArcs (outputBook edits)) := by
  induction edits with
  | nil => exact List.Perm.refl _
  | cons d ds ih =>
    have H : (d.before ++ (inputBook ds).flatten).Nodup := hN
    have ⟨hO,hT,hDis⟩ := List.nodup_append.mp H
    have hT' (a b : α) (hab : (a,b) ∈ faceArcs (inputBook ds)) : a ∉ pairedDarts d.segments := by
      intro hp
      have ha := d.paired_mem hp
      have H' : (faceArcs (inputBook ds)).map Prod.fst = (inputBook ds).flatten := by
        simp [faceArcs,List.map_flatMap,map_src_cycleArcs]
      have HS : a ∈ (faceArcs (inputBook ds)).map Prod.fst := List.mem_map.mpr ⟨(a,b),hab,rfl⟩
      exact hDis _ ha _ (H' ▸ HS) rfl
    have hD' (a b : α) (hab : (a,b) ∈ faceArcs d.after) :
        a ∉ pairedDarts (actualSegments ds) := by
      intro hp
      have ha := segments_darts_used ds hp
      have H' : (faceArcs d.after).map Prod.fst = d.after.flatten := by
        simp [faceArcs,List.map_flatMap,map_src_cycleArcs]
      have HS : a ∈ (faceArcs d.after).map Prod.fst := List.mem_map.mpr ⟨(a,b),hab,rfl⟩
      have HS' := d.uses_same_darts.mem_iff.mpr (H' ▸ HS)
      exact hDis _ HS' _ ha rfl
    change (weave (d.segments ++ actualSegments ds)
      (cycleArcs d.before ++ faceArcs (inputBook ds))).Perm
        (faceArcs (d.after ++ outputBook ds))
    rw [weave_append,weave_append_arcs,weave_unchanged_sources _ _ hT']
    have A := (d.own_weave hO).append_right (faceArcs (inputBook ds))
    have AP := weave_preserves_perm (actualSegments ds) A
    simp only [weave_append_arcs] at AP ⊢
    rw [weave_unchanged_sources _ _ hD'] at AP
    simpa only [faceArcs,List.flatMap_append] using AP.trans ((ih hT).append_left (faceArcs d.after))

/-- The wrapper feeding the Euler certificate: all newly produced words
are unambiguously tied to their rotation, with unchanged dart inventory
and exact count of new subsegments. -/
theorem chord_boundary_step (edits : List (CellEdit α)) (hN : (inputBook edits).flatten.Nodup) :
    (weave (actualSegments edits) (faceArcs (inputBook edits))).Perm (faceArcs (outputBook edits)) ∧
    (inputBook edits).flatten.Perm (outputBook edits).flatten ∧
    (outputBook edits).length = (inputBook edits).length+(actualSegments edits).length :=
  ⟨boundary_surgery edits hN,book_darts edits,book_length edits⟩


/-- Local CCW cyclic word at a transverse old/new crossing: b,d are the
opposite old-edge darts; c,e are the opposite new-edge darts. They alternate
because this is a transverse crossing. The reverse handedness is obtained
by exchanging the names c,e. -/
def crossingTurn (old : α → α) (b c d e x : α) : α :=
  if x=b then c else if x=c then d else if x=d then e else if x=e then b else old x

def provisionalFace (old : α→α) (a f b c d e x : α) : α :=
  crossingTurn old b c d e (treeMate [(a,b),(d,f)] x)

/-- Subdivide the old edge a↔f and reserve the two *inactive* new darts.
The forward old face arc a→old f is now a→c→d→old f, and the reverse
old face arc f→old a is f→e→b→old a. Thus each new reserved slot is
on its own required side without changing the number of face words. -/
theorem crossing_reserves_its_two_sides (old : α→α) (a f b c d e : α)
    (hN : ([a,f,b,c,d,e] : List α).Nodup) :
    let F := provisionalFace old a f b c d e
    F a=c ∧ F c=d ∧ F d=old f ∧ F f=e ∧ F e=b ∧ F b=old a := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hN
  dsimp only [provisionalFace]
  grind [crossingTurn,treeMate,swapDart]

omit [DecidableEq α] in
theorem insert_turn_word (a c d v : α) (tail : List α) :
    cycleArcs (a :: c :: d :: v :: tail) =
      ([(a,c),(c,d),(d,v)] : List (α×α)) ++ pathArcs v tail a := rfl

end Kuratowski.RoomBoundary

#print axioms Kuratowski.RoomBoundary.chord_boundary_step

#print axioms Kuratowski.RoomBoundary.crossing_reserves_its_two_sides
