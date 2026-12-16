
import FaceClip

/-! Repeated actual chord insertion into one room. Each stage's oriented
book and owner function are outputs of the previous cut. Internal contacts
are supplied in their geometric order and adjacent contacts *generate*
the next segments, so the exact face increase is not an input. -/
namespace Kuratowski.RoomInduction

open Rotation RoomBoundary RoomSplice RoomEuler SignCutAssembly SignedRoom DartOwnership
open DartSignRun ParabolaCut
variable {D : Type} [DecidableEq D]

structure Contact (D : Type) where
  towardsPrevious : D
  towardsNext : D

def activePieces (start finish : D) : List (Contact D) → List (D×D)
  | [] => [(start,finish)]
  | c::rs => (start,c.towardsPrevious) :: activePieces c.towardsNext finish rs

omit [DecidableEq D] in
@[simp] theorem activePieces_length (start finish : D) (cs : List (Contact D)) :
    (activePieces start finish cs).length=cs.length+1 := by
  induction cs generalizing start with
  | nil => rfl
  | cons c rs ih => simp [activePieces,ih]

abbrev Book (D : Type) := List (List Bool × List D)

def labelledCorners (B : Book D) : List (List Bool × D) :=
  B.flatMap (fun f => f.2.map (Prod.mk f.1))

omit [DecidableEq D] in
theorem mem_labelledCorners (B : Book D) (s : List Bool) (d : D) :
    (s,d)∈labelledCorners B ↔ ∃ w, (s,w)∈B ∧ d∈w := by
  constructor
  · intro hd
    obtain ⟨⟨t,l⟩,ht,hx⟩ := List.mem_flatMap.mp hd
    obtain ⟨x,hm,he⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨l,ht,hm⟩
  · rintro ⟨w,hw,hd⟩
    exact List.mem_flatMap.mpr ⟨(s,w),hw,List.mem_map.mpr ⟨d,hd,rfl⟩⟩

omit [DecidableEq D] in
theorem labelledCorners_darts (B : Book D) :
    (labelledCorners B).map Prod.snd=(words B).flatten := by
  induction B with
  | nil => rfl
  | cons f fs ih =>
    simp [labelledCorners,words,List.map_map,Function.comp_def] at *
    rw [ih]

omit [DecidableEq D] in
theorem owner_of_labelledCorners_perm {P Q : Book D} (own : D→List Bool)
    (h : Owner own P) (hPerm : (labelledCorners P).Perm (labelledCorners Q)) : Owner own Q := by
  intro s w hw d hd
  obtain ⟨v,hv,hm⟩ := (mem_labelledCorners P s d).mp
    (hPerm.mem_iff.mpr ((mem_labelledCorners Q s d).mpr ⟨w,hw,hd⟩))
  exact h _ _ hv d hm

/-- Input is old physical signed words, before the proposed chord. The two
permutation fields identify slot-rotated representations of literally the
same expanded old cells. No output face word, count, or sign map is
specified in the structure. -/
structure PreparedCut (D : Type) (before : Book D) where
  height : ℝ
  chord : Chord height
  physical : D → Segment Plane
  inserted : D → List D
  edits : List (Clip D (List Bool))
  start : D
  finish : D
  internal : List (Contact D)
  markedNormalized : (labelledCorners (signedExpand inserted before)).Perm
    (labelledCorners (inputSigned edits))
  turnedNormalized : (faceArcs (expandBook inserted (words before))).Perm (faceArcs (words (inputSigned edits)))
  normalizedFaceCount : (inputSigned edits).length = before.length
  noRepeatedDarts : (words (signedExpand inserted before)).flatten.Nodup
  exactPieces : (actualSegments (edits.map Clip.raw)).Perm (activePieces start finish internal)
  actualGeometry : ∀ e∈edits, e.geometric chord physical

def PreparedCut.crossings {B : Book D} (d : PreparedCut D B) : Nat := d.internal.length

noncomputable def PreparedCut.after {B : Book D} (d : PreparedCut D B) : Book D :=
  appendSigns (outputSigned d.chord d.physical d.edits)

noncomputable def PreparedCut.owner {B : Book D} (d : PreparedCut D B)
    (old : D→List Bool) (a : D) : List Bool :=
  old (findParent d.inserted (words B).flatten a) ++
    [newBit d.chord d.physical d.edits a]

omit [DecidableEq D] in
theorem PreparedCut.dartsNormalized {B : Book D} (d : PreparedCut D B) :
    (words (signedExpand d.inserted B)).flatten.Perm (words (inputSigned d.edits)).flatten := by
  have H := d.markedNormalized.map Prod.snd
  rwa [labelledCorners_darts,labelledCorners_darts] at H

/-- This step makes its own final owner function, retains the original
corner labels through genuinely simulated splices, and gives exact cyclic
successors of the resulting actual graph. -/
theorem PreparedCut.sound {B : Book D} (d : PreparedCut D B)
    (old : D→List Bool) (hOld : Owner old B) :
    Owner (d.owner old) d.after ∧
    (weave (activePieces d.start d.finish d.internal)
      ((faceArcs (words B)).flatMap (fun (u,v) => pathArcs u (d.inserted u) v))).Perm
      (faceArcs (words d.after)) ∧
    d.after.length=B.length+d.crossings+1 := by
  classical
  let old' := fun a => old (findParent d.inserted (words B).flatten a)
  have first := splice_computed_owner old d.inserted B hOld d.noRepeatedDarts
  have second := owner_of_labelledCorners_perm old' first d.markedNormalized
  have N := d.dartsNormalized.nodup d.noRepeatedDarts
  have H := signed_boundary_insert d.chord d.physical d.edits old' second N d.actualGeometry
  have A := appendSigns_owner _ _ (full_signed_owner d.chord d.physical d.edits old' second N d.actualGeometry)
  refine ⟨A,?_,?_⟩
  · have K := d.turnedNormalized
    rw [faceArcs_expand] at K
    have HN : (pairedDarts (actualSegments (d.edits.map Clip.raw))).Nodup := by
      -- Pair tags are literally the two reserved darts of each edited old face.
      have hN' := allTags_sublist d.edits |>.nodup N
      have hh : pairedDarts (actualSegments (d.edits.map Clip.raw)) =
          (allTags d.edits).map Prod.fst := by
        generalize d.edits = es
        induction es with
        | nil => rfl
        | cons e rs ih =>
          simp only [actualSegments,allTags,List.map_cons,List.flatMap_cons,pairedDarts,
            List.flatMap_append,List.map_append] at *
          rw [ih]
          cases e <;> rfl
      exact hh.symm ▸ hN'
    have hW := weave_disjoint_perm d.exactPieces HN
      ((faceArcs (words B)).flatMap (fun (u,v) => pathArcs u (d.inserted u) v))
    rw [PreparedCut.after,appendSigns_words]
    rw [← hW]
    exact (weave_preserves_perm _ K).trans H.1
  · change (appendSigns (outputSigned d.chord d.physical d.edits)).length = _
    have hL : (words (outputSigned d.chord d.physical d.edits)).length =
        (words (inputSigned d.edits)).length+(actualSegments (d.edits.map Clip.raw)).length := H.2.1
    have hActual := d.exactPieces.length_eq
    rw [activePieces_length] at hActual
    simp only [words,List.length_map] at hL
    rw [appendSigns,List.length_map,hL,d.normalizedFaceCount,hActual,PreparedCut.crossings]
    omega

inductive Chain (D : Type) [DecidableEq D] : Book D → List Nat → Book D → Prop
  | done (B : Book D) : Chain D B [] B
  | cut {B out : Book D} (d : PreparedCut D B) (e : List Nat)
      (rest : Chain D d.after e out) : Chain D B (d.crossings::e) out

/-- One repeatable owner invariant for any number of genuine prepared cuts.
Each proof step consumes the book computed by its predecessor. -/
theorem Chain.owner_and_faces {B out : Book D} {events : List Nat}
    (chain : Chain D B events out) (old : D→List Bool) (hOld : Owner old B) :
    (∃ next : D→List Bool, Owner next out) ∧ out.length = B.length+events.length+events.sum := by
  induction chain generalizing old with
  | done B => exact ⟨⟨old,hOld⟩,by simp⟩
  | cut d e rest ih =>
    have H := d.sound old hOld
    obtain ⟨K,L⟩ := ih (d.owner old) H.1
    refine ⟨K,?_⟩
    rw [L,H.2.2,List.length_cons,List.sum_cons]
    omega

/-- Begin in one room, one inside face. The exact geometric split chain
produces the inside face tally, rather than receiving it from an assumed
Euler certificate. For the actual room graph, verify its vertex/edge lists
by the boundary plus one crossing vertex and two additional fragments per
internal contact. -/
theorem Chain.one_room_euler {B out : Book D} {events : List Nat}
    (chain : Chain D B events out) (old : D→List Bool) (hOld : Owner old B)
    (one : B.length=1) (boundary V E : Nat)
    (v : V=boundary+events.sum) (e : E=boundary+events.length+2*events.sum) :
    out.length+1+V=E+2 := by
  have hL := (chain.owner_and_faces old hOld).2
  rw [hL,one,v,e]
  omega

end Kuratowski.RoomInduction

#print axioms Kuratowski.RoomInduction.PreparedCut.sound
#print axioms Kuratowski.RoomInduction.Chain.one_room_euler
