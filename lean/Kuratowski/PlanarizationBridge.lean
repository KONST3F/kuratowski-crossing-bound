import Kuratowski.OpenedSubdivision
import Kuratowski.Degrees

/-! Typed interface from the referee's complete face-turn book to
actual inverse planarization. Ordinary corners include true original
vertices and auxiliary degree-two bends; a crossing instead opens into
four mouths and two diagonals. Routes are genuine graph subdivisions. -/
namespace Kuratowski.Rotation

open Kuratowski.PL
open Kuratowski.PL.FragmentRecovery
open Kuratowski.BoundaryCodes.Matching.Inverse
open Classical
noncomputable section

variable {α V₁ E₁ : Type} [DecidableEq α]

structure EulerBook (fs : FaceBook α) (tree chords : List (α×α)) where
  wordNodup : fs.flatten.Nodup
  words_nonempty : ∀ s∈fs,s≠[]
  ribbons_nodup : (pairedDarts (tree ++ chords)).Nodup
  ends_admissible : admissiblePairs fs.flatten (tree ++ chords)
  cycle_free_tree : AcyclicBook fs tree
  spanning_count : fs.length=tree.length+1
  faces : FaceBook α
  faces_nodup : faces.flatten.Nodup
  faces_nonempty : ∀ s∈faces,s≠[]
  successor_rel : (weave (tree ++ chords) (faceArcs fs)).Perm (faceArcs faces)
  euler_two : faces.length + fs.length = (tree ++ chords).length + 2

namespace EulerBook
variable {fs : FaceBook α} {tree chords : List (α×α)} (B : EulerBook fs tree chords)

structure Retained where
  boundary : List α
  record : JoinLog fs tree [boundary]
  cells : RetainedCells fs boundary tree
  residual_no_interleave : ¬ interleaves boundary chords

include B in
private theorem retained_exists : Nonempty (Retained (fs:=fs) (tree:=tree) (chords:=chords)) := by
  obtain ⟨w,J,_,_,_,_,hInt⟩ := euler₂_tree_to_room fs tree chords B.wordNodup
    B.words_nonempty B.ribbons_nodup B.ends_admissible B.cycle_free_tree B.spanning_count
    B.faces B.faces_nodup B.faces_nonempty B.successor_rel B.euler_two
  have H := List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using B.ribbons_nodup :
    (pairedDarts tree ++ pairedDarts chords).Nodup)
  let T := RetainedCells.ofJoin J B.wordNodup B.words_nonempty H.1
    (fun p hp => B.ends_admissible p (List.mem_append_left _ hp))
  exact ⟨⟨w,J,T,hInt⟩⟩

def retained : Retained (fs:=fs) (tree:=tree) (chords:=chords) := Classical.choice (B.retained_exists)

end EulerBook

variable {V B E : Type*} {m : ℕ}

abbrev Ordinary (V B : Type*) := V⊕B
def originalLabel (v : V) : Label (Ordinary V B) m := Sum.inl (Sum.inl v)
def bendLabel (b : B) : Label (Ordinary V B) m := Sum.inl (Sum.inr b)
def mouthLabel (k : Fin m) (p : Fin 4) : Label (Ordinary V B) m := Sum.inr (k,p)

variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α}
  {tree chords : List (α×α)}

structure PlanarizationSeed (Q : EulerBook fs tree chords)
    (D : GraphDarts H F₁ fs tree chords) (V B : Type*) (m : ℕ) where
  no_loops : H.Loopless
  normal : Ordinary V B↪V₁
  crossing : Fin m↪V₁
  apart : ∀ x k, normal x≠crossing k
  turns : ∀ k, Q.retained.cells.mateData.AlternatingFour
    (D.vertexSlot Q.retained.cells Q.words_nonempty (crossing k))
  start : F₁→Label (Ordinary V B) m
  stop : F₁→Label (Ordinary V B) m
  fits_start : ∀ e, Fits (fun v => D.vertexSlot Q.retained.cells Q.words_nonempty (normal v))
    (fun k => D.vertexSlot Q.retained.cells Q.words_nonempty (crossing k))
    turns (start e) (D.recipe Q.retained.cells Q.ends_admissible Q.ribbons_nodup no_loops e).first
  fits_stop : ∀ e, Fits (fun v => D.vertexSlot Q.retained.cells Q.words_nonempty (normal v))
    (fun k => D.vertexSlot Q.retained.cells Q.words_nonempty (crossing k))
    turns (stop e) (D.recipe Q.retained.cells Q.ends_admissible Q.ribbons_nodup no_loops e).last

namespace PlanarizationSeed
variable {Q : EulerBook fs tree chords} {D : GraphDarts H F₁ fs tree chords}
variable (S : PlanarizationSeed Q D V B m)

def layout : Layout Q.retained.cells.mateData (Ordinary V B) F₁ m :=
  Layout.ofRotation D Q.retained.cells Q.words_nonempty Q.ends_admissible Q.ribbons_nodup
    S.no_loops Q.retained.residual_no_interleave S.normal S.crossing S.apart S.turns S.start S.stop
    S.fits_start S.fits_stop

variable (G : Graph V E) (F : Finset E)

/-- Everything here is finite graph data: an actual subdivision after
opening each crossing into two diagonal fragment edges. No geometry
of the original drawing is an input. -/
structure Paths where
  opened : S.layout.pieces.OpenedSubdivision G F
  original : ∀ v, opened.S.branch v=originalLabel v
  bends_used : ∀ b : B, ∃ e : F, (opened.S.wire e).Interior (bendLabel b)

namespace Paths
variable {S G F} (P : S.Paths G F)

def recover : Drawing G F := P.opened.recover

theorem recover_crossings : P.recover.crossings=m := rfl
theorem recover_endpoints (v : V) :
    P.recover.curves.place v = S.layout.labelPoint (originalLabel v) := by
  change S.layout.labelPoint (P.opened.S.branch v)=_
  rw [P.original]

theorem recover_event (k : Fin m) :
    (P.recover.event k).location=S.layout.event k ∧
      (P.recover.event k).first=P.opened.owner (Layout.leftFrag k) ∧
      (P.recover.event k).second=P.opened.owner (Layout.rightFrag k) :=
  ⟨rfl,rfl,rfl⟩

theorem recover_cost (w : E→ℕ) :
    P.recover.certificate.cost w = (List.ofFn
      (fun k : Fin m => w (P.opened.owner (Layout.leftFrag k)).val *
        w (P.opened.owner (Layout.rightFrag k)).val)).sum :=
  P.opened.recover_cost w

theorem bend_not_branch (b : B) (v : V) : bendLabel (m:=m) b ≠ P.opened.S.branch v := by
  rw [P.original]
  intro h
  change (Sum.inl (Sum.inr b) : Label (Ordinary V B) m)=Sum.inl (Sum.inl v) at h
  have H : (Sum.inr b : Ordinary V B)=Sum.inl v := Sum.inl.inj h
  cases H

theorem internal_degree_two [Fintype F₁] (X : Label (Ordinary V B) m)
    (hNB : ∀ v, X≠P.opened.S.branch v) (hx : ∃ e : F, (P.opened.S.wire e).Interior X) :
    S.layout.pieces.opened.degreeOn Finset.univ X = 2 := by
  let K := S.layout.pieces.opened
  obtain ⟨e,he⟩ := hx
  let W := P.opened.S.wire e
  have he' : W.Interior X := he
  have hAll : (Finset.univ.filter fun a => K.Incident a X) =
      W.edges.filter fun a => K.Incident a X := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨?_,fun h => h.2⟩
    intro hX
    obtain ⟨f,hf⟩ := P.opened.cover a
    obtain ⟨i,hi⟩ := (P.opened.S.wire f).incident_vertex hf hX
    have i0 : i≠0 := by
      intro h
      rw [h,(P.opened.S.wire f).first] at hi
      exact hNB _ hi.symm
    have i1 : i≠Fin.last (P.opened.S.wire f).length := by
      intro h
      rw [h,(P.opened.S.wire f).last] at hi
      exact hNB _ hi.symm
    have hF : (P.opened.S.wire f).Interior X := ⟨i,i0,i1,hi⟩
    have hEq : e=f := by
      by_contra hn
      exact P.opened.S.internal_disjoint e f hn X he' hF
    have hW : a∈(P.opened.S.wire e).edges := hEq.symm ▸ hf
    exact ⟨hW,hX⟩
  change K.degreeOn Finset.univ X=2
  rw [Graph.degreeOn_eq,hAll,← Graph.degreeOn_eq]
  apply le_antisymm (W.degree_le_two X)
  obtain ⟨i,i0,i1,hi⟩ := he'
  let j := i.pred i0
  have hj : j.succ=i := Fin.succ_pred i i0
  have hIt : i.val<W.length := by
    have H := i.isLt
    have H' : i.val≠W.length := fun h => i1 (Fin.ext h)
    omega
  let l : Fin W.length := ⟨i.val,hIt⟩
  have hl : l.castSucc=i := Fin.ext rfl
  have hneq : W.edge j≠W.edge l := by
    intro h
    have hv := congrArg Fin.val (W.edge.injective h)
    have hJ : j.val+1=i.val := congrArg Fin.val hj
    change j.val = i.val at hv
    omega
  rw [Graph.degreeOn_eq]
  have sub : ({W.edge j,W.edge l} : Finset (Frag F₁ m)) ⊆
      W.edges.filter (fun a => K.Incident a X) := by
    intro a ha
    rw [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with (rfl|rfl)
    · exact Finset.mem_filter.mpr ⟨(W.mem_edges _).mpr ⟨j,rfl⟩,
        ((congrArg W.vertex hj).trans hi) ▸ (W.adjacent j).incident_right⟩
    · exact Finset.mem_filter.mpr ⟨(W.mem_edges _).mpr ⟨l,rfl⟩,
        ((congrArg W.vertex hl).trans hi) ▸ (W.adjacent l).incident_left⟩
  have H := Finset.card_le_card sub
  simpa [hneq] using H

include P in
theorem bend_degree_two [Fintype F₁] (b : B) :
    S.layout.pieces.opened.degreeOn Finset.univ (bendLabel b) = 2 :=
  P.internal_degree_two _ (P.bend_not_branch b) (P.bends_used b)

theorem mouth_not_branch (k : Fin m) (p : Fin 4) (v : V) :
    mouthLabel (V:=V) (B:=B) k p ≠ P.opened.S.branch v := by
  rw [P.original]
  intro h
  change (Sum.inr (k,p) : Label (Ordinary V B) m)=Sum.inl (Sum.inl v) at h
  cases h

include P in
theorem mouth_degree_two [Fintype F₁] (k : Fin m) (p : Fin 4) :
    S.layout.pieces.opened.degreeOn Finset.univ (mouthLabel k p) = 2 := by
  have ha : ∃ a : Frag F₁ m, S.layout.pieces.opened.Incident a (mouthLabel k p) := by
    fin_cases p
    · exact ⟨Layout.leftFrag k,Or.inl rfl⟩
    · exact ⟨Layout.rightFrag k,Or.inl rfl⟩
    · exact ⟨Layout.leftFrag k,Or.inr rfl⟩
    · exact ⟨Layout.rightFrag k,Or.inr rfl⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨e,he⟩ := P.opened.cover a
  obtain ⟨i,hi⟩ := (P.opened.S.wire e).incident_vertex he ha
  refine P.internal_degree_two _ (P.mouth_not_branch k p) ⟨e,i,?_,?_,hi⟩
  · intro j
    rw [j,(P.opened.S.wire e).first] at hi
    exact P.mouth_not_branch k p _ hi.symm
  · intro j
    rw [j,(P.opened.S.wire e).last] at hi
    exact P.mouth_not_branch k p _ hi.symm

end Paths
end PlanarizationSeed

end
end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.EulerBook.retained
#print axioms Kuratowski.Rotation.PlanarizationSeed.layout
#print axioms Kuratowski.Rotation.PlanarizationSeed.Paths.recover
#print axioms Kuratowski.Rotation.PlanarizationSeed.Paths.recover_cost
#print axioms Kuratowski.Rotation.PlanarizationSeed.Paths.bend_degree_two
#print axioms Kuratowski.Rotation.PlanarizationSeed.Paths.mouth_degree_two

