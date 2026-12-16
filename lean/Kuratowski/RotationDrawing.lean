import Kuratowski.RotationCells
import Kuratowski.PlanarFromCells
import Kuratowski.ArcFlip

/-! A purely cyclic Euler-2 certificate with the graph's actual labelled
darts produces an actual zero-crossing drawing. Endpoint orientation
in the graph is irrelevant: every reversed wire uses actual PL reversal. -/
namespace Kuratowski.Rotation

open Kuratowski.PL
open BoundaryCodes.Matching
open Classical
noncomputable section

variable {α V E : Type} [DecidableEq α]

structure GraphDarts (G : Graph V E) (F : Finset E)
    (fs : FaceBook α) (tree chords : List (α×α)) where
  word : V→List α
  word_mem : ∀ v, word v∈fs
  word_inj : Function.Injective word
  darts : F→α×α
  left_mem : ∀ e : F, (darts e).1 ∈ word (G.ends e.val).1
  right_mem : ∀ e : F, (darts e).2 ∈ word (G.ends e.val).2
  ribbon : ∀ e : F, hasChord (tree ++ chords) (darts e).1 (darts e).2
  unique : ∀ e f : F, e≠f → ∀ a : α,
    (a=(darts e).1 ∨ a=(darts e).2) → ¬ (a=(darts f).1 ∨ a=(darts f).2)

namespace GraphDarts
variable {G : Graph V E} {F : Finset E} {fs : FaceBook α} {tree chords : List (α×α)}
variable (D : GraphDarts G F fs tree chords)
variable {w : List α} (T : RetainedCells fs w tree)

private def look (a : α) (ha : a ∈ w) : Fin w.length :=
  ⟨List.idxOf a w,List.idxOf_lt_length_iff.mpr ha⟩

private theorem look_read (a : α) (ha : a∈w) : w[look a ha]=a :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)

def firstSlot (e : F) : Fin w.length := look (D.darts e).1
  (T.darts.mem_iff.mp (List.mem_flatten.mpr ⟨_,D.word_mem _,D.left_mem e⟩))

def lastSlot (e : F) : Fin w.length := look (D.darts e).2
  (T.darts.mem_iff.mp (List.mem_flatten.mpr ⟨_,D.word_mem _,D.right_mem e⟩))

@[simp] theorem firstSlot_read (e : F) : w[D.firstSlot T e]=(D.darts e).1 := look_read ..
@[simp] theorem lastSlot_read (e : F) : w[D.lastSlot T e]=(D.darts e).2 := look_read ..

theorem distinct_slots (hp : admissiblePairs fs.flatten (tree ++ chords)) (e : F) :
    D.firstSlot T e ≠ D.lastSlot T e := by
  intro h
  have H := congrArg (fun i : Fin w.length => w[i]) h
  change w[D.firstSlot T e]=w[D.lastSlot T e] at H
  rw [D.firstSlot_read,D.lastSlot_read] at H
  exact (D.ribbon e).elim (fun h => (hp _ h).2.2 H) (fun h => (hp _ h).2.2 H.symm)

def orientedSlots (hp : admissiblePairs fs.flatten (tree ++ chords)) (e : F) :
    GenericRoom.Chord w.length :=
  if h : D.firstSlot T e<D.lastSlot T e then ⟨(D.firstSlot T e,D.lastSlot T e),h⟩
  else ⟨(D.lastSlot T e,D.firstSlot T e),lt_of_le_of_ne (le_of_not_gt h) (D.distinct_slots T hp e).symm⟩

theorem orientedSlots_forward (hp : admissiblePairs fs.flatten (tree ++ chords)) (e : F)
    (h : D.firstSlot T e<D.lastSlot T e) :
    (D.orientedSlots T hp e).val=(D.firstSlot T e,D.lastSlot T e) := by
  rw [orientedSlots,dite_eq_left h]

theorem orientedSlots_reverse (hp : admissiblePairs fs.flatten (tree ++ chords)) (e : F)
    (h : ¬ D.firstSlot T e<D.lastSlot T e) :
    (D.orientedSlots T hp e).val=(D.lastSlot T e,D.firstSlot T e) := by
  rw [orientedSlots,dite_eq_right h]

omit [DecidableEq α] in
private theorem hasChord_symm {ps : List (α×α)} {a b : α} : hasChord ps a b → hasChord ps b a :=
  Or.symm

omit [DecidableEq α] in
private theorem ribbon_side {a b : α} (h : hasChord (tree ++ chords) a b) :
    hasChord tree a b ∨ hasChord chords a b := by
  rcases h with (h|h)
  · exact (List.mem_append.mp h).imp Or.inl Or.inl
  · exact (List.mem_append.mp h).imp Or.inr Or.inr

theorem oriented_ribbon (hp : admissiblePairs fs.flatten (tree ++ chords)) (e : F) :
    let a := (D.orientedSlots T hp e).val
    hasChord tree w[a.1] w[a.2] ∨ hasChord chords w[a.1] w[a.2] := by
  by_cases h : D.firstSlot T e<D.lastSlot T e
  · simp only [D.orientedSlots_forward T hp e h,D.firstSlot_read,D.lastSlot_read]
    exact ribbon_side (D.ribbon e)
  · simp only [D.orientedSlots_reverse T hp e h,D.firstSlot_read,D.lastSlot_read]
    exact ribbon_side (hasChord_symm (D.ribbon e))

theorem first_owner (e : F) : T.owner (D.firstSlot T e)=D.word (G.ends e.val).1 := by
  apply T.owner_eq_of_mem _ (D.word_mem _)
  rw [D.firstSlot_read]
  exact D.left_mem e

theorem last_owner (e : F) : T.owner (D.lastSlot T e)=D.word (G.ends e.val).2 := by
  apply T.owner_eq_of_mem _ (D.word_mem _)
  rw [D.lastSlot_read]
  exact D.right_mem e

omit [DecidableEq α] in
private theorem tree_nodup (hD : (pairedDarts (tree ++ chords)).Nodup) :
    (pairedDarts tree).Nodup := by
  exact (List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using hD :
    (pairedDarts tree ++ pairedDarts chords).Nodup)).1

omit [DecidableEq α] in
private theorem chord_in_left {a b : α} {ps : List (α×α)} (hr : hasChord ps a b) :
    a∈pairedDarts ps := by
  rcases hr with (hr|hr)
  · exact List.mem_flatMap.mpr ⟨(a,b),hr,by simp⟩
  · exact List.mem_flatMap.mpr ⟨(b,a),hr,by simp⟩

private theorem live_of_chord (hD : (pairedDarts (tree ++ chords)).Nodup)
    {i j : Fin w.length} (h : hasChord chords w[i] w[j]) : T.mateData.mate i=i := by
  have H := (List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using hD :
    (pairedDarts tree ++ pairedDarts chords).Nodup)).2.2
  have hL : w[i] ∉ pairedDarts tree := fun hL => H _ hL _ (chord_in_left h) rfl
  exact slotInjective T.boundaryNodup ((T.readMate i).trans (treeMate_fixed hL))

theorem slot_signs_apart (hD : (pairedDarts (tree ++ chords)).Nodup)
    (hL : G.Loopless) (e : F) :
    T.mateData.sign (D.firstSlot T e)≠T.mateData.sign (D.lastSlot T e) := by
  intro hs
  have H := (T.sign_eq_iff_owner (tree_nodup hD) _ _).mp hs
  rw [D.first_owner,D.last_owner] at H
  exact hL _ (D.word_inj H)

def recipe (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) :
    T.mateData.WireRecipe := by
  let a := D.orientedSlots T hp e
  by_cases h : hasChord tree w[a.val.1] w[a.val.2]
  · have H := T.mate_chord (tree_nodup hD) h
    exact .tree ⟨a.val.1,by rw [H]; exact a.property⟩
  · have hc := (D.oriented_ribbon T hp e).resolve_left h
    have H := D.slot_signs_apart T hD hL e
    have he : T.mateData.sign a.val.1 ≠ T.mateData.sign a.val.2 := by
      by_cases hg : D.firstSlot T e<D.lastSlot T e
      · change T.mateData.sign (D.orientedSlots T hp e).val.1 ≠
          T.mateData.sign (D.orientedSlots T hp e).val.2
        rw [D.orientedSlots_forward T hp e hg]
        exact H
      · change T.mateData.sign (D.orientedSlots T hp e).val.1 ≠
          T.mateData.sign (D.orientedSlots T hp e).val.2
        rw [D.orientedSlots_reverse T hp e hg]
        exact Ne.symm H
    exact .residual _ _ a.property (live_of_chord T hD hc) (live_of_chord T hD (hasChord_symm hc)) he

theorem recipe_pair (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) :
    ((D.recipe T hp hD hL e).first,(D.recipe T hp hD hL e).last)=(D.orientedSlots T hp e).val := by
  unfold recipe
  dsimp only
  split
  next h =>
    apply Prod.ext
    · rfl
    · exact T.mate_chord (tree_nodup hD) h
  next _ => rfl

theorem recipe_caps (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F)
    {a : GenericRoom.Chord w.length} (ha : (D.recipe T hp hD hL e).capSlots=some a) :
    hasChord chords w[a.val.1] w[a.val.2] := by
  unfold recipe at ha
  dsimp only at ha
  split at ha
  next h => cases ha
  next h =>
    change some (D.orientedSlots T hp e)=some a at ha
    cases ha
    exact (D.oriented_ribbon T hp e).resolve_left h

theorem recipe_hasSlot (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F)
    {i : Fin w.length} (hi : (D.recipe T hp hD hL e).HasSlot i) :
    w[i]=(D.darts e).1 ∨ w[i]=(D.darts e).2 := by
  have he := D.recipe_pair T hp hD hL e
  have hf : i=(D.orientedSlots T hp e).val.1 ∨ i=(D.orientedSlots T hp e).val.2 :=
    hi.imp (fun h => h.trans (congrArg Prod.fst he)) (fun h => h.trans (congrArg Prod.snd he))
  by_cases hh : D.firstSlot T e<D.lastSlot T e
  · rw [D.orientedSlots_forward T hp e hh] at hf
    exact hf.imp (fun h => (congrArg (fun i : Fin w.length => w[i]) h).trans (D.firstSlot_read T e))
      (fun h => (congrArg (fun i : Fin w.length => w[i]) h).trans (D.lastSlot_read T e))
  · rw [D.orientedSlots_reverse T hp e hh] at hf
    exact (hf.imp (fun h => (congrArg (fun i : Fin w.length => w[i]) h).trans (D.lastSlot_read T e))
      (fun h => (congrArg (fun i : Fin w.length => w[i]) h).trans (D.firstSlot_read T e))).symm

theorem recipe_disjoint (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e f : F) (h : e≠f) :
    WireRecipe.DisjointSlots (D.recipe T hp hD hL e) (D.recipe T hp hD hL f) :=
  fun _ he hf => D.unique e f h _ (D.recipe_hasSlot T hp hD hL e he) (D.recipe_hasSlot T hp hD hL f hf)

theorem recipe_noninterleaving (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (hInt : ¬ interleaves w chords)
    (e f : F) (a b : GenericRoom.Chord w.length)
    (he : (D.recipe T hp hD hL e).capSlots=some a)
    (hf : (D.recipe T hp hD hL f).capSlots=some b) :
    ¬ ConvexRoom.Alternate (WireRecipe.portX a.val.1) (WireRecipe.portX a.val.2)
       (WireRecipe.portX b.val.1) (WireRecipe.portX b.val.2) := by
  have hE := D.recipe_caps T hp hD hL e he
  have hF := D.recipe_caps T hp hD hL f hf
  have hM : StrictMono (WireRecipe.portX (n:=w.length)) := WireRecipe.portX_ordered
  rintro (⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩)
  · exact hInt (interleaves_of_four_indices w chords _ _ _ _
      (hM.lt_iff_lt.mp h₁) (hM.lt_iff_lt.mp h₂) (hM.lt_iff_lt.mp h₃) hE hF)
  · exact hInt (interleaves_of_four_indices w chords _ _ _ _
      (hM.lt_iff_lt.mp h₁) (hM.lt_iff_lt.mp h₂) (hM.lt_iff_lt.mp h₃) hF hE)

def vertexSlot (hNE : ∀ s ∈ fs, s ≠ []) (v : V) : Fin w.length :=
  Classical.choose (T.owner_surj hNE _ (D.word_mem v))

theorem vertexSlot_owner (hNE : ∀ s ∈ fs, s ≠ []) (v : V) :
    T.owner (D.vertexSlot T hNE v)=D.word v :=
  Classical.choose_spec (T.owner_surj hNE _ (D.word_mem v))

def actualArc (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) : Arc :=
  let U := (D.recipe T hp hD hL e).arc T.mateData.placed
  if D.firstSlot T e<D.lastSlot T e then U else U.flipped

theorem actualArc_interior (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) (X : Plane) :
    (D.actualArc T hp hD hL e).interiorContains X ↔
      ((D.recipe T hp hD hL e).arc T.mateData.placed).interiorContains X := by
  unfold actualArc
  dsimp only
  split
  · rfl
  · exact Arc.flipped_interior _ _

theorem actualArc_start (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) :
    (D.actualArc T hp hD hL e).point zeroT=T.mateData.placed.vertex (D.firstSlot T e) := by
  have H := D.recipe_pair T hp hD hL e
  unfold actualArc
  dsimp only
  split
  next h =>
    rw [WireRecipe.arc_zero]
    exact congrArg T.mateData.placed.vertex (congrArg Prod.fst (H.trans (D.orientedSlots_forward T hp e h)))
  next h =>
    rw [Arc.flipped_zero,WireRecipe.arc_one]
    exact congrArg T.mateData.placed.vertex (congrArg Prod.snd (H.trans (D.orientedSlots_reverse T hp e h)))

theorem actualArc_end (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (e : F) :
    (D.actualArc T hp hD hL e).point oneT=T.mateData.placed.vertex (D.lastSlot T e) := by
  have H := D.recipe_pair T hp hD hL e
  unfold actualArc
  dsimp only
  split
  next h =>
    rw [WireRecipe.arc_one]
    exact congrArg T.mateData.placed.vertex (congrArg Prod.snd (H.trans (D.orientedSlots_forward T hp e h)))
  next h =>
    rw [Arc.flipped_one,WireRecipe.arc_zero]
    exact congrArg T.mateData.placed.vertex (congrArg Prod.fst (H.trans (D.orientedSlots_reverse T hp e h)))

theorem actual_disjoint_interiors (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) (hInt : ¬ interleaves w chords)
    {e f : F} (h : e≠f) {X : Plane} :
    (D.actualArc T hp hD hL e).interiorContains X →
      ¬ (D.actualArc T hp hD hL f).interiorContains X := by
  rw [D.actualArc_interior,D.actualArc_interior]
  exact WireRecipe.no_meet T.mateData.placed (D.recipe_disjoint T hp hD hL e f h)
    (D.recipe_noninterleaving T hp hD hL hInt e f)

def concreteCurves (hNE : ∀ s ∈ fs, s ≠ []) (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless) : CurveSystem G F where
  place := ⟨fun v => T.mateData.placed.vertex (D.vertexSlot T hNE v),by
    intro x y he
    have H := (T.sign_eq_iff_owner (tree_nodup hD) _ _).mp ((T.mateData.placed.vertex_eq_iff _ _).mp he)
    exact D.word_inj (by simpa only [D.vertexSlot_owner] using H)⟩
  arc := D.actualArc T hp hD hL
  begin_at e := by
    refine (D.actualArc_start T hp hD hL e).trans ((T.mateData.placed.vertex_eq_iff _ _).mpr ?_)
    apply (T.sign_eq_iff_owner (tree_nodup hD) _ _).mpr
    exact (D.first_owner T e).trans (D.vertexSlot_owner T hNE _).symm
  end_at e := by
    refine (D.actualArc_end T hp hD hL e).trans ((T.mateData.placed.vertex_eq_iff _ _).mpr ?_)
    apply (T.sign_eq_iff_owner (tree_nodup hD) _ _).mpr
    exact (D.last_owner T e).trans (D.vertexSlot_owner T hNE _).symm
  avoid_vertices e v h :=
    (D.recipe T hp hD hL e).avoids_vertex T.mateData.placed (D.vertexSlot T hNE v)
      ((D.actualArc_interior T hp hD hL e _).mp h)

def concreteDrawing (hNE : ∀ s ∈ fs, s ≠ []) (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless)
    (hInt : ¬ interleaves w chords) : Drawing G F where
  curves := D.concreteCurves T hNE hp hD hL
  all_meetings_proper _ _ h _ he hf := (D.actual_disjoint_interiors T hp hD hL hInt h he hf).elim
  no_triple _ _ _ h _ _ _ he hf _ := D.actual_disjoint_interiors T hp hD hL hInt h he hf
  crossings := 0
  event := Fin.elim0
  no_duplicates := fun i => Fin.elim0 i
  all_recorded e f h X := by
    intro hp
    obtain ⟨i,j,hi,hj,_⟩ := hp
    exact (D.actual_disjoint_interiors T _ hD hL hInt h (Arc.onOpenPiece_isInterior _ _ _ hi)
      (Arc.onOpenPiece_isInterior _ _ _ hj)).elim

@[simp] theorem concreteDrawing_zero (hNE : ∀ s ∈ fs, s ≠ [])
    (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : G.Loopless)
    (hInt : ¬ interleaves w chords) :
    (D.concreteDrawing T hNE hp hD hL hInt).crossings=0 := rfl

include D in
/-- Sufficient finite rotation certificate for an actual zero-crossing
PL drawing of any loopless graph with the listed dart incidence data.
Neither an embedding nor a geometric realization is assumed. -/
theorem drawing_of_euler₂ (hL : G.Loopless)
    (hN : fs.flatten.Nodup) (hNE : ∀ u ∈ fs, u ≠ [])
    (hD : (pairedDarts (tree ++ chords)).Nodup)
    (hP : admissiblePairs fs.flatten (tree ++ chords))
    (hAcyclic : AcyclicBook fs tree) (hSpan : fs.length = tree.length + 1)
    (gs : FaceBook α) (hG : gs.flatten.Nodup) (hGE : ∀ u ∈ gs, u ≠ [])
    (hBook : (weave (tree ++ chords) (faceArcs fs)).Perm (faceArcs gs))
    (hEuler : gs.length + fs.length = (tree ++ chords).length + 2) :
    ∃ Q : Drawing G F, Q.crossings=0 := by
  obtain ⟨w,J,_,_,_,_,hInt⟩ :=
    euler₂_tree_to_room fs tree chords hN hNE hD hP hAcyclic hSpan gs hG hGE hBook hEuler
  let T := RetainedCells.ofJoin J hN hNE (tree_nodup hD)
    (fun p hp => hP p (List.mem_append_left _ hp))
  exact ⟨D.concreteDrawing T hNE hP hD hL hInt,rfl⟩

end GraphDarts
end
end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.GraphDarts.recipe_noninterleaving
#print axioms Kuratowski.Rotation.GraphDarts.concreteDrawing
#print axioms Kuratowski.Rotation.GraphDarts.drawing_of_euler₂

