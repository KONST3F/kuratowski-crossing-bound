import Kuratowski.AutomaticFour
import Kuratowski.PlanarizationBridge

/-! A tagged native planarization certificate determines the geometric
patch mouths and every endpoint label automatically. Only the finite
paths through opposite mouths remain additional data. -/
namespace Kuratowski.Rotation.PlanarizationSeed
open BoundaryCodes.Matching
open BoundaryCodes.Matching.Inverse
open Classical
noncomputable section

variable {α V₁ E₁ V B : Type} [DecidableEq α] {m : ℕ}
variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α} {tree chords : List (α×α)}
variable {D : GraphDarts H F₁ fs tree chords}

structure TaggedVertices (D : GraphDarts H F₁ fs tree chords) (V B : Type) (m : ℕ) where
  tag : V₁ ≃ (Ordinary V B ⊕ Fin m)
  crossing_degree_four : ∀ k : Fin m,(D.word (tag.symm (Sum.inr k))).length=4

namespace TaggedVertices
variable (L : TaggedVertices D V B m) (Q : EulerBook fs tree chords)

def normal : Ordinary V B ↪ V₁ :=
  ⟨fun v => L.tag.symm (.inl v),fun _ _ h => Sum.inl.inj (L.tag.symm.injective h)⟩

def crossing : Fin m ↪ V₁ :=
  ⟨fun k => L.tag.symm (.inr k),fun _ _ h => Sum.inr.inj (L.tag.symm.injective h)⟩

omit [DecidableEq α] in
theorem distinct_tag (v : Ordinary V B) (k : Fin m) : L.normal v≠L.crossing k := by
  intro h
  have H := L.tag.symm.injective h
  cases H

include Q in
private theorem tree_nodup : (pairedDarts tree).Nodup := by
  exact (List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using Q.ribbons_nodup :
    (pairedDarts tree ++ pairedDarts chords).Nodup)).1

def oldSlot (v : Ordinary V B) : Fin Q.retained.boundary.length :=
  D.vertexSlot Q.retained.cells Q.words_nonempty (L.normal v)

def crossingSlot (k : Fin m) : Fin Q.retained.boundary.length :=
  D.vertexSlot Q.retained.cells Q.words_nonempty (L.crossing k)

private theorem four_card (k : Fin m) :
    (Q.retained.cells.mateData.classSlots (L.crossingSlot Q k)).length=4 := by
  have h := (D.read_classSlots Q.retained.cells Q.words_nonempty (tree_nodup Q) (L.crossing k)).length_eq
  have h4 := L.crossing_degree_four k
  change (D.word (L.crossing k)).length=4 at h4
  simpa only [List.length_map,crossingSlot,h4] using h

def turns (k : Fin m) : Q.retained.cells.mateData.AlternatingFour (L.crossingSlot Q k) :=
  Classical.choose (Q.retained.cells.mateData.four_of_card _ (L.four_card Q k))

theorem crossingSlots (k : Fin m) :
    (Q.retained.cells.mateData.classSlots (L.crossingSlot Q k)) =
      [(L.turns Q k).a,(L.turns Q k).b,(L.turns Q k).c,(L.turns Q k).d] :=
  (Classical.choose_spec (Q.retained.cells.mateData.four_of_card _ (L.four_card Q k))).1

private theorem fit_mouth (k : Fin m) (i : Fin Q.retained.boundary.length)
    (hi : Q.retained.cells.owner i=D.word (L.crossing k)) :
    ∃ j : Fin 4, i=portSlot (L.turns Q k) j := by
  let T := Q.retained.cells
  have hOld := D.vertexSlot_owner T Q.words_nonempty (L.crossing k)
  have he : T.owner i=T.owner (L.crossingSlot Q k) := hi.trans hOld.symm
  have hS := (T.same_cell_iff_owner (tree_nodup Q) i (L.crossingSlot Q k)).mpr he
  have h := (T.mateData.mem_classSlots (L.crossingSlot Q k) i).mpr hS
  have h' := (L.crossingSlots Q k) ▸ h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h'
  rcases h' with (h|h|h|h)
  · exact ⟨0,h⟩
  · exact ⟨3,h⟩
  · exact ⟨2,h⟩
  · exact ⟨1,h⟩

def endpointLabel (v : V₁) (i : Fin Q.retained.boundary.length)
    (hi : Q.retained.cells.owner i=D.word v) : Label (Ordinary V B) m :=
  match h : L.tag v with
  | .inl a => .inl a
  | .inr k =>
    let hV : L.crossing k=v := (congrArg L.tag.symm h.symm).trans (L.tag.left_inv v)
    .inr (k,Classical.choose (L.fit_mouth Q k i (hV.symm ▸ hi)))

theorem endpoint_fits (v : V₁) (i : Fin Q.retained.boundary.length)
    (hi : Q.retained.cells.owner i=D.word v) :
    Fits (L.oldSlot Q) (L.crossingSlot Q) (L.turns Q) (L.endpointLabel Q v i hi) i := by
  unfold endpointLabel
  split
  next a ht =>
    change Q.retained.cells.mateData.sign i=Q.retained.cells.mateData.sign (L.oldSlot Q a)
    apply (Q.retained.cells.sign_eq_iff_owner (tree_nodup Q) _ _).mpr
    have H := D.vertexSlot_owner Q.retained.cells Q.words_nonempty (L.normal a)
    have hV : L.normal a=v := (congrArg L.tag.symm ht.symm).trans (L.tag.left_inv v)
    exact hi.trans (hV ▸ H.symm)
  next k ht =>
    have hV : L.crossing k=v := (congrArg L.tag.symm ht.symm).trans (L.tag.left_inv v)
    exact Classical.choose_spec (L.fit_mouth Q k i (hV.symm ▸ hi))

variable (hL : H.Loopless)

abbrev recipe (e : F₁) := D.recipe Q.retained.cells Q.ends_admissible Q.ribbons_nodup hL e

def beginVertex (e : F₁) : V₁ :=
  if D.firstSlot Q.retained.cells e<D.lastSlot Q.retained.cells e then (H.ends e.val).1 else (H.ends e.val).2

def finalVertex (e : F₁) : V₁ :=
  if D.firstSlot Q.retained.cells e<D.lastSlot Q.retained.cells e then (H.ends e.val).2 else (H.ends e.val).1

theorem begin_owner (e : F₁) :
    Q.retained.cells.owner (recipe (D:=D) Q hL e).first=D.word (beginVertex (D:=D) Q e) := by
  have H := D.recipe_pair Q.retained.cells Q.ends_admissible Q.ribbons_nodup hL e
  unfold beginVertex
  split
  next h =>
    rw [D.orientedSlots_forward _ _ _ h] at H
    exact (congrArg Q.retained.cells.owner (congrArg Prod.fst H)).trans (D.first_owner _ _)
  next h =>
    rw [D.orientedSlots_reverse _ _ _ h] at H
    exact (congrArg Q.retained.cells.owner (congrArg Prod.fst H)).trans (D.last_owner _ _)

theorem final_owner (e : F₁) :
    Q.retained.cells.owner (recipe (D:=D) Q hL e).last=D.word (finalVertex (D:=D) Q e) := by
  have H := D.recipe_pair Q.retained.cells Q.ends_admissible Q.ribbons_nodup hL e
  unfold finalVertex
  split
  next h =>
    rw [D.orientedSlots_forward _ _ _ h] at H
    exact (congrArg Q.retained.cells.owner (congrArg Prod.snd H)).trans (D.last_owner _ _)
  next h =>
    rw [D.orientedSlots_reverse _ _ _ h] at H
    exact (congrArg Q.retained.cells.owner (congrArg Prod.snd H)).trans (D.first_owner _ _)

/-- Crossings need only be tagged four-valent vertices. The exact
alternating geometric mouths and both ends of each old graph edge
are derived from its native cyclic incidence. -/
def automaticSeed : PlanarizationSeed Q D V B m where
  no_loops := hL
  normal := L.normal
  crossing := L.crossing
  apart := L.distinct_tag
  turns := L.turns Q
  start e := L.endpointLabel Q (beginVertex (D:=D) Q e) (recipe (D:=D) Q hL e).first (begin_owner Q hL e)
  stop e := L.endpointLabel Q (finalVertex (D:=D) Q e) (recipe (D:=D) Q hL e).last (final_owner Q hL e)
  fits_start _ := L.endpoint_fits Q _ _ _
  fits_stop _ := L.endpoint_fits Q _ _ _

theorem crossing_turns (k : Fin m) :
    let M := Q.retained.cells.mateData
    let A := L.turns Q k
    M.step A.a=A.b ∧ M.step A.b=A.c ∧ M.step A.c=A.d ∧ M.step A.d=A.a :=
  (Classical.choose_spec (Q.retained.cells.mateData.four_of_card _ (L.four_card Q k))).2

/-- An original native cyclic successor becomes a reverse mouth step
because the fold reverses the orientation of a cell's four points. -/
theorem crossing_mouth_step (k : Fin m) (j : Fin 4) :
    Q.retained.cells.mateData.step (portSlot (L.turns Q k) j) =
      portSlot (L.turns Q k) (j+3) := by
  obtain ⟨ha,hb,hc,hd⟩ := L.crossing_turns Q k
  fin_cases j
  · exact ha
  · exact hd
  · exact hc
  · exact hb

/-- The diagonal fragments join exactly the pairs two steps apart in
the original native cyclic order. This prevents a false endpoint
assignment that would turn across a crossing instead of following the
same through-wire. -/
theorem crossing_mouth_opposite (k : Fin m) (j : Fin 4) :
    Q.retained.cells.mateData.step (Q.retained.cells.mateData.step (portSlot (L.turns Q k) j)) =
      portSlot (L.turns Q k) (j+2) := by
  rw [L.crossing_mouth_step Q k j,L.crossing_mouth_step Q k (j+3)]
  congr 1
  fin_cases j <;> rfl

end TaggedVertices
end
end Kuratowski.Rotation.PlanarizationSeed

#print axioms Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.automaticSeed
#print axioms Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.crossing_mouth_opposite

