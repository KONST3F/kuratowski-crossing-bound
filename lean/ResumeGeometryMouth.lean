import ResumeGeometryFlow
import Kuratowski.AutomaticSeed

/-! Locating exterior darts in the retained Euler boundary.  Reading
an authored cyclic word at a crossed vertex determines both PL diagonal
colours up to exchange; the choice of starting slot is immaterial. -/

namespace Kuratowski.Rotation.PlanarizationSeed.TaggedVertices
open BoundaryCodes.Matching BoundaryCodes.Matching.Inverse
open Classical
noncomputable section

variable {α V₁ E₁ V B : Type} [DecidableEq α] {m : ℕ}
variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α} {tree chords : List (α×α)}
variable {D : GraphDarts H F₁ fs tree chords}
variable (L : TaggedVertices D V B m) (Q : EulerBook fs tree chords)

include Q in
private theorem treeNodup : (pairedDarts tree).Nodup := by
  exact (List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using Q.ribbons_nodup :
    (pairedDarts tree ++ pairedDarts chords).Nodup)).1

def mouthRead (k : Fin m) (j : Fin 4) : α :=
  Q.retained.boundary[portSlot (L.turns Q k) j]

theorem mouth_mem (k : Fin m) (j : Fin 4) :
    portSlot (L.turns Q k) j ∈ Q.retained.cells.mateData.classSlots (L.crossingSlot Q k) := by
  rw [L.crossingSlots Q k]
  fin_cases j <;> simp [portSlot]

theorem mouth_owner (k : Fin m) (j : Fin 4) :
    Q.retained.cells.owner (portSlot (L.turns Q k) j) = D.word (L.crossing k) := by
  have h := (Q.retained.cells.mateData.mem_classSlots _ _).mp (L.mouth_mem Q k j)
  exact ((Q.retained.cells.same_cell_iff_owner (treeNodup Q) _ _).mp h).trans
    (D.vertexSlot_owner Q.retained.cells Q.words_nonempty (L.crossing k))

theorem mouth_step (k : Fin m) (j : Fin 4) :
    (L.mouthRead Q k j,L.mouthRead Q k (j+3)) ∈ cycleArcs (D.word (L.crossing k)) := by
  have h := D.read_step_in_word Q.retained.cells Q.words_nonempty
    (treeNodup Q) (L.crossing k) _ (L.mouth_mem Q k j)
  simp only [L.crossing_mouth_step] at h
  exact h

theorem mouth_perm (k : Fin m) :
    [L.mouthRead Q k 0,L.mouthRead Q k 3,L.mouthRead Q k 2,L.mouthRead Q k 1].Perm
      (D.word (L.crossing k)) := by
  have h := D.read_classSlots Q.retained.cells Q.words_nonempty (treeNodup Q) (L.crossing k)
  change ((Q.retained.cells.mateData.classSlots (L.crossingSlot Q k)).map _).Perm _ at h
  rw [L.crossingSlots Q k] at h
  exact h

private theorem slot_injective (k : Fin m) :
    Function.Injective (portSlot (L.turns Q k)) := by
  have hn := Q.retained.cells.mateData.classSlots_nodup (L.crossingSlot Q k)
  rw [L.crossingSlots Q k] at hn
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at hn
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [portSlot] at h ⊢ <;> grind

theorem endpoint_normal (v : Ordinary V B) (i : Fin Q.retained.boundary.length)
    (hi : Q.retained.cells.owner i=D.word (L.normal v)) :
    L.endpointLabel Q (L.normal v) i hi = .inl v := by
  have ht : L.tag (L.normal v) = .inl v := L.tag.apply_symm_apply _
  unfold endpointLabel
  split <;> grind

theorem endpoint_mouth (k : Fin m) (j : Fin 4) :
    L.endpointLabel Q (L.crossing k) (portSlot (L.turns Q k) j) (L.mouth_owner Q k j) =
      .inr (k,j) := by
  let i := portSlot (L.turns Q k) j
  have ht : L.tag (L.crossing k) = .inr k := L.tag.apply_symm_apply _
  have fit := L.endpoint_fits Q _ i (L.mouth_owner Q k j)
  have he : ∃ t, L.endpointLabel Q (L.crossing k) i (L.mouth_owner Q k j) = .inr (k,t) := by
    unfold endpointLabel
    split
    · grind
    next k' h =>
      have : k' = k := Sum.inr.inj (h.symm.trans ht)
      subst k'
      exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := he
  rw [ht] at fit
  have h : j = t := L.slot_injective Q k fit
  exact ht.trans (congrArg (fun u => Sum.inr (k,u)) h.symm)

def reads (a : α) (x : Label (Ordinary V B) m) : Prop :=
  ∃ (i : Fin Q.retained.boundary.length) (v : V₁) (hi : Q.retained.cells.owner i = D.word v),
    Q.retained.boundary[i] = a ∧ L.endpointLabel Q v i hi = x

theorem reads_unique {a : α} {x y : Label (Ordinary V B) m}
    (hx : L.reads Q a x) (hy : L.reads Q a y) : x = y := by
  obtain ⟨i,v,hv,hi,rfl⟩ := hx
  obtain ⟨j,u,hu,hj,rfl⟩ := hy
  have hij := slotInjective Q.retained.cells.boundaryNodup (hi.trans hj.symm)
  subst j
  have h := D.word_inj (hv.symm.trans hu)
  subst u
  rfl

theorem reads_normal (v : Ordinary V B) (a : α) (ha : a ∈ D.word (L.normal v)) :
    L.reads Q a (.inl v) := by
  have h := Q.retained.cells.darts.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,D.word_mem _,ha⟩)
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  let j : Fin Q.retained.boundary.length := ⟨i,hi⟩
  have hown := Q.retained.cells.owner_eq_of_mem j (D.word_mem _) (he.symm ▸ ha)
  exact ⟨j,L.normal v,hown,he,L.endpoint_normal Q v j hown⟩

theorem reads_mouth (k : Fin m) (j : Fin 4) :
    L.reads Q (L.mouthRead Q k j) (.inr (k,j)) :=
  ⟨_,_,L.mouth_owner Q k j,rfl,L.endpoint_mouth Q k j⟩

def eval (c : Label (Ordinary V B) m → ℕ) (a : α) : ℕ :=
  if h : ∃ x, L.reads Q a x then c (Classical.choose h) else 0

theorem eval_eq (c : Label (Ordinary V B) m → ℕ) {a : α} {x : Label (Ordinary V B) m}
    (h : L.reads Q a x) : L.eval Q c a = c x := by
  rw [eval,dite_eq_left ⟨x,h⟩]
  exact congrArg c (L.reads_unique Q (Classical.choose_spec _) h)

end
end Kuratowski.Rotation.PlanarizationSeed.TaggedVertices

