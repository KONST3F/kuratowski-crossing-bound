import ResumeGeometryMouth

/-! A colour ledger on a native rotation. A colour is the original edge
which owns a strand, or none for an auxiliary side. Bends are doubled
occurrences of one colour. At crossing vertices the two colours alternate.
These are finite local word requirements, not prescribed through-routes. -/

namespace Kuratowski.Rotation.PlanarizationSeed.TaggedVertices
open BoundaryCodes.Matching BoundaryCodes.Matching.Inverse
open PL PL.FragmentRecovery
open Classical
noncomputable section

variable {α V₁ E₁ V B E : Type} [DecidableEq α] {m : ℕ}
variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α} {tree chords : List (α×α)}
variable {D : GraphDarts H F₁ fs tree chords}
variable (L : TaggedVertices D V B m) (Q : EulerBook fs tree chords)
variable (G : Graph V E) (F : Finset E)

def hits (φ : α → Option F) (e : F) (w : List α) : ℕ :=
  (w.map (fun d => if φ d = some e then 1 else 0)).sum

structure Ledger where
  exhaustive : ∀ u ∈ fs, ∃ v, D.word v = u
  colour : α → Option F
  paired : ∀ t : F₁, colour (D.darts t).1 = colour (D.darts t).2
  covered : ∀ a ∈ fs.flatten, colour a ≠ none →
    ∃ t : F₁, a = (D.darts t).1 ∨ a = (D.darts t).2
  original : ∀ (v : V) (e : F), hits F colour e (D.word (L.normal (.inl v))) =
    (if (G.ends e.val).1 = v then 1 else 0) + (if (G.ends e.val).2 = v then 1 else 0)
  bend : ∀ b : B, ∃ f, (D.word (L.normal (.inr b))).map colour = [f,f]
  a : Fin m → Option F
  b : Fin m → Option F
  turns : ∀ k, (D.word (L.crossing k)).map colour = [a k,b k,a k,b k]
  distinct : ∀ k (e : F), a k = some e → b k ≠ some e

namespace Ledger
variable {L G F} (J : Ledger L G F)

omit [DecidableEq α] in
private theorem follows {β : Type} (f : α → β) (u : List α) {d e : α}
    (h : (d,e) ∈ cycleArcs u) : (f d,f e) ∈ cycleArcs (u.map f) := by
  have H (v : List α) (a b : α) (hv : (d,e) ∈ pathArcs a v b) :
      (f d,f e) ∈ pathArcs (f a) (v.map f) (f b) := by
    induction v generalizing a with
    | nil =>
      have he := Prod.mk.inj (List.mem_singleton.mp hv)
      simp [pathArcs,he.1,he.2]
    | cons x v ih =>
      rcases List.mem_cons.mp hv with h|h
      · have he := Prod.mk.inj h
        exact List.mem_cons.mpr (.inl (Prod.ext (congrArg f he.1) (congrArg f he.2)))
      · exact List.mem_cons_of_mem _ (ih _ h)
  cases u with
  | nil => cases h
  | cons a xs => exact H xs a a h

def colourAt (k : Fin m) (j : Fin 4) := J.colour (L.mouthRead Q k j)

theorem adjacent (k : Fin m) (j : Fin 4) :
    (J.colourAt Q k j = J.a k ∧ J.colourAt Q k (j+3) = J.b k) ∨
    (J.colourAt Q k j = J.b k ∧ J.colourAt Q k (j+3) = J.a k) := by
  have h := follows J.colour _ (L.mouth_step Q k j)
  rw [J.turns] at h
  simp only [cycleArcs,pathArcs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  exact h.elim Or.inl (fun h => h.elim Or.inr id)

theorem opposite (k : Fin m) (j : Fin 4) : J.colourAt Q k j = J.colourAt Q k (j+2) := by
  have h := J.adjacent Q k j
  have g := J.adjacent Q k (j+3)
  rw [show j+3+3 = j+2 by fin_cases j <;> rfl] at g
  grind

theorem crossing_colours (k : Fin m) :
    (J.colourAt Q k 0 = J.a k ∧ J.colourAt Q k 1 = J.b k) ∨
    (J.colourAt Q k 0 = J.b k ∧ J.colourAt Q k 1 = J.a k) := by
  have h := J.adjacent Q k 1
  change (_ ∧ J.colourAt Q k 0 = _) ∨ (_ ∧ J.colourAt Q k 0 = _) at h
  exact h.symm.imp And.symm And.symm

def own : Frag F₁ m → Option F
  | .inl t => J.colour (D.darts t).1
  | .inr (k,b) => J.colourAt Q k (if b then 1 else 0)

def accepts : Label (Ordinary V B) m → Option F → Prop
  | .inl v,z => ∃ a ∈ D.word (L.normal v), J.colour a = z
  | .inr (k,j),z => J.colourAt Q k j = z

theorem accepts_read {a : α} {x : Label (Ordinary V B) m} (h : L.reads Q a x) :
    J.accepts Q x (J.colour a) := by
  obtain ⟨i,v,hi,rfl,rfl⟩ := h
  rcases hv : L.tag v with u|k
  · have H : L.normal u = v := (congrArg L.tag.symm hv.symm).trans (L.tag.left_inv v)
    subst v
    rw [L.endpoint_normal]
    exact ⟨_,hi ▸ (Q.retained.cells.owner_spec i).2,rfl⟩
  · have H : L.crossing k = v := (congrArg L.tag.symm hv.symm).trans (L.tag.left_inv v)
    subst v
    have H := (Q.retained.cells.same_cell_iff_owner (by
      exact (List.nodup_append.mp (by simpa [pairedDarts,List.flatMap_append] using Q.ribbons_nodup :
        (pairedDarts tree ++ pairedDarts chords).Nodup)).1) i (L.crossingSlot Q k)).mpr
      (hi.trans (D.vertexSlot_owner Q.retained.cells Q.words_nonempty (L.crossing k)).symm)
    have h := (Q.retained.cells.mateData.mem_classSlots _ _).mpr H
    rw [L.crossingSlots Q k] at h
    have ex : ∃ j, i = portSlot (L.turns Q k) j := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with h|h|h|h
      · exact ⟨0,h⟩
      · exact ⟨3,h⟩
      · exact ⟨2,h⟩
      · exact ⟨1,h⟩
    obtain ⟨j,rfl⟩ := ex
    rw [L.endpoint_mouth]
    exact rfl

variable (hL : H.Loopless)

abbrev field := (L.automaticSeed Q hL).layout.pieces

theorem normal_ends (t : F₁) :
    (L.reads Q (D.darts t).1 ((field (L:=L) Q hL).begin (.inl t)) ∧
     L.reads Q (D.darts t).2 ((field (L:=L) Q hL).finish (.inl t))) ∨
    (L.reads Q (D.darts t).2 ((field (L:=L) Q hL).begin (.inl t)) ∧
     L.reads Q (D.darts t).1 ((field (L:=L) Q hL).finish (.inl t))) := by
  have hp := D.recipe_pair Q.retained.cells Q.ends_admissible Q.ribbons_nodup hL t
  let read (i : Fin Q.retained.boundary.length) := Q.retained.boundary[i]
  by_cases h : D.firstSlot Q.retained.cells t < D.lastSlot Q.retained.cells t
  · rw [D.orientedSlots_forward _ _ _ h] at hp
    exact .inl ⟨⟨_,_,begin_owner Q hL t,(congrArg read (congrArg Prod.fst hp)).trans
      (D.firstSlot_read Q.retained.cells t),rfl⟩,⟨_,_,final_owner Q hL t,(congrArg read (congrArg Prod.snd hp)).trans
      (D.lastSlot_read Q.retained.cells t),rfl⟩⟩
  · rw [D.orientedSlots_reverse _ _ _ h] at hp
    exact .inr ⟨⟨_,_,begin_owner Q hL t,(congrArg read (congrArg Prod.fst hp)).trans
      (D.lastSlot_read Q.retained.cells t),rfl⟩,⟨_,_,final_owner Q hL t,(congrArg read (congrArg Prod.snd hp)).trans
      (D.firstSlot_read Q.retained.cells t),rfl⟩⟩

theorem accepts_ends (a : Frag F₁ m) :
    J.accepts Q ((field (L:=L) Q hL).begin a) (J.own Q a) ∧
    J.accepts Q ((field (L:=L) Q hL).finish a) (J.own Q a) := by
  rcases a with t|⟨k,b⟩
  · simp only [own]
    rcases normal_ends (L:=L) Q hL t with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨J.accepts_read Q l,(J.paired t).symm ▸ J.accepts_read Q r⟩
    · exact ⟨(J.paired t).symm ▸ J.accepts_read Q l,J.accepts_read Q r⟩
  · cases b
    · exact ⟨rfl,(J.opposite Q k 0).symm⟩
    · exact ⟨rfl,(J.opposite Q k 1).symm⟩

theorem accepts_at (a : Frag F₁ m) (x : Label (Ordinary V B) m)
    (h : (field (L:=L) Q hL).opened.Incident a x) : J.accepts Q x (J.own Q a) := by
  rcases h with h|h
  · exact h ▸ (J.accepts_ends Q hL a).1
  · exact h ▸ (J.accepts_ends Q hL a).2

end Ledger
end
end Kuratowski.Rotation.PlanarizationSeed.TaggedVertices
