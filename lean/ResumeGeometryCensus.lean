import ResumeGeometryLedger

/-! A double counting identity. The exterior endpoint sum over drawn
ribbons is the sum over the authored vertex words. The two orientations
of a wire contribute just once each, including chords outside the cut disk.
Uncoloured free slots never enter the count. -/

namespace Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger
open BoundaryCodes.Matching BoundaryCodes.Matching.Inverse
open PL PL.FragmentRecovery
open Classical
noncomputable section

variable {α V₁ E₁ V B E : Type} [DecidableEq α] {m : ℕ}
variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α} {tree chords : List (α×α)}
variable {D : GraphDarts H F₁ fs tree chords}
variable {L : TaggedVertices D V B m} (Q : EulerBook fs tree chords)
variable {G : Graph V E} {F : Finset E} (J : Ledger L G F)


def endpoint (D : GraphDarts H F₁ fs tree chords) (x : F₁ × Bool) :=
  if x.2 then (D.darts x.1).2 else (D.darts x.1).1

include Q in
theorem endpoint_injective : Function.Injective (endpoint D) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  have he : e = f := by
    by_contra hn
    apply D.unique e f hn (endpoint D (e,b))
    · cases b
      · exact .inl rfl
      · exact .inr rfl
    · rw [h]
      cases c
      · exact .inl rfl
      · exact .inr rfl
  subst f
  have hd : (D.darts e).1 ≠ (D.darts e).2 :=
    (D.ribbon e).elim (fun h => (Q.ends_admissible _ h).2.2)
      (fun h => (Q.ends_admissible _ h).2.2.symm)
  cases b <;> cases c <;> first | rfl | exact False.elim (hd h) | exact False.elim (hd h.symm)

def charge (φ : α → Option F) (e : F) (s : α → ℕ) (d : α) : ℕ :=
  if φ d = some e then s d else 0

include Q in
theorem sum_darts (e : F) (s : α → ℕ) :
    (∑ t : F₁, if J.colour (D.darts t).1 = some e then
      s (D.darts t).1 + s (D.darts t).2 else 0) = (fs.flatten.map (charge J.colour e s)).sum := by
  let f := charge J.colour e s
  calc
    _ = ∑ x : F₁ × Bool, f (endpoint D x) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fintype.sum_bool,endpoint,Bool.false_eq_true,ite_true,ite_false,f,charge,J.paired]
      split <;> omega
    _ = _ := by
      rw [← List.sum_toFinset _ Q.wordNodup,← Finset.sum_image (endpoint_injective (D:=D) Q).injOn]
      apply Finset.sum_subset
      · intro a ha
        obtain ⟨⟨t,b⟩,_,rfl⟩ := Finset.mem_image.mp ha
        apply List.mem_toFinset.mpr
        cases b
        · exact List.mem_flatten.mpr ⟨_,D.word_mem _,D.left_mem _⟩
        · exact List.mem_flatten.mpr ⟨_,D.word_mem _,D.right_mem _⟩
      · intro a ha hn
        have hnone : J.colour a = none := by
          by_contra hreal
          obtain ⟨t,h|h⟩ := J.covered a (List.mem_toFinset.mp ha) hreal
          · exact hn (Finset.mem_image.mpr ⟨(t,false),Finset.mem_univ _,h.symm⟩)
          · exact hn (Finset.mem_image.mpr ⟨(t,true),Finset.mem_univ _,h.symm⟩)
        simp [f,charge,hnone]

omit [DecidableEq α] in
private theorem nodup_book (u : FaceBook α) (h : u.flatten.Nodup)
    (hne : ∀ t ∈ u, t ≠ []) : u.Nodup := by
  induction u with
  | nil => exact List.nodup_nil
  | cons x r ih =>
    rw [List.flatten_cons] at h
    obtain ⟨_,hr,hd⟩ := List.nodup_append.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hr (fun t ht => hne t (List.mem_cons_of_mem _ ht))⟩
    intro hx
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil x (hne x List.mem_cons_self)
    exact hd a ha a (List.mem_flatten.mpr ⟨x,hx,ha⟩) rfl

variable [Fintype V] [Fintype B]
include J Q in
theorem sum_words (r : α → ℕ) :
    (fs.flatten.map r).sum =
    (∑ v : V, ((D.word (L.normal (.inl v))).map r).sum) +
    (∑ b : B, ((D.word (L.normal (.inr b))).map r).sum) +
    ∑ k : Fin m, ((D.word (L.crossing k)).map r).sum := by
  let d := D.word ∘ L.tag.symm
  let X := (Finset.univ.toList : List (Ordinary V B ⊕ Fin m))
  have hd : Function.Injective d := D.word_inj.comp L.tag.symm.injective
  have hp : fs.Perm (X.map d) := by
    apply (List.perm_ext_iff_of_nodup (nodup_book fs Q.wordNodup Q.words_nonempty)
      ((Finset.nodup_toList _).map hd)).mpr
    intro u
    constructor
    · intro hu
      obtain ⟨v,rfl⟩ := J.exhaustive _ hu
      exact List.mem_map.mpr ⟨L.tag v,Finset.mem_toList.mpr (Finset.mem_univ _),
        congrArg D.word (L.tag.symm_apply_apply _)⟩
    · intro hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
      exact D.word_mem _
  let f (x : Ordinary V B ⊕ Fin m) := ((d x).map r).sum
  calc
    _ = ((X.map d).flatten.map r).sum := (hp.flatten.map _).sum_eq
    _ = ∑ x, f x := by
      rw [List.map_flatten,List.sum_flatten,List.map_map,List.map_map]
      exact (List.sum_toFinset f (Finset.nodup_toList _)).symm.trans (by simp)
    _ = _ := by rw [Fintype.sum_sum_type,Fintype.sum_sum_type]; rfl

variable (hL : H.Loopless)

omit [Fintype V] [Fintype B] in
theorem exterior (e : F) (c : Label (Ordinary V B) m → ℕ) :
    (∑ t : F₁, if J.own Q (.inl t) = some e then
      c ((field (L:=L) Q hL).begin (.inl t)) + c ((field (L:=L) Q hL).finish (.inl t))
        else 0) = (fs.flatten.map (charge J.colour e (L.eval Q c))).sum := by
  rw [← J.sum_darts Q]
  apply Finset.sum_congr rfl
  intro t _
  rcases normal_ends (L:=L) Q hL t with ⟨a,b⟩|⟨a,b⟩
  · rw [L.eval_eq Q c a,L.eval_eq Q c b]
    rfl
  · rw [L.eval_eq Q c a,L.eval_eq Q c b,Nat.add_comm]
    rfl

omit [Fintype V] [Fintype B] in
theorem normal_charge (v : Ordinary V B) (e : F) (c : Label (Ordinary V B) m → ℕ) :
    ((D.word (L.normal v)).map (charge J.colour e (L.eval Q c))).sum =
      hits F J.colour e (D.word (L.normal v)) * c (.inl v) := by
  rw [hits,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [charge,L.eval_eq Q c (L.reads_normal Q v a ha)]
  split <;> simp

omit [Fintype B] in
theorem original_charge (e : F) (c : Label (Ordinary V B) m → ℕ) :
    (∑ v : V, ((D.word (L.normal (.inl v))).map (charge J.colour e (L.eval Q c))).sum) =
      c (originalLabel (G.ends e.val).1) + c (originalLabel (G.ends e.val).2) := by
  simp only [J.normal_charge Q,J.original,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq]
  simp [originalLabel]

omit [Fintype V] [Fintype B] in
theorem bend_charge (b : B) (e : F) (c : Label (Ordinary V B) m → ℕ) :
    ((D.word (L.normal (.inr b))).map (charge J.colour e (L.eval Q c))).sum % 2 = 0 := by
  rw [J.normal_charge Q,hits]
  let g (z : Option F) : ℕ := if z = some e then 1 else 0
  have he : (D.word (L.normal (.inr b))).map (fun d => if J.colour d = some e then 1 else 0) =
      ((D.word (L.normal (.inr b))).map J.colour).map g := by rw [List.map_map]; rfl
  obtain ⟨f,hf⟩ := J.bend b
  rw [he,hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,add_mul]
  omega

end
end Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger
