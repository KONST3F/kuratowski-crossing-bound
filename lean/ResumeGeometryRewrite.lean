import ResumeGeometryOrder

/-! Sweeping preserves every strict order comparison between endpoints
except the single switched pair. Consequently no crossing is introduced
elsewhere, and the number of unprocessed chords plus ordered alternating
pairs strictly decreases. -/

namespace Kuratowski.Rotation.Sweep.Board
open RouteCatalogue Classical
noncomputable section

variable {α I : Type} [DecidableEq α] {T : Board α I}

structure Frame (P : T.Pivot) where
  C : Cut α
  word : C.word = T.word
  first : C.x = T.spot (P.lead,false)
  second : C.y = T.spot P.next

namespace Frame
variable {P : T.Pivot} (A : Frame P)

theorem clean : A.C.word.Nodup := A.word.symm ▸ T.clean

theorem low : T.lo P.lead = A.C.front.length := by
  unfold lo rank
  rw [← A.word,← A.first,A.C.first_index A.clean]

theorem high : T.rank P.next = A.C.word.idxOf A.C.y := by rw [A.word,A.second,rank]

theorem outside (p : I × Bool) (hp : p.1 ∈ T.active)
    (h₁ : p ≠ (P.lead,false)) (h₂ : p ≠ P.next) :
    T.spot p ∈ A.C.front ∨ T.spot p ∈ A.C.back := by
  apply A.C.outside_mem A.clean
  · rw [A.word]; exact T.placed p hp
  · rw [A.word,A.first,A.second]
    exact P.other p hp h₁ h₂

/-- Exact location formula. The two middle disjuncts are available only
when a tile is installed. -/
def shift (x y k a b : ℕ) : Prop :=
  (a < x ∧ b = a) ∨ (k = 3 ∧ a = x ∧ b = x + 2) ∨
    (k = 3 ∧ a = y ∧ b = x + 1) ∨ (y < a ∧ b + y = a + x + k)

private theorem ordinary_shift (r : List α) (hr : (A.C.step r).Nodup) (p : I × Bool)
    (hp : p.1 ∈ T.active) (h₁ : p ≠ (P.lead,false)) (h₂ : p ≠ P.next) :
    T.spot p ∈ A.C.step r ∧ shift (T.lo P.lead) (T.rank P.next) r.length
      (T.rank p) ((A.C.step r).idxOf (T.spot p)) := by
  obtain ⟨h,h'⟩ := A.C.outside_shift A.clean r hr (A.outside p hp h₁ h₂)
  rw [A.low,A.high,show T.rank p = A.C.word.idxOf (T.spot p) by rw [A.word,rank]]
  exact ⟨h,h'.imp id (fun h => Or.inr (Or.inr h))⟩

end Frame

structure Rewrite (P : T.Pivot) where
  active : Finset I
  subset : active ⊆ T.active
  word : List α
  clean : word.Nodup
  nonempty : word ≠ []
  spot : I × Bool → α
  placed : ∀ p : I × Bool, p.1 ∈ active → spot p ∈ word
  added : ℕ
  moved : ∀ p : I × Bool, p.1 ∈ active →
    Frame.shift (T.lo P.lead) (T.rank P.next) added (T.rank p) (word.idxOf (spot p))
  no_forward_swap : ∀ i ∈ active, (i,true) ≠ P.next

namespace Rewrite
variable {P : T.Pivot} (R : Rewrite P)

abbrev clock (p : I × Bool) := R.word.idxOf (R.spot p)

theorem order (p q : I × Bool) (hp : p.1 ∈ R.active) (hq : q.1 ∈ R.active)
    (h₁ : p = (P.lead,false) → q ≠ P.next)
    (h₂ : q = (P.lead,false) → p ≠ P.next) :
    R.clock p < R.clock q ↔ T.rank p < T.rank q := by
  have H (a b : I × Bool) (ha : a.1 ∈ R.active) (hb : b.1 ∈ R.active)
      (h : a = (P.lead,false) → b ≠ P.next) :
      T.rank a = T.lo P.lead → T.rank b ≠ T.rank P.next :=
    fun h3 h4 => h (T.rank_inj (R.subset ha) P.member h3)
      (T.rank_inj (R.subset hb) P.next_mem h4)
  have f := H p q hp hq h₁
  have g := H q p hq hp h₂
  have h := P.ordered
  have a := R.moved p hp
  have b := R.moved q hq
  unfold Frame.shift at a b
  unfold clock
  omega

theorem unique (p q : I × Bool) (hp : p.1 ∈ R.active) (hq : q.1 ∈ R.active)
    (he : R.spot p = R.spot q) : p = q := by
  have h := P.ordered
  have a := R.moved p hp
  have b := R.moved q hq
  apply T.rank_inj (R.subset hp) (R.subset hq)
  rw [he] at a
  unfold Frame.shift at a b
  omega

def board : Board α I where
  word := R.word
  clean := R.clean
  nonempty := R.nonempty
  active := R.active
  spot := R.spot
  placed := R.placed
  unique := R.unique
  forward i hi := (R.order (i,false) (i,true) hi hi (fun _ => R.no_forward_swap _ hi)
    (by simp)).mpr (T.forward i (R.subset hi))

theorem clashes_old (i j : I)
    (h₁ : i = P.lead → (j,false) ≠ P.next)
    (h₂ : j = P.lead → (i,false) ≠ P.next)
    (h : R.board.clashes i j) : T.clashes i j := by
  obtain ⟨hi,hj,h⟩ := h
  have a := R.order (i,false) (j,false) hi hj
    (fun e => h₁ (Prod.mk.inj e).1) (fun e => h₂ (Prod.mk.inj e).1)
  have b := R.order (j,false) (i,false) hj hi
    (fun e => h₂ (Prod.mk.inj e).1) (fun e => h₁ (Prod.mk.inj e).1)
  have c := R.order (i,false) (j,true) hi hj (fun _ => R.no_forward_swap _ hj) (by simp)
  have d := R.order (j,true) (i,false) hj hi (by simp) (fun _ => R.no_forward_swap _ hj)
  have f := R.order (i,true) (j,false) hi hj (by simp) (fun _ => R.no_forward_swap _ hi)
  have g := R.order (j,false) (i,true) hj hi (fun _ => R.no_forward_swap _ hi) (by simp)
  have k := R.order (i,true) (j,true) hi hj (by simp) (by simp)
  have l := R.order (j,true) (i,true) hj hi (by simp) (by simp)
  change alternate (R.clock (i,false)) (R.clock (i,true)) (R.clock (j,false)) (R.clock (j,true)) at h
  refine ⟨R.subset hi,R.subset hj,?_⟩
  unfold alternate inside at h
  rw [a,b,c,d,f,g,k,l] at h
  exact h

theorem pairs_subset (h : ∀ i j, R.board.clashes i j → T.clashes i j) :
    R.board.pairs ⊆ T.pairs := by
  rintro ⟨i,j⟩ hj
  exact (T.pair_mem i j).mpr (h i j ((R.board.pair_mem i j).mp hj))

end Rewrite

namespace Frame
variable {P : T.Pivot} (A : Frame P)

def close (h : P.next = (P.lead,true)) : Rewrite P where
  active := T.active.erase P.lead
  subset := Finset.erase_subset _ _
  word := A.C.step []
  clean := (A.C.close A.clean).next_unique (by simpa [Cut.close] using A.clean)
  nonempty := by simp [Cut.step]
  spot := T.spot
  placed p hp := by
    obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
    have H := A.outside p hp (fun he => hn (congrArg Prod.fst he))
      (fun he => hn (congrArg Prod.fst (he.trans h)))
    rcases H with a|a
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ a)
  added := 0
  moved p hp := by
    obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
    have hc : (A.C.step []).Nodup := (A.C.close A.clean).next_unique
      (by simpa [Cut.close] using A.clean)
    exact (A.ordinary_shift [] hc p hp (fun he => hn (congrArg Prod.fst he))
      (fun he => hn (congrArg Prod.fst (he.trans h)))).2
  no_forward_swap i hi he := (Finset.mem_erase.mp hi).1 (congrArg Prod.fst (he.trans h))

theorem close_sub (h : P.next = (P.lead,true)) :
    ∀ i j, (A.close h).board.clashes i j → T.clashes i j :=
  fun i j => (A.close h).clashes_old i j (by simp [h]) (by simp [h])

theorem close_smaller (h : P.next = (P.lead,true)) :
    (A.close h).board.fuel < T.fuel :=
  Nat.add_lt_add_of_le_of_lt (Finset.card_le_card ((A.close h).pairs_subset (A.close_sub h)))
    (Finset.card_erase_lt_of_mem P.member)

def freshSpot (P : T.Pivot) (u v : α) (p : I × Bool) :=
  if p = (P.lead,false) then v else if p = P.next then u else T.spot p

def swap (j : I) (h : P.next = (j,false)) (a u v d : α)
    (hn : (A.C.word ++ [a,u,v,d]).Nodup) : Rewrite P where
  active := T.active
  subset := Finset.Subset.rfl
  word := A.C.step [u,v,d]
  clean := (A.C.swap a u v d hn).next_unique (by simpa [Cut.swap] using hn)
  nonempty := by simp [Cut.step]
  spot := freshSpot P u v
  placed p hp := by
    unfold freshSpot
    split
    · simp [Cut.step]
    split
    · simp [Cut.step]
    next h₁ h₂ =>
      rcases A.outside p hp h₁ h₂ with hx|hx <;> simp [Cut.step,hx]
  added := 3
  moved p hp := by
    have hc : (A.C.step [u,v,d]).Nodup :=
      (A.C.swap a u v d hn).next_unique (by simpa [Cut.swap] using hn)
    obtain ⟨hu,hv⟩ := A.C.swap_positions hc
    unfold freshSpot
    split
    next hx =>
      subst p
      exact .inr (.inl ⟨rfl,rfl,hv.trans (congrArg (· + 2) A.low.symm)⟩)
    split
    next _ hy =>
      subst p
      exact .inr (.inr (.inl ⟨rfl,rfl,hu.trans (congrArg (· + 1) A.low.symm)⟩))
    next h₁ h₂ => exact (A.ordinary_shift [u,v,d] hc p hp h₁ h₂).2
  no_forward_swap i _ := by simp [h]

end Frame
end
end Kuratowski.Rotation.Sweep.Board
