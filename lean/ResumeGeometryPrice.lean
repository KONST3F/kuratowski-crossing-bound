import ResumeGeometryChamber

/-! Inject the charged vertices into strict alternating pairs of the
input word. There is one account per unordered pair, not per direction. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α I K Z : Type} [DecidableEq α]

def toll (colour : α → Z) (wt : Z → ℕ) : List α → ℕ
  | x :: y :: _ => wt (colour x) * wt (colour y)
  | _ => 0

def fee (colour : α → Z) (wt : Z → ℕ) (u : FaceBook α) :=
  (u.map (toll colour wt)).sum

def Board.ordered (T : Board α I) (ord : I ↪ ℕ) :=
  T.pairs.filter fun p => ord p.1 < ord p.2

namespace Stock.Finished
variable {S : Stock α I K Z} {T : Board α I} (B : S.Finished T)

theorem inner_nodup : B.chamber.interior.Nodup := by
  have H := (List.nodup_flatten.mp (List.nodup_append.mp B.clean).2.1).2
  apply List.pairwise_iff_get.mpr
  intro i j hij he
  have hd := List.pairwise_iff_get.mp H i j hij
  have hn := B.inner_words _ (List.get_mem _ i)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  exact hd hx (he ▸ hx)

abbrev Inner := {u // u ∈ B.chamber.interior}

theorem source (u : B.Inner) :
    ∃ p : I × I, T.clashes p.1 p.2 ∧ u.val = S.tile p.1 p.2 := by
  obtain ⟨i,j,hc,he⟩ := B.recorded _ u.property
  exact ⟨(i,j),hc,he⟩

def job (u : B.Inner) := Classical.choose (B.source u)

theorem job_live (u : B.Inner) : T.clashes (B.job u).1 (B.job u).2 :=
  (Classical.choose_spec (B.source u)).1

theorem job_word (u : B.Inner) : u.val = S.tile (B.job u).1 (B.job u).2 :=
  (Classical.choose_spec (B.source u)).2

variable (ord : I ↪ ℕ)

def account (u : B.Inner) : I × I :=
  if ord (B.job u).1 < ord (B.job u).2 then B.job u else (B.job u).swap

theorem account_mem (u : B.Inner) : B.account ord u ∈ T.ordered ord := by
  have h := B.job_live u
  have H := T.clashes_distinct h
  have hneq := ord.injective.ne H
  rw [Board.ordered,Finset.mem_filter,account]
  split
  next h' => exact ⟨(T.pair_mem _ _).mpr h,h'⟩
  next h' => exact ⟨(T.pair_mem _ _).mpr (T.clashes_symm h),lt_of_le_of_ne (le_of_not_gt h') hneq.symm⟩

theorem account_inj : Function.Injective (B.account ord) := by
  intro u v he
  have direct (h : B.job u = B.job v) : u = v :=
    Subtype.ext ((B.job_word u).trans (by rw [h]; exact (B.job_word v).symm))
  have rev (h : B.job u = (B.job v).swap) : False := by
    have hu : S.tile (B.job u).1 (B.job u).2 ∈ B.chamber.interior := B.job_word u ▸ u.property
    rw [h] at hu
    exact B.once _ _ (B.job_word v ▸ v.property) hu
  unfold account at he
  split at he <;> split at he
  · exact direct he
  · exact (rev he).elim
  · exact (rev (congrArg Prod.swap he)).elim
  · exact direct (congrArg Prod.swap he)

theorem bill_item (wt : Z → ℕ) (u : B.Inner) :
    toll S.colour wt u.val =
      wt (S.ink (B.account ord u).1) * wt (S.ink (B.account ord u).2) := by
  rw [B.job_word u]
  simp [tile,toll,S.tint]
  unfold account
  split
  · rfl
  · exact Nat.mul_comm _ _

theorem weighted (wt : Z → ℕ) :
    fee S.colour wt B.chamber.interior ≤
      ∑ p ∈ T.ordered ord, wt (S.ink p.1) * wt (S.ink p.2) := by
  let f (p : I × I) := wt (S.ink p.1) * wt (S.ink p.2)
  let s := B.chamber.interior.attach.toFinset
  have hh : s.image (B.account ord) ⊆ T.ordered ord := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact B.account_mem ord u
  calc
    _ = ∑ u ∈ s, f (B.account ord u) := by
      rw [List.sum_toFinset _ (List.nodup_attach.mpr B.inner_nodup)]
      unfold fee
      rw [← List.attach_map_val]
      apply congrArg List.sum
      exact List.map_congr_left fun u _ => B.bill_item ord wt u
    _ = ∑ p ∈ s.image (B.account ord), f p := (Finset.sum_image (B.account_inj ord).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)

end Stock.Finished
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Stock.Finished.weighted
