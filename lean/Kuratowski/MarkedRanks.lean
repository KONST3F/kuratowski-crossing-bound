import Kuratowski.MarkedContour

/-! No chosen global order on the bridge set is being used as a
geometric premise. All of the finite ranks below are explicitly
realized by a single permutation. -/
namespace Kuratowski.OnePart
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536

namespace Seats
variable {α β : Type}

def cat (x : α) (y : β) : α ×ₗ β := toLex (x,y)

theorem before [LinearOrder α] [LinearOrder β] {x y : α} {a b : β} :
    cat x a < cat y b ↔ x < y ∨ x = y ∧ a < b := Prod.Lex.lt_iff
theorem noLater [LinearOrder α] [LinearOrder β] {x y : α} {a b : β} :
    cat x a ≤ cat y b ↔ x < y ∨ x = y ∧ a ≤ b := Prod.Lex.le_iff

theorem eq {x y : α} {a b : β} : cat x a = cat y b ↔ x = y ∧ a = b := by
  change (x,a)=(y,b) ↔ _
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

def id [Finite α] (x : α) := (Finite.equivFin α x).val

theorem id_inj [Finite α] : Function.Injective (Seats.id (α:=α)) :=
  fun _ _ h => (Finite.equivFin α).injective (Fin.ext h)

def run [Finite α] [LinearOrder β] (f : α → β) (up : Bool) (x : α) : ℕ :=
  letI : Fintype α := Fintype.ofFinite _
  (Finset.univ.filter (fun y => if up then f y < f x else f x < f y)).card

variable [Finite α] [LinearOrder β] {f : α → β} {x y : α} {up : Bool}

theorem run_lt (h : if up then f x < f y else f y < f x) :
    run f up x < run f up y := by
  classical
  let _ : Fintype α := Fintype.ofFinite _
  apply Finset.card_lt_card
  cases up <;> simp only [Finset.ssubset_def,Finset.subset_iff,Finset.mem_filter,
    Finset.mem_univ,true_and,Bool.false_eq_true,ite_true,ite_false] at h ⊢
  · exact ⟨fun _ h' => h.trans h',fun d => lt_irrefl _ (d h)⟩
  · exact ⟨fun _ h' => h'.trans h,fun d => lt_irrefl _ (d h)⟩

theorem run_le (h : if up then f x ≤ f y else f y ≤ f x) :
    run f up x ≤ run f up y := by
  cases up <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h
  · rcases h.eq_or_lt with h|h
    · simp [run,h]
    exact (run_lt (up:=false) (f:=f) (x:=x) (y:=y) h).le
  · rcases h.eq_or_lt with h|h
    · simp [run,h]
    exact (run_lt (up:=true) (f:=f) (x:=x) (y:=y) h).le

theorem compare (f : α → β) (up : Bool) {x y : α} :
    run f up x < run f up y ↔ (if up then f x < f y else f y < f x) := by
  refine ⟨fun h => ?_,run_lt⟩
  by_contra hn
  exact not_lt_of_ge (run_le (f:=f) (up:=up) (x:=y) (y:=x) (by
    cases up <;> simp_all)) h

theorem rank_eq (f : α → β) (up : Bool) {x y : α} :
    run f up x = run f up y ↔ f x = f y := by
  rw [le_antisymm_iff,← not_lt,← not_lt (a:=run f up x),compare,compare]
  cases up <;> simp only [Bool.false_eq_true,ite_true,ite_false,not_lt] <;> rw [le_antisymm_iff (a:=f x) (b:=f y)] ; exact and_comm

omit [Finite α] in
theorem pair {l : List α} (hx : x∈l) (hy : y∈l) (h : x≠y) :
    [x,y].Sublist l ∨ [y,x].Sublist l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|hxl
    · exact .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr
        ((List.mem_cons.mp hy).resolve_left h.symm)))
    rcases List.mem_cons.mp hy with rfl|hyl
    · exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hxl))
    exact (ih hxl hyl).imp (.cons _) (.cons _)

def lined (f : α → β) : List α :=
  let _ : Fintype α := Fintype.ofFinite _
  let _ : LinearOrder α := LinearOrder.lift' (fun x => cat (f x) (Seats.id x))
    (fun _ _ h => id_inj (Seats.eq.mp h).2)
  Finset.univ.sort (· ≤ ·)

theorem clean (f : α → β) : (lined f).Nodup := by
  unfold lined; exact Finset.sort_nodup _ _

theorem full (f : α → β) (x : α) : x ∈ lined f := by
  let _ : Fintype α := Fintype.ofFinite _
  unfold lined; exact (Finset.mem_sort _).mpr (Finset.mem_univ _)

theorem lined_pair (h : f x < f y) : [x,y].Sublist (lined f) := by
  refine (pair (full f x) (full f y) (fun d => lt_irrefl _ (d ▸ h))).resolve_right (fun hs => ?_)
  let _ : Fintype α := Fintype.ofFinite _
  let _ : LinearOrder α := LinearOrder.lift' (fun x => cat (f x) (Seats.id x))
    (fun _ _ h => id_inj (Seats.eq.mp h).2)
  have he : cat (f y) (Seats.id y) < cat (f x) (Seats.id x) :=
    List.pairwise_iff_forall_sublist.mp (Finset.sortedLT_sort (Finset.univ : Finset α)).pairwise hs
  exact lt_asymm (before.mpr (.inl h)) he

theorem lined_le (h : [x,y].Sublist (lined f)) : f x ≤ f y := by
  let _ : Fintype α := Fintype.ofFinite _
  let _ : LinearOrder α := LinearOrder.lift' (fun x => cat (f x) (Seats.id x))
    (fun _ _ h => id_inj (Seats.eq.mp h).2)
  have he : cat (f x) (Seats.id x) < cat (f y) (Seats.id y) :=
    List.pairwise_iff_forall_sublist.mp (Finset.sortedLT_sort (Finset.univ : Finset α)).pairwise h
  exact (before.mp he).elim le_of_lt (fun d => le_of_eq d.1)

end Seats
end
end Kuratowski.OnePart
