import ResumeGeometryPrice

/-! No chosen orientation is needed. A list of unordered matched
boundary pairs, with no reused dart, determines a sorted sweep board.
Injectively extending the dart alphabet changes none of the ranks. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams RouteCatalogue Classical
noncomputable section

variable {α β I K Z : Type} [DecidableEq α] [DecidableEq β]

theorem rank_map (f : α ↪ β) (w : List α) (a : α) : (w.map f).idxOf (f a) = w.idxOf a := by
  induction w with
  | nil => simp
  | cons x r ih =>
    rw [List.map_cons]
    by_cases h : x = a
    · simp [h]
    · rw [List.idxOf_cons_ne _ (f.injective.ne h),List.idxOf_cons_ne _ h,ih]

namespace Board
variable (T : Board α I) (f : α ↪ β)

def expand : Board β I where
  word := T.word.map f
  clean := T.clean.map f.injective
  nonempty := by simp [T.nonempty]
  active := T.active
  spot p := f (T.spot p)
  placed p hp := List.mem_map.mpr ⟨_,T.placed p hp,rfl⟩
  unique p q hp hq he := T.unique p q hp hq (f.injective he)
  forward i hi := by rw [rank_map,rank_map]; exact T.forward i hi

theorem expand_rank (p : I × Bool) : (T.expand f).rank p = T.rank p := rank_map f _ _

theorem expand_clashes (i j : I) : (T.expand f).clashes i j ↔ T.clashes i j := by
  unfold clashes lo hi
  simp only [expand_rank]
  rfl

theorem expand_used (x : β) : (T.expand f).used x ↔ ∃ y, T.used y ∧ f y = x := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩

end Board

structure Input (α : Type) where
  word : List α
  pairs : List (α × α)
  clean : word.Nodup
  nonempty : word ≠ []
  separate : (pairedDarts pairs).Nodup
  valid : admissiblePairs word pairs

namespace Input
variable (R : Input α)

abbrev Key := Fin R.pairs.length
def job (i : R.Key) := R.pairs.get i

omit [DecidableEq α] in
theorem ends (i : R.Key) : (R.job i).1 ∈ R.word ∧ (R.job i).2 ∈ R.word ∧
    (R.job i).1 ≠ (R.job i).2 := R.valid _ (List.get_mem _ i)

def place (p : R.Key × Bool) :=
  if R.word.idxOf (R.job p.1).1 < R.word.idxOf (R.job p.1).2
    then if p.2 then (R.job p.1).2 else (R.job p.1).1
    else if p.2 then (R.job p.1).1 else (R.job p.1).2

theorem ordered (i : R.Key) :
    R.word.idxOf (R.place (i,false)) < R.word.idxOf (R.place (i,true)) := by
  have hn := (List.idxOf_inj (R.ends i).1).not.mpr (R.ends i).2.2
  simp only [place,Bool.false_eq_true,ite_false,ite_true]
  split <;> omega

theorem directions (i : R.Key) :
    (R.place (i,false) = (R.job i).1 ∧ R.place (i,true) = (R.job i).2) ∨
    (R.place (i,false) = (R.job i).2 ∧ R.place (i,true) = (R.job i).1) := by
  simp only [place,Bool.false_eq_true,ite_false,ite_true]
  split <;> simp

theorem member (p : R.Key × Bool) : R.place p ∈ [(R.job p.1).1,(R.job p.1).2] := by
  unfold place
  split <;> split <;> simp

theorem place_inj : Function.Injective R.place := by
  have order (i j : R.Key) (h : i < j) : List.Disjoint [(R.job i).1,(R.job i).2]
      [(R.job j).1,(R.job j).2] :=
    List.pairwise_iff_get.mp (List.nodup_flatMap.mp R.separate).2 i j h
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hx := R.member (i,b)
  have hy := R.member (j,c)
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (order i j h hx (he.symm ▸ hy)).elim
    · exact h
    · exact (order j i h hy (he ▸ hx)).elim
  subst j
  have hn : R.place (i,false) ≠ R.place (i,true) := fun h =>
    (R.ordered i).ne (congrArg (fun x => R.word.idxOf x) h)
  cases b <;> cases c <;> first | rfl | exact False.elim (hn he) | exact False.elim (hn he.symm)

def board : Board α R.Key where
  word := R.word
  clean := R.clean
  nonempty := R.nonempty
  active := Finset.univ
  spot := R.place
  placed p _ := by
    rcases List.mem_cons.mp (R.member p) with h|h
    · exact h.symm ▸ (R.ends p.1).1
    · exact (List.mem_singleton.mp h).symm ▸ (R.ends p.1).2.1
  unique _ _ _ _ h := R.place_inj h
  forward i _ := R.ordered i

theorem used_iff (x : α) : R.board.used x ↔ x ∈ pairedDarts R.pairs := by
  constructor
  · rintro ⟨p,_,rfl⟩
    exact List.mem_flatMap.mpr ⟨R.job p.1,List.get_mem _ _,R.member p⟩
  · intro hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    change x ∈ [(R.job i).1,(R.job i).2] at hx
    have H (b : Bool) (h : R.place (i,b) = x) : R.board.used x :=
      ⟨(i,b),Finset.mem_univ _,h⟩
    rcases R.directions i with ⟨a,b⟩|⟨a,b⟩ <;> rcases List.mem_cons.mp hx with hx|hx
    · exact H false (a.trans hx.symm)
    · exact H true (b.trans (List.mem_singleton.mp hx).symm)
    · exact H true (b.trans hx.symm)
    · exact H false (a.trans (List.mem_singleton.mp hx).symm)

def alternates (i j : R.Key) :=
  alternate (R.word.idxOf (R.job i).1) (R.word.idxOf (R.job i).2)
    (R.word.idxOf (R.job j).1) (R.word.idxOf (R.job j).2)

theorem clashes_iff (i j : R.Key) : R.board.clashes i j ↔ R.alternates i j := by
  change (_ ∈ (Finset.univ : Finset R.Key) ∧ _ ∈ (Finset.univ : Finset R.Key) ∧
    alternate (R.word.idxOf (R.place (i,false))) (R.word.idxOf (R.place (i,true)))
      (R.word.idxOf (R.place (j,false))) (R.word.idxOf (R.place (j,true)))) ↔ _
  simp only [Finset.mem_univ,true_and]
  rcases R.directions i with ⟨a,b⟩|⟨a,b⟩ <;> rcases R.directions j with ⟨c,d⟩|⟨c,d⟩ <;>
    rw [a,b,c,d] <;> unfold alternates alternate inside <;> omega

def order : R.Key ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
def charges := (Finset.univ : Finset (R.Key × R.Key)).filter (fun p =>
  p.1 < p.2 ∧ R.alternates p.1 p.2)

theorem expand_charges (f : α ↪ β) : (R.board.expand f).ordered R.order = R.charges := by
  ext ⟨i,j⟩
  simp only [Board.ordered,charges,Finset.mem_filter,Finset.mem_univ,true_and,
    Board.pair_mem,Board.expand_clashes,R.clashes_iff]
  exact and_comm

def total (φ : α → Z) (wt : Z → ℕ) :=
  ∑ p ∈ R.charges, wt (φ (R.job p.1).1) * wt (φ (R.job p.2).1)

end Input
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Input.expand_charges
