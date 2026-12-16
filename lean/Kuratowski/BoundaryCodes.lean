import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

/-! Perimeter gaps and the exact boundary successor of laminar tree
separators. Token i is the boundary gap immediately before port i;
the wraparound upper-cap gap has token 0. Only tree-marker pairs
are swapped. Original graph/JoinLog correspondence is separate. -/
namespace Kuratowski.BoundaryCodes
open Classical
noncomputable section

structure Matching (n : ℕ) where
  positive : 0<n
  mate : Fin n→Fin n
  twice : Function.Involutive mate
  noninterleaving : ∀ a c : Fin n, a<mate a → c<mate c → a≠c →
    ¬ ((a<c ∧ c<mate a ∧ mate a<mate c) ∨ (c<a ∧ a<mate c ∧ mate c<mate a))

namespace Matching
variable {n : ℕ} (M : Matching n)

abbrev Chord := {a : Fin n // a<M.mate a}

def Inside (i : Fin n) (p : M.Chord) : Prop :=
  p.val < i ∧ i  ≤  M.mate p.val

def Same (i j : Fin n) : Prop := ∀ p : M.Chord, M.Inside i p ↔ M.Inside j p

theorem Same.refl (i : Fin n) : M.Same i i := fun _ => Iff.rfl
theorem Same.symm {i j : Fin n} (h : M.Same i j) : M.Same j i := fun p => (h p).symm
theorem Same.trans {i j k : Fin n} (h : M.Same i j) (g : M.Same j k) : M.Same i k :=
  fun p => (h p).trans (g p)

def advance (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,M.positive⟩

def step (i : Fin n) : Fin n := M.advance (M.mate i)

theorem advance_val_of_lt (i : Fin n) (h : i.val+1<n) :
    (M.advance i).val=i.val+1 := by rw [advance,dite_eq_left h]

theorem advance_val_of_last (i : Fin n) (h : ¬ i.val+1<n) :
    (M.advance i).val=0 := by rw [advance,dite_eq_right h]

private theorem step_inside_iff (i : Fin n) (p : M.Chord) :
    M.Inside (M.step i) p ↔ p.val  ≤  M.mate i ∧ M.mate i<M.mate p.val := by
  change p.val.val < (M.advance (M.mate i)).val ∧ (M.advance (M.mate i)).val  ≤  (M.mate p.val).val ↔
    p.val.val  ≤  (M.mate i).val ∧ (M.mate i).val < (M.mate p.val).val
  by_cases h : (M.mate i).val+1<n
  · rw [M.advance_val_of_lt _ h]
    omega
  · rw [M.advance_val_of_last _ h]
    have hi := (M.mate i).isLt
    have hp := (M.mate p.val).isLt
    omega

theorem strict_invariance_at_other_markers (p : M.Chord) {i : Fin n}
    (hia : i≠p.val) (hib : i≠M.mate p.val) :
    (p.val < i ∧ i<M.mate p.val) ↔ (p.val<M.mate i ∧ M.mate i<M.mate p.val) := by
  have hma : M.mate i≠p.val :=
    fun H => hib ((M.twice i).symm.trans (congrArg M.mate H))
  have hmb : M.mate i≠M.mate p.val := fun H => hia (M.twice.injective H)
  rcases lt_trichotomy i (M.mate i) with h|h|h
  · have H := M.noninterleaving p.val i p.property h (Ne.symm hia)
    have hP := p.property
    simp only [Fin.lt_def,← Fin.val_ne_iff] at *
    omega
  · rw [← h]
  · have H := M.noninterleaving p.val (M.mate i) p.property
      (by rw [M.twice]; exact h) (Ne.symm hma)
    rw [M.twice] at H
    have hP := p.property
    simp only [Fin.lt_def,← Fin.val_ne_iff] at *
    omega

/-- Crossing a marked port means jumping along its separator to the exit
gap after the opposite marker. Every separator sign is preserved. -/
theorem step_same (i : Fin n) : M.Same i (M.step i) := by
  intro p
  rw [step_inside_iff]
  by_cases hia : i=p.val
  · rw [hia]
    simp [Inside]
  · by_cases hib : i=M.mate p.val
    · rw [hib,M.twice]
      simp [Inside,p.property]
    · have hma : M.mate i≠p.val :=
        fun H => hib ((M.twice i).symm.trans (congrArg M.mate H))
      change p.val < i ∧ i  ≤  M.mate p.val ↔ p.val  ≤  M.mate i ∧ M.mate i<M.mate p.val
      constructor
      · rintro ⟨hi,hb⟩
        have hI : p.val < M.mate i ∧ M.mate i < M.mate p.val :=
          (M.strict_invariance_at_other_markers p hia hib).mp ⟨hi,lt_of_le_of_ne hb hib⟩
        exact ⟨hI.1.le,hI.2⟩
      · rintro ⟨hi,hb⟩
        have hI := (M.strict_invariance_at_other_markers p hia hib).mpr
          ⟨lt_of_le_of_ne hi (Ne.symm hma),hb⟩
        exact ⟨hI.1,hI.2.le⟩

/-- Both marker incidences: the incoming gap at the small port and
outgoing gap at the large port are on the outside; the incoming gap
at the large port and outgoing gap at the small port are inside. -/
theorem marker_sides (p : M.Chord) :
    ¬ M.Inside p.val p ∧ ¬ M.Inside (M.step p.val) p ∧
      M.Inside (M.mate p.val) p ∧ M.Inside (M.step (M.mate p.val)) p := by
  have ha : ¬ M.Inside p.val p := fun h => (lt_irrefl _) h.1
  have hb : M.Inside (M.mate p.val) p := ⟨p.property,le_rfl⟩
  exact ⟨ha,fun h => ha ((M.step_same p.val p).mpr h),hb,(M.step_same (M.mate p.val) p).mp hb⟩

theorem opening_exit (p : M.Chord) : M.step p.val=M.advance (M.mate p.val) := rfl
theorem closing_exit (p : M.Chord) : M.step (M.mate p.val)=M.advance p.val := by
  rw [step,M.twice]

private theorem opening_bounds {i j : Fin n} (h : i  ≤  M.mate i) (hij : i<j)
    (hc : M.Same i j) : M.mate i<j := by
  rcases lt_or_eq_of_le h with h|h
  · let p : M.Chord := ⟨i,h⟩
    by_contra hn
    have hJ : M.Inside j p := ⟨hij,le_of_not_gt hn⟩
    have H := (hc p).mpr hJ
    exact (lt_irrefl i) H.1
  · simpa only [← h] using hij

private theorem closing_bounds {i j : Fin n} (h : M.mate i < i) (hc : M.Same i j) :
    M.mate i<j ∧ j  ≤  i := by
  let p : M.Chord := ⟨M.mate i,by rwa [M.twice]⟩
  have hi : M.Inside i p := by exact ⟨h,by change i  ≤  M.mate (M.mate i); rw [M.twice]⟩
  obtain ⟨hJ,hJ'⟩ := (hc p).mp hi
  change j  ≤  M.mate (M.mate i) at hJ'
  rw [M.twice] at hJ'
  exact ⟨hJ,hJ'⟩

/-- Away from wrapping, the successor is the least class member
strictly after the current token. -/
theorem step_forward {i j : Fin n} (hn : i<M.step i) (hij : i<j)
    (hc : M.Same i j) : M.step i  ≤  j := by
  by_cases h : i  ≤  M.mate i
  · have H := M.opening_bounds h hij hc
    have hn' : (M.mate i).val+1<n := Nat.lt_of_le_of_lt H (j.isLt)
    change (M.advance (M.mate i)).val  ≤  j.val
    rw [M.advance_val_of_lt _ hn']
    exact H
  · have H : M.mate i < i := lt_of_not_ge h
    have hk : (M.mate i).val+1<n := Nat.lt_of_le_of_lt H i.isLt
    change i.val<(M.advance (M.mate i)).val at hn
    rw [M.advance_val_of_lt _ hk] at hn
    change (M.mate i).val < i.val at H
    omega

/-- A wrapping step goes from the maximum to the minimum of the class.
This includes an opening marker whose partner is the last port, and a
fixed last port. -/
theorem step_wrap {i j : Fin n} (hn : M.step i  ≤  i)
    (hc : M.Same i j) : j  ≤  i ∧ M.step i  ≤  j := by
  by_cases h : i  ≤  M.mate i
  · have hn' : ¬ (M.mate i).val+1<n := by
      intro hk
      change (M.advance (M.mate i)).val  ≤  i.val at hn
      rw [M.advance_val_of_lt _ hk] at hn
      change i.val ≤ (M.mate i).val at h
      omega
    refine ⟨?_,?_⟩
    · by_contra hj
      have hh := M.opening_bounds h (lt_of_not_ge hj) hc
      exact hn' (Nat.lt_of_le_of_lt hh j.isLt)
    · change (M.advance (M.mate i)).val  ≤  j.val
      rw [M.advance_val_of_last _ hn']
      exact Nat.zero_le _
  · have H : M.mate i < i := lt_of_not_ge h
    have hk : (M.mate i).val+1<n := Nat.lt_of_le_of_lt H i.isLt
    have hem := M.closing_bounds H hc
    refine ⟨hem.2,?_⟩
    change (M.advance (M.mate i)).val  ≤  j.val
    rw [M.advance_val_of_lt _ hk]
    exact hem.1

theorem reach_increasing (i j : Fin n) (hij : i  ≤  j) (hc : M.Same i j) :
    ∃ k : ℕ, M.step^[k] i=j := by
  by_cases h : i=j
  · exact ⟨0,h⟩
  · have hlt : i<j := lt_of_le_of_ne hij h
    have hn : i<M.step i := by
      by_contra H
      exact (not_le_of_gt hlt) (M.step_wrap (le_of_not_gt H) hc).1
    have hstep := M.step_forward hn hlt hc
    obtain ⟨k,hk⟩ := reach_increasing (M.step i) j hstep (Same.trans M (Same.symm M (M.step_same i)) hc)
    exact ⟨k+1,by simpa only [Function.iterate_succ_apply] using hk⟩
termination_by j.val-i.val
decreasing_by exact Nat.sub_lt_sub_left hlt hn


/-- The two sides of a tree marker always go to different cells. -/
theorem marker_cells_distinct (p : M.Chord) :
    ¬ M.Same p.val (M.mate p.val) := by
  intro h
  have H := M.marker_sides p
  exact H.1 ((h p).mpr H.2.2.1)

/-- The cyclic successor visits every token in its sign class. One may
wrap from the maximum to the minimum once; no ordering assumption on
the chosen start token is required. -/
theorem reach_of_same (i j : Fin n) (hc : M.Same i j) :
    ∃ k : ℕ, M.step^[k] i=j := by
  by_cases h : i ≤ j
  · exact M.reach_increasing i j h hc
  · let S := Finset.univ.filter (fun k => M.Same i k)
    have hS (k : Fin n) : k∈S ↔ M.Same i k := by simp [S]
    have hn : S.Nonempty := ⟨i,(hS i).mpr (Same.refl M i)⟩
    let a := S.max' hn
    have ha : a∈S := Finset.max'_mem S hn
    have hia : i ≤ a := S.le_max' i ((hS i).mpr (Same.refl M i))
    have hic := (hS a).mp ha
    have has := (hS (M.step a)).mpr (Same.trans M hic (M.step_same a))
    have wrap : M.step a ≤ a := S.le_max' (M.step a) has
    have hjc : M.Same a j := Same.trans M (Same.symm M hic) hc
    have hjs : M.step a ≤ j := (M.step_wrap wrap hjc).2
    have hsc : M.Same (M.step a) j := Same.trans M (Same.symm M (M.step_same a)) hjc
    obtain ⟨u,hu⟩ := M.reach_increasing i a hia hic
    obtain ⟨v,hv⟩ := M.reach_increasing (M.step a) j hjs hsc
    exact ⟨v+1+u,by rw [Function.iterate_add_apply,hu,Function.iterate_succ_apply,hv]⟩

theorem same_of_reach (i j : Fin n) (h : ∃ k : ℕ, M.step^[k] i=j) :
    M.Same i j := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => exact Same.refl M i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Same.trans M ih (M.step_same _)

/-- Gives one orbit per sign cell, not merely invariance of each sign. -/
theorem same_iff_reach (i j : Fin n) : M.Same i j ↔ ∃ k : ℕ, M.step^[k] i=j :=
  ⟨M.reach_of_same i j,M.same_of_reach i j⟩

def Innermost (i : Fin n) (p : M.Chord) : Prop :=
  M.Inside i p ∧ ∀ q : M.Chord, M.Inside i q → q.val ≤ p.val

private theorem right_bound_nested {i : Fin n} {p q : M.Chord}
    (hp : M.Inside i p) (hq : M.Inside i q) (hl : q.val ≤ p.val) :
    M.mate p.val ≤ M.mate q.val := by
  rcases lt_or_eq_of_le hl with hL|hEq
  · by_contra hh
    have hR : M.mate q.val < M.mate p.val := lt_of_not_ge hh
    exact M.noninterleaving q.val p.val q.property p.property hL.ne
      (Or.inl ⟨hL,hp.1.trans_le hq.2,hR⟩)
  · rw [hEq]

/-- Laminar intervals: being inside a second chord depends only on
containment of the innermost interval, not which gap in that cell was used. -/
theorem innermost_classifies {i : Fin n} {p : M.Chord} (hp : M.Innermost i p)
    (q : M.Chord) : M.Inside i q ↔ q.val ≤ p.val ∧ M.mate p.val ≤ M.mate q.val := by
  constructor
  · intro h
    exact ⟨hp.2 q h,M.right_bound_nested hp.1 h (hp.2 q h)⟩
  · rintro ⟨h,h'⟩
    exact ⟨h.trans_lt hp.1.1,hp.1.2.trans h'⟩

theorem exists_innermost {i : Fin n} (h : ∃ p : M.Chord, M.Inside i p) :
    ∃! p : M.Chord, M.Innermost i p := by
  let S := Finset.univ.filter (fun a : Fin n => a < M.mate a ∧ a < i ∧ i ≤ M.mate a)
  have hs (a : Fin n) : a∈S ↔ a<M.mate a ∧ a < i ∧ i ≤ M.mate a := by simp [S]
  obtain ⟨p,hp⟩ := h
  have hn : S.Nonempty := ⟨p.val,(hs _).mpr ⟨p.property,hp.1,hp.2⟩⟩
  let a := S.max' hn
  have ha := (hs a).mp (Finset.max'_mem S hn)
  let q : M.Chord := ⟨a,ha.1⟩
  have hq : M.Innermost i q := ⟨ha.2,fun b hb =>
    S.le_max' b.val ((hs _).mpr ⟨b.property,hb.1,hb.2⟩)⟩
  refine ⟨q,hq,?_⟩
  intro b hb
  exact Subtype.ext (le_antisymm (hq.2 b hb.1) (hb.2 q hq.1))

theorem same_iff_innermost (i j : Fin n) :
    M.Same i j ↔
      ((¬∃ p : M.Chord, M.Inside i p) ∧ (¬∃ p : M.Chord, M.Inside j p)) ∨
      ∃ p : M.Chord, M.Innermost i p ∧ M.Innermost j p := by
  constructor
  · intro hc
    by_cases h : ∃ p : M.Chord, M.Inside i p
    · obtain ⟨p,hp,_⟩ := M.exists_innermost h
      exact Or.inr ⟨p,hp,⟨(hc p).mp hp.1,fun q hq=> hp.2 q ((hc q).mpr hq)⟩⟩
    · exact Or.inl ⟨h,fun ⟨p,hp⟩ => h ⟨p,(hc p).mpr hp⟩⟩
  · rintro (⟨hi,hj⟩|⟨p,hi,hj⟩) q
    · exact ⟨fun h=> (hi ⟨q,h⟩).elim,fun h=>(hj ⟨q,h⟩).elim⟩
    · exact (M.innermost_classifies hi q).trans (M.innermost_classifies hj q).symm

end Matching
end
end Kuratowski.BoundaryCodes

