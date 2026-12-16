import Kuratowski.NativeSpanningTree
import Kuratowski.CircularOwnership
import Mathlib.Data.List.NodupEquivFin

/-! A simple rim and its exact native edge partition at cyclically ordered
contacts. No face/topological theorem is assumed here. -/
namespace Kuratowski.SimpleRim
open scoped Classical
noncomputable section
universe u e
variable {V : Type u} {E : Type e} {G : Graph V E}

structure Rim (G : Graph V E) (n : ℕ) [NeZero n] where
  vertex : Fin n ↪ V
  edge : Fin n ↪ E
  next : ∀ i, G.Joins (edge i) (vertex i) (vertex (i+1))

namespace Rim
variable {n : ℕ} [NeZero n] (R : Rim G n)

def residue (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ (NeZero.pos n)⟩

theorem residue_below {i : ℕ} (hi : i < n) : residue (n:=n) i=⟨i,hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

theorem residue_wrap (i : ℕ) : residue (n:=n) (i+n)=residue i :=
  Fin.ext (Nat.add_mod_right i n)

theorem residue_step (hn : 1 < n) (i : ℕ) :
    residue (n:=n) (i+1) = residue i + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fin.val_one]
      exact (Nat.mod_add_mod i _ 1).symm

theorem injective_residue_local {l i j : ℕ} (hl : l < n)
    (hi : l ≤ i) (hi' : i < l+n) (hj : l ≤ j) (hj' : j < l+n)
    (h : residue (n:=n) i=residue j) : i=j := by
  have he := congrArg Fin.val h
  change i%n=j%n at he
  have hI : i%n = if i < n then i else i-n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hJ : j%n = if j < n then j else j-n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hI,hJ] at he
  split at he <;> split at he <;> omega

/-- Cut a direct forward arc, of length strictly less than a full turn. -/
def between (hn : 1 < n) (l r : ℕ) (hl : l < n) (h : l < r) (hr : r < l+n) :
    G.Path (R.vertex (residue l)) (R.vertex (residue r)) where
  length := r-l
  positive := by omega
  vertex := ⟨fun i => R.vertex (residue (l+i.val)),by
    intro i j h
    apply Fin.ext
    have e := (R.vertex.injective h)
    have hI := i.isLt
    have hJ := j.isLt
    have hh := injective_residue_local hl (by omega) (by omega) (by omega) (by omega) e
    omega⟩
  edge := ⟨fun i => R.edge (residue (l+i.val)),by
    intro i j h
    apply Fin.ext
    have e := (R.edge.injective h)
    have hI := i.isLt
    have hJ := j.isLt
    have hh := injective_residue_local hl (by omega) (by omega) (by omega) (by omega) e
    omega⟩
  first := by
    change R.vertex (residue (l+0))=R.vertex (residue l)
    rw [Nat.add_zero]
  last := congrArg (fun q => R.vertex (residue q)) (Nat.add_sub_of_le h.le)
  adjacent := fun i => by
    change G.Joins (R.edge (residue (l+i.val))) (R.vertex (residue (l+i.val)))
      (R.vertex (residue (l+(i.val+1))))
    rw [← Nat.add_assoc,residue_step hn]
    exact R.next _

theorem between_edges (hn : 1 < n) {l r : ℕ} (hl : l < n) (h : l < r) (hr : r < l+n)
    {e : E} (he : e∈(R.between hn l r hl h hr).edges) :
    ∃ j, l ≤ j ∧ j < r ∧ R.edge (residue j)=e := by
  obtain ⟨i,hi⟩ := ((R.between hn l r hl h hr).mem_edges e).mp he
  have hi' : i.val < r-l := i.isLt
  exact ⟨l+i.val,by omega,by omega,hi⟩

theorem between_interior (hn : 1 < n) {l r : ℕ} (hl : l < n) (h : l < r) (hr : r < l+n)
    {v : V} (hv : (R.between hn l r hl h hr).Interior v) :
    ∃ j, l < j ∧ j < r ∧ R.vertex (residue j)=v := by
  obtain ⟨i,hi,hj,he⟩ := hv
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have hj' : i.val ≠ r-l := fun h => hj (Fin.ext h)
  have hk : i.val < r-l+1 := i.isLt
  exact ⟨l+i.val,by omega,by omega,he⟩

def rotate (k : Fin n) : Rim G n where
  vertex := (Equiv.addLeft k).toEmbedding.trans R.vertex
  edge := (Equiv.addLeft k).toEmbedding.trans R.edge
  next := by
    intro i
    change G.Joins (R.edge (k+i)) (R.vertex (k+i)) (R.vertex (k+(i+1)))
    rw [← add_assoc]
    exact R.next _

def ports : List V := List.ofFn R.vertex

theorem rotate_ports (k : ℕ) :
    (R.rotate (residue k)).ports = R.ports.rotate k := by
  unfold ports
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    rw [List.getElem_ofFn,List.getElem_rotate,List.getElem_ofFn]
    apply congrArg R.vertex
    apply Fin.ext
    have hj : j < n := by simpa using h₁
    change (residue k + ⟨j,hj⟩ : Fin n).val = (j+k)%(List.ofFn R.vertex).length
    rw [Fin.val_add,List.length_ofFn]
    change (k%n+j)%n=(j+k)%n
    rw [Nat.mod_add_mod,Nat.add_comm]

/-- Rotate to the supplied cyclic order, preserving native physical vertices
and edge identities, and extract the strict contact order embedding. -/
theorem ordered_pick {k : ℕ} (x : Fin k → V)
    (h : CircularOwnership.InCircularOrder R.ports (List.ofFn x)) :
    ∃ (m : Fin n) (p : Fin k → Fin n), StrictMono p ∧
      ∀ i, (R.rotate m).vertex (p i)=x i := by
  obtain ⟨L,⟨m,rfl⟩,hL⟩ := h
  rw [← R.rotate_ports] at hL
  obtain ⟨q,hq⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hL
  let v := R.rotate (residue m)
  let pick (i : Fin k) : Fin n :=
    Fin.cast (List.length_ofFn (f := v.vertex)) (q (Fin.cast (List.length_ofFn (f:=x)).symm i))
  refine ⟨residue m,pick,fun a b hab => ?_,fun i => ?_⟩
  · exact q.strictMono hab
  · have hh := hq (Fin.cast (List.length_ofFn (f:=x)).symm i)
    simp only [ports,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] at hh
    exact hh.symm

section Cut
variable {k : ℕ} [NeZero k] (p : Fin k → Fin n) (hP : StrictMono p)

/-- The last boundary position is the first contact one turn later. -/
def position (i : Fin (k+1)) : ℕ :=
  if hi : i.val < k then (p ⟨i.val,hi⟩).val else (p 0).val+n

omit [NeZero n] in
theorem position_cast (i : Fin k) : position p i.castSucc=(p i).val := by
  simp [position,i.isLt]

theorem position_next (hk : 1 < k) (i : Fin k) :
    residue (n:=n) (position p i.succ)=p (i+1) := by
  by_cases hi : i.val+1 < k
  · have he : (i+1 : Fin k).val=i.val+1 := by
      rw [Fin.val_add]
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          rw [Fin.val_one,Nat.mod_eq_of_lt hi]
    have hb : (p ⟨i.val+1,hi⟩).val < n := (p _).isLt
    rw [show position p i.succ=(p ⟨i.val+1,hi⟩).val by simp [position,hi]]
    exact (residue_below hb).trans (congrArg p (Fin.ext he.symm))
  · have hlast : i.val+1=k := by have hi' := i.isLt; omega
    have he : (i+1 : Fin k)=0 := by
      apply Fin.ext
      rw [Fin.val_add]
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          rw [Fin.val_one,hlast,Nat.mod_self]
          rfl
    rw [he,show position p i.succ=(p 0).val+n by simp [position,hi],residue_wrap]
    exact residue_below (p 0).isLt

include hP

omit [NeZero n] in
theorem position_mono : StrictMono (position p) := by
  intro i j hij
  have hi : i.val < k := by
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  rw [position,dite_eq_left hi]
  by_cases hj : j.val < k
  · rw [position,dite_eq_left hj]
    exact hP hij
  · rw [position,dite_eq_right hj]
    have h := (p ⟨i.val,hi⟩).isLt
    omega

omit [NeZero n] in
theorem position_limits (i : Fin k) :
    (p 0).val ≤ position p i.castSucc ∧ position p i.succ ≤ (p 0).val+n := by
  rw [position_cast]
  refine ⟨hP.monotone (Fin.zero_le i),?_⟩
  by_cases hi : i.val+1 < k
  · rw [show position p i.succ=(p ⟨i.val+1,hi⟩).val by simp [position,hi]]
    have h := (p ⟨i.val+1,hi⟩).isLt
    omega
  · simp [position,hi]

omit [NeZero n] in
theorem position_span (hk : 1 < k) (i : Fin k) :
    position p i.succ < (p i).val+n := by
  by_cases hi : i.val+1 < k
  · rw [show position p i.succ=(p ⟨i.val+1,hi⟩).val by simp [position,hi]]
    have h := (p ⟨i.val+1,hi⟩).isLt
    omega
  · rw [show position p i.succ=(p 0).val+n by simp [position,hi]]
    have hi0 : (0 : Fin k) < i := by
      change 0 < i.val
      omega
    exact Nat.add_lt_add_right (hP hi0) _

def arc (hn : 1 < n) (hk : 1 < k) (i : Fin k) :
    G.Path (R.vertex (p i)) (R.vertex (p (i+1))) :=
  (R.between hn (p i).val (position p i.succ) (p i).isLt
    (by rw [← position_cast p i]; exact position_mono p hP (show i.val < i.val+1 from Nat.lt_succ_self _))
    (position_span p hP hk i)).adjust
      (congrArg R.vertex (residue_below (p i).isLt))
      (congrArg R.vertex (position_next p hk i))

theorem arc_edges (hn : 1 < n) (hk : 1 < k) (i : Fin k) {e : E}
    (he : e∈(R.arc p hP hn hk i).edges) :
    ∃ j, position p i.castSucc ≤ j ∧ j < position p i.succ ∧ R.edge (residue j)=e := by
  unfold arc at he
  rw [Graph.Path.adjust_edges] at he
  rw [position_cast p i]
  exact R.between_edges hn _ _ _ he

theorem arc_interior (hn : 1 < n) (hk : 1 < k) (i : Fin k) {v : V}
    (hv : (R.arc p hP hn hk i).Interior v) :
    ∃ j, position p i.castSucc < j ∧ j < position p i.succ ∧ R.vertex (residue j)=v := by
  unfold arc at hv
  rw [Graph.Path.adjust_interior] at hv
  rw [position_cast p i]
  exact R.between_interior hn _ _ _ hv

private theorem eq_positions_of_edges {i j : Fin k} {a b : ℕ}
    (ha : position p i.castSucc ≤ a) (ha' : a < position p i.succ)
    (hb : position p j.castSucc ≤ b) (hb' : b < position p j.succ)
    (h : residue (n:=n) a=residue b) :
    a=b :=
  injective_residue_local (p 0).isLt ((position_limits p hP i).1.trans ha)
    (ha'.trans_le (position_limits p hP i).2) ((position_limits p hP j).1.trans hb)
    (hb'.trans_le (position_limits p hP j).2) h

omit [NeZero n] in
private theorem interval_unique {i j : Fin k} {a : ℕ}
    (ha : position p i.castSucc ≤ a) (ha' : a < position p i.succ)
    (hb : position p j.castSucc ≤ a) (hb' : a < position p j.succ) : i=j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hij : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact h
    exact Nat.not_lt_of_ge ((position_mono p hP).monotone hij |>.trans hb) ha'
  · have hij : j.succ ≤ i.castSucc := by
      change j.val+1 ≤ i.val
      exact h
    exact Nat.not_lt_of_ge ((position_mono p hP).monotone hij |>.trans ha) hb'

theorem arc_edges_disjoint (hn : 1 < n) (hk : 1 < k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (R.arc p hP hn hk i).edges (R.arc p hP hn hk j).edges := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨a,ha,ha',hea⟩ := R.arc_edges p hP hn hk i hi
  obtain ⟨b,hb,hb',heb⟩ := R.arc_edges p hP hn hk j hj
  have he := eq_positions_of_edges p hP ha ha' hb hb' (R.edge.injective (hea.trans heb.symm))
  exact hij (interval_unique p hP ha ha' (he.symm ▸ hb) (he.symm ▸ hb'))

theorem arc_interior_disjoint (hn : 1 < n) (hk : 1 < k) {i j : Fin k} (hij : i ≠ j) {v : V}
    (hi : (R.arc p hP hn hk i).Interior v) : ¬ (R.arc p hP hn hk j).Interior v := by
  intro hj
  obtain ⟨a,ha,ha',hea⟩ := R.arc_interior p hP hn hk i hi
  obtain ⟨b,hb,hb',heb⟩ := R.arc_interior p hP hn hk j hj
  have he := eq_positions_of_edges p hP ha.le ha' hb.le hb' (R.vertex.injective (hea.trans heb.symm))
  exact hij (interval_unique p hP ha.le ha' (he.symm ▸ hb.le) (he.symm ▸ hb'))

theorem arc_interior_avoids (hn : 1 < n) (hk : 1 < k) (i j : Fin k) :
    ¬ (R.arc p hP hn hk i).Interior (R.vertex (p j)) := by
  intro hv
  obtain ⟨a,ha,ha',he⟩ := R.arc_interior p hP hn hk i hv
  have hr : residue (n:=n) a=residue (p j).val := R.vertex.injective
    (he.trans (congrArg R.vertex (residue_below (p j).isLt)).symm)
  have hh : a=(p j).val := injective_residue_local (p 0).isLt
    ((position_limits p hP i).1.trans ha.le) (ha'.trans_le (position_limits p hP i).2)
    (hP.monotone (Fin.zero_le j)) (by have h := (p j).isLt; omega) hr
  by_cases hji : j ≤ i
  · exact Nat.not_lt_of_ge (by
      rw [position_cast,hh]
      exact hP.monotone hji) ha
  · have hj : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact lt_of_not_ge hji
    exact Nat.not_lt_of_ge (by
      rw [hh,← position_cast p j]
      exact (position_mono p hP).monotone hj) ha'

end Cut
end Rim
end

#print axioms Rim.ordered_pick
#print axioms Rim.arc_edges_disjoint
#print axioms Rim.arc_interior_avoids

end Kuratowski.SimpleRim

