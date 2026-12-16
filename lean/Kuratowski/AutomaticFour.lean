import Kuratowski.CellPatch
import Kuratowski.RotationDrawing

/-! Strict convex orientation is automatic for increasing slots of an
owner class. Nonclosing ports replace disjoint intervals of the hull
chain by their separator midpoints. If the last slot is the closing
marker, its midpoint lies on the upper side and its two extreme
parabola points both have the correct cyclic orientation. -/
namespace Kuratowski.BoundaryCodes.Matching
open Kuratowski.PL
open ConvexPorts
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

theorem sign_eq_iff_same {i j : Fin n} : M.sign i=M.sign j ↔ M.Same i j := by
  constructor
  · intro h p
    have H := congrFun h p
    unfold sign at H
    by_cases hI : M.Inside i p <;> by_cases hJ : M.Inside j p <;> simp_all
  · intro h
    funext p
    by_cases hi : M.Inside i p
    · simp [sign,hi,(h p).mp hi]
    · have hj : ¬M.Inside j p := fun hj => hi ((h p).mpr hj)
      simp [sign,hi,hj]

private theorem closing_contains {i j : Fin n} (h : M.mate j<j) (hS : M.Same i j) :
    M.mate j < i ∧ i ≤ j := by
  let p : M.Chord := ⟨M.mate j,by rwa [M.twice]⟩
  have H := (hS p).mpr (show M.Inside j p from ⟨h,by rw [show M.mate p.val=j from M.twice j]⟩)
  refine ⟨H.1,?_⟩
  have hM : M.mate p.val=j := M.twice j
  exact hM ▸ H.2

private theorem early_nondecreasing {i j : Fin n} (h : i<j) (hS : M.Same i j) :
    i≤M.mate i := by
  by_contra hn
  exact (not_le_of_gt h) (M.closing_contains (lt_of_not_ge hn) (Same.symm M hS)).2

private theorem early_partner_exits {i j : Fin n} (h : i<j) (hS : M.Same i j) :
    M.mate i<j := by
  rcases lt_or_eq_of_le (M.early_nondecreasing h hS) with (hI|hI)
  · let p : M.Chord := ⟨i,hI⟩
    by_contra hn
    exact (lt_irrefl i) ((hS p).mpr ⟨h,le_of_not_gt hn⟩).1
  · exact hI ▸ h

private theorem affine_mid_swap (A B : Plane) :
    affine (1/2) A B=affine (1/2) B A := by
  apply Prod.ext <;> unfold affine <;> dsimp only <;> ring

theorem terminal_midpoint (i : Fin n) : M.terminal i=affine (1/2) (port i) (port (M.mate i)) := by
  rcases lt_trichotomy i (M.mate i) with h|h|h
  · exact M.terminal_small ⟨i,h⟩
  · rw [← h,M.terminal_live h.symm]
    apply Prod.ext <;> unfold affine <;> dsimp only <;> ring
  · let p : M.Chord := ⟨M.mate i,by rwa [M.twice]⟩
    have Hp : M.mate p.val=i := M.twice i
    rw [← Hp,M.terminal_large,joinPort,Hp]
    exact affine_mid_swap _ _

private theorem orient_mid₁ (A B C D : Plane) :
    orientation (affine (1/2) A B) C D=(orientation A C D+orientation B C D)/2 := by
  unfold orientation ConvexRoom.det ConvexRoom.displacement affine
  ring

private theorem orient_mid₂ (A B C D : Plane) :
    orientation A (affine (1/2) B C) D=(orientation A B D+orientation A C D)/2 := by
  unfold orientation ConvexRoom.det ConvexRoom.displacement affine
  ring

private theorem orient_mid₃ (A B C D : Plane) :
    orientation A B (affine (1/2) C D)=(orientation A B C+orientation A B D)/2 := by
  unfold orientation ConvexRoom.det ConvexRoom.displacement affine
  ring

private theorem real_port_order {i j : Fin n} (h : i<j) : (portIndex i:ℝ)<portIndex j := by
  have H : portIndex i<portIndex j := by unfold portIndex; omega
  exact_mod_cast H

private theorem parabola_positive {i j k : Fin n} (h₁ : i<j) (h₂ : j<k) :
    0<orientation (port i) (port j) (port k) := by
  have H₁ := sub_pos.mpr (real_port_order h₁)
  have H₂ := sub_pos.mpr (real_port_order h₂)
  have H₃ := sub_pos.mpr (real_port_order (h₁.trans h₂))
  have H :
      orientation (port i) (port j) (port k) =
        ((portIndex j:ℝ)-portIndex i)*((portIndex k:ℝ)-portIndex i)*((portIndex k:ℝ)-portIndex j) := by
    unfold port Spokes.parabola orientation ConvexRoom.det ConvexRoom.displacement
    ring
  rw [H]
  exact mul_pos (mul_pos H₁ H₃) H₂

/-- All three positions are distinct strictly convex boundary positions
in the cyclic order inherited from the true native vertex. This includes
any number of nested or disjoint tree separators in the retained room. -/
theorem orientation_of_same_increasing {i j k : Fin n}
    (hij : i<j) (hjk : j<k) (sij : M.Same i j) (sjk : M.Same j k) :
    0<orientation (M.terminal i) (M.terminal j) (M.terminal k) := by
  have ha := M.early_nondecreasing hij sij
  have hb := M.early_nondecreasing hjk sjk
  have ha' := M.early_partner_exits hij sij
  have hb' := M.early_partner_exits hjk sjk
  have broad (a b c : Fin n) (haI : a=i ∨ a=M.mate i) (hbI : b=j ∨ b=M.mate j)
      (hcI : c=k ∨ c=M.mate k) :
      0<orientation (port a) (port b) (port c) := by
    have hAB : a<b := by
      rcases haI with rfl|rfl <;> rcases hbI with rfl|rfl
      · exact hij
      · exact lt_of_lt_of_le hij hb
      · exact ha'
      · exact lt_of_lt_of_le ha' hb
    have hBK : b<k := by rcases hbI with rfl|rfl; exact hjk; exact hb'
    rcases hcI with rfl|rfl
    · exact parabola_positive hAB hBK
    · by_cases hk : k≤M.mate k
      · exact parabola_positive hAB (lt_of_lt_of_le hBK hk)
      · have he := (M.closing_contains (lt_of_not_ge hk) (Same.trans M sij sjk)).1
        have hCA : M.mate k<a := by rcases haI with rfl|rfl; exact he; exact lt_of_lt_of_le he ha
        rw [orientation_cycle (port (M.mate k)) (port a) (port b)]
        exact parabola_positive hCA hAB
  rw [M.terminal_midpoint i,M.terminal_midpoint j,M.terminal_midpoint k]
  simp only [orient_mid₁,orient_mid₂,orient_mid₃]
  have avg_aux {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<(a+b)/2 := div_pos (add_pos ha hb) (by norm_num)
  apply avg_aux <;> apply avg_aux <;> apply avg_aux <;>
    (apply broad <;> simp)

theorem orientation2_of_same_increasing {i j k : Fin n}
    (hij : i<j) (hjk : j<k) (sij : M.Same i j) (sjk : M.Same j k) :
    0<M.orientation2 i j k := by
  have H : (0:ℝ)<(M.orientation2 i j k:ℝ) := by
    rw [M.orientation2_cast]
    exact mul_pos (by norm_num) (M.orientation_of_same_increasing hij hjk sij sjk)
  exact_mod_cast H

/-- In a declared degree-four owner cell, the four ports sorted by
retained boundary index have all convex orientation inequalities
required by the actual inverse planarization. Only identifying the
native opposite pairs remains a combinatorial check. -/
def alternatingFour_of_increasing (i a b c d : Fin n) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (sa : M.Same a i) (sb : M.Same b i) (sc : M.Same c i) (sd : M.Same d i) :
    M.AlternatingFour i where
  a := a
  b := b
  c := c
  d := d
  asgn := (M.sign_eq_iff_same).mpr sa
  bsgn := (M.sign_eq_iff_same).mpr sb
  csgn := (M.sign_eq_iff_same).mpr sc
  dsgn := (M.sign_eq_iff_same).mpr sd
  abc := M.orientation2_of_same_increasing hab hbc (Same.trans M sa (Same.symm M sb)) (Same.trans M sb (Same.symm M sc))
  abd := M.orientation2_of_same_increasing hab (hbc.trans hcd) (Same.trans M sa (Same.symm M sb)) (Same.trans M sb (Same.symm M sd))
  acd := M.orientation2_of_same_increasing (hab.trans hbc) hcd (Same.trans M sa (Same.symm M sc)) (Same.trans M sc (Same.symm M sd))
  bcd := M.orientation2_of_same_increasing hbc hcd (Same.trans M sb (Same.symm M sc)) (Same.trans M sc (Same.symm M sd))

def classSlots (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (M.Same j i))

theorem mem_classSlots (i j : Fin n) : j∈M.classSlots i ↔ M.Same j i := by
  simp [classSlots]

theorem classSlots_nodup (i : Fin n) : (M.classSlots i).Nodup :=
  (List.nodup_finRange _).filter _

theorem classSlots_sorted (i : Fin n) : (M.classSlots i).Pairwise (· < ·) := by
  have h (m : ℕ) : (List.finRange m).Pairwise (· < ·) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.finRange_succ]
      apply List.Pairwise.cons
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact Fin.succ_pos _
      · rw [List.pairwise_map]
        exact ih.imp (fun h => Fin.succ_lt_succ_iff.mpr h)
  exact (h n).filter _

private theorem next_of_adjacent_slot (i a b : Fin n) (ha : a∈M.classSlots i) (hb : b∈M.classSlots i)
    (hab : a<b) (hNext : ∀ c∈M.classSlots i,a<c → b≤c) : M.step a=b := by
  have sA := (M.mem_classSlots i a).mp ha
  have sB := (M.mem_classSlots i b).mp hb
  have sAB := Same.trans M sA (Same.symm M sB)
  have hA : a<M.step a := by
    by_contra hn
    exact (not_le_of_gt hab) (M.step_wrap (le_of_not_gt hn) sAB).1
  have hm : M.step a∈M.classSlots i :=
    (M.mem_classSlots _ _).mpr (Same.trans M (Same.symm M (M.step_same a)) sA)
  exact le_antisymm (M.step_forward hA hab sAB) (hNext _ hm hA)

private theorem next_of_ends (i a b : Fin n) (ha : a∈M.classSlots i) (hb : b∈M.classSlots i)
    (hMin : ∀ c∈M.classSlots i,a≤c) (hMax : ∀ c∈M.classSlots i,c≤b) : M.step b=a := by
  have sA := (M.mem_classSlots i a).mp ha
  have sB := (M.mem_classSlots i b).mp hb
  have hm : M.step b∈M.classSlots i :=
    (M.mem_classSlots _ _).mpr (Same.trans M (Same.symm M (M.step_same b)) sB)
  exact le_antisymm (M.step_wrap (hMax _ hm) (Same.trans M sB (Same.symm M sA))).2 (hMin _ hm)

private theorem four_exact {β : Type} (L : List β) (h : L.length=4) :
    ∃ a b c d,L=[a,b,c,d] := by
  obtain ⟨a,L₁,h₁,H₁⟩ := (List.length_eq_succ_iff (n:=3)).mp h
  obtain ⟨b,L₂,h₂,H₂⟩ := (List.length_eq_succ_iff (n:=2)).mp H₁
  obtain ⟨c,L₃,h₃,H₃⟩ := (List.length_eq_succ_iff (n:=1)).mp H₂
  obtain ⟨d,L₄,h₄,H₄⟩ := (List.length_eq_succ_iff (n:=0)).mp H₃
  exact ⟨a,b,c,d,by rw [← h₁,← h₂,← h₃,← h₄,List.length_eq_zero_iff.mp H₄]⟩

/-- Read exactly four convex crossing ports from the matching and
original cyclic vertex, without choosing real geometric points.
The output order is the original cyclic successor, up to rotation. -/
theorem four_of_card (i : Fin n) (hc : (M.classSlots i).length=4) :
    ∃ Q : M.AlternatingFour i,
      M.classSlots i=[Q.a,Q.b,Q.c,Q.d] ∧
      M.step Q.a=Q.b ∧ M.step Q.b=Q.c ∧ M.step Q.c=Q.d ∧ M.step Q.d=Q.a := by
  obtain ⟨a,b,c,d,H⟩ := four_exact _ hc
  have hSort := M.classSlots_sorted i
  rw [H] at hSort
  obtain ⟨ha',hT⟩ := List.pairwise_cons.mp hSort
  obtain ⟨hb',hU⟩ := List.pairwise_cons.mp hT
  obtain ⟨hc',_⟩ := List.pairwise_cons.mp hU
  have hab : a<b := ha' _ (by simp)
  have hbc : b<c := hb' _ (by simp)
  have hcd : c<d := hc' _ (by simp)
  have ma : a∈M.classSlots i := H.symm ▸ (by simp)
  have mb : b∈M.classSlots i := H.symm ▸ (by simp)
  have mc : c∈M.classSlots i := H.symm ▸ (by simp)
  have md : d∈M.classSlots i := H.symm ▸ (by simp)
  let Q := M.alternatingFour_of_increasing i a b c d hab hbc hcd
    ((M.mem_classSlots i a).mp ma) ((M.mem_classSlots i b).mp mb)
    ((M.mem_classSlots i c).mp mc) ((M.mem_classSlots i d).mp md)
  refine ⟨Q,H,?_⟩
  change M.step a=b ∧ M.step b=c ∧ M.step c=d ∧ M.step d=a
  refine ⟨M.next_of_adjacent_slot i a b ma mb hab ?_,M.next_of_adjacent_slot i b c mb mc hbc ?_,
    M.next_of_adjacent_slot i c d mc md hcd ?_,M.next_of_ends i a d ma md ?_ ?_⟩
  all_goals
    intro x h
    rw [H] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [hab.le,hbc.le,hcd.le,hab.trans hbc,
      hbc.trans hcd,(hab.trans hbc).trans hcd,(hab.trans hbc).le,(hbc.trans hcd).le,
      ((hab.trans hbc).trans hcd).le]

end
end Kuratowski.BoundaryCodes.Matching

namespace Kuratowski.Rotation.GraphDarts
open BoundaryCodes.Matching
open Classical
noncomputable section

variable {α V E : Type} [DecidableEq α] {G : Graph V E} {F : Finset E}
variable {fs : FaceBook α} {tree chords : List (α×α)} (D : GraphDarts G F fs tree chords)
variable {w : List α} (T : RetainedCells fs w tree)
variable (hNE : ∀ s∈fs,s≠[]) (hD : (pairedDarts tree).Nodup)
include hD

theorem read_classSlots (v : V) :
    ((T.mateData.classSlots (D.vertexSlot T hNE v)).map (fun i => w[i])).Perm (D.word v) := by
  let i := D.vertexSlot T hNE v
  have hOwner : T.owner i=D.word v := D.vertexSlot_owner T hNE v
  have hList : (D.word v).Nodup := by
    obtain ⟨l,r,hW⟩ := List.mem_iff_append.mp (D.word_mem v)
    have H := T.wordNodup
    rw [hW,List.flatten_append,List.flatten_cons] at H
    exact (List.nodup_append.mp (List.nodup_append.mp H).2.1).1
  apply (List.perm_ext_iff_of_nodup ((T.mateData.classSlots_nodup i).map (slotInjective T.boundaryNodup)) hList).mpr
  intro d
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have H := (T.same_cell_iff_owner hD j i).mp ((T.mateData.mem_classSlots i j).mp hj)
    exact (H.trans hOwner) ▸ (T.owner_spec j).2
  · intro h
    have hW := T.darts.mem_iff.mp (List.mem_flatten.mpr ⟨D.word v,D.word_mem v,h⟩)
    obtain ⟨j,hJ,hE⟩ := List.getElem_of_mem hW
    let j' : Fin w.length := ⟨j,hJ⟩
    have hOwner' := T.owner_eq_of_mem j' (D.word_mem v) (hE.symm ▸ h)
    have hS := (T.same_cell_iff_owner hD j' i).mpr (hOwner'.trans hOwner.symm)
    exact List.mem_map.mpr ⟨j',(T.mateData.mem_classSlots i j').mpr hS,hE⟩

theorem read_step_in_word (v : V) (x : Fin w.length)
    (hx : x∈T.mateData.classSlots (D.vertexSlot T hNE v)) :
    (w[x],w[T.mateData.step x]) ∈ cycleArcs (D.word v) := by
  let i := D.vertexSlot T hNE v
  have hOwner : T.owner x=D.word v := ((T.same_cell_iff_owner hD x i).mp
    ((T.mateData.mem_classSlots i x).mp hx)).trans (D.vertexSlot_owner T hNE v)
  obtain ⟨u,hu,hStep⟩ := List.mem_flatMap.mp (T.step_arc x)
  have he := (T.owner_eq_of_mem x hu (mem_cycleArcs hStep).1).symm.trans hOwner
  exact he ▸ hStep

/-- A four-valent vertex has four canonical strictly convex ports.
The returned order agrees with its native cyclic word, not just
the unordered set of incident edges. No determinant tests are
externally supplied. -/
theorem automatic_four_at_vertex (v : V) (h4 : (D.word v).length=4) :
    ∃ Q : T.mateData.AlternatingFour (D.vertexSlot T hNE v),
      (cycleArcs [w[Q.a],w[Q.b],w[Q.c],w[Q.d]]).Perm (cycleArcs (D.word v)) := by
  let i := D.vertexSlot T hNE v
  have hRead := D.read_classSlots T hNE hD v
  have hLen := hRead.length_eq
  rw [List.length_map,h4] at hLen
  obtain ⟨Q,hSlots,hA,hB,hC,hD'⟩ := T.mateData.four_of_card i hLen
  refine ⟨Q,?_⟩
  have hN := (T.mateData.classSlots_nodup i).map (slotInjective T.boundaryNodup)
  rw [hSlots] at hN
  change ([w[Q.a],w[Q.b],w[Q.c],w[Q.d]] : List α).Nodup at hN
  have ha := D.read_step_in_word T hNE hD v Q.a (hSlots.symm ▸ (by simp))
  have hb := D.read_step_in_word T hNE hD v Q.b (hSlots.symm ▸ (by simp))
  have hc := D.read_step_in_word T hNE hD v Q.c (hSlots.symm ▸ (by simp))
  have hd := D.read_step_in_word T hNE hD v Q.d (hSlots.symm ▸ (by simp))
  rw [congrArg (fun j : Fin w.length => w[j]) hA] at ha
  rw [congrArg (fun j : Fin w.length => w[j]) hB] at hb
  rw [congrArg (fun j : Fin w.length => w[j]) hC] at hc
  rw [congrArg (fun j : Fin w.length => w[j]) hD'] at hd
  apply List.Subperm.perm_of_length_le
  · apply (nodup_cycleArcs _ hN).subperm
    intro p hp
    simp only [cycleArcs,pathArcs,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · have H := congrArg List.length (map_src_cycleArcs (D.word v))
    rw [List.length_map,h4] at H
    change (cycleArcs (D.word v)).length ≤ 4
    exact H.le

end
end Kuratowski.Rotation.GraphDarts

#print axioms Kuratowski.BoundaryCodes.Matching.orientation_of_same_increasing
#print axioms Kuratowski.BoundaryCodes.Matching.four_of_card
#print axioms Kuratowski.Rotation.GraphDarts.automatic_four_at_vertex

