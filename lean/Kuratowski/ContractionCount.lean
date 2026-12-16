import Kuratowski.ContractionBalanced
import Mathlib.Data.Finset.Card

namespace Kuratowski.SplitRep
open scoped Classical
universe u v p q r s
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q} {B : Type r} {K : Type s}
variable {G : Graph V E} {Q : Graph W L} {H : Graph B K} {w : W}
variable (A : SplitRep G Q w) (S : Subdivision H Q) (o : B) (ho : S.branch o=w)

def chosenAtCenter (j : K) : L :=
  if (H.ends j).1=o then firstEdge (S.wire j) else lastEdge (S.wire j)

private theorem ordinary_match (j : L) (a : W) (c : V) (hn : a≠w) :
    A.lift j a=fixed A c a :=
  (A.lift_ordinary j a hn).trans (ite_eq_right hn).symm

include ho in
theorem needsBridge_center (c : V) (j : K) :
    NeedsBridge A c (S.wire j) ↔ H.Incident j o ∧ A.lift (chosenAtCenter S o j) w≠c := by
  let a := (H.ends j).1
  let b := (H.ends j).2
  have hn : a≠b := fun h => (S.wire j).endpoints_ne (congrArg S.branch h)
  have ht (x : B) : S.branch x=w ↔ x=o :=
    ⟨fun h => S.branch.injective (h.trans ho.symm),fun h => (congrArg S.branch h).trans ho⟩
  change (_ ∨ _) ↔ (_ ∨ _) ∧ _
  by_cases ha : a=o
  · have hb : b≠o := fun h => hn (ha.trans h.symm)
    have h₀ : A.lift (firstEdge (S.wire j)) (S.branch a)=A.lift (firstEdge (S.wire j)) w :=
      congrArg (A.lift (firstEdge (S.wire j))) ((ht a).mpr ha)
    have hfix : fixed A c (S.branch a)=c := (congrArg (fixed A c) ((ht a).mpr ha)).trans (fixed_w A c)
    have hm := ordinary_match A (lastEdge (S.wire j)) (S.branch b) c (fun h => hb ((ht b).mp h))
    change (A.lift (firstEdge (S.wire j)) (S.branch a)≠fixed A c (S.branch a) ∨
      A.lift (lastEdge (S.wire j)) (S.branch b)≠fixed A c (S.branch b)) ↔
      (a=o ∨ b=o) ∧ A.lift (chosenAtCenter S o j) w≠c
    have ha' : (H.ends j).1=o := ha
    rw [h₀,hfix,hm,chosenAtCenter,ite_eq_left ha']
    simp [ha]
  · have hm := ordinary_match A (firstEdge (S.wire j)) (S.branch a) c (fun h => ha ((ht a).mp h))
    by_cases hb : b=o
    · have h₁ : A.lift (lastEdge (S.wire j)) (S.branch b)=A.lift (lastEdge (S.wire j)) w :=
        congrArg (A.lift (lastEdge (S.wire j))) ((ht b).mpr hb)
      have hfix : fixed A c (S.branch b)=c := (congrArg (fixed A c) ((ht b).mpr hb)).trans (fixed_w A c)
      change (A.lift (firstEdge (S.wire j)) (S.branch a)≠fixed A c (S.branch a) ∨
        A.lift (lastEdge (S.wire j)) (S.branch b)≠fixed A c (S.branch b)) ↔
        (a=o ∨ b=o) ∧ A.lift (chosenAtCenter S o j) w≠c
      have ha' : (H.ends j).1≠o := ha
      rw [h₁,hfix,hm,chosenAtCenter,ite_eq_right ha']
      simp [hb]
    · have hmatch := ordinary_match A (lastEdge (S.wire j)) (S.branch b) c (fun h => hb ((ht b).mp h))
      change (A.lift (firstEdge (S.wire j)) (S.branch a)≠fixed A c (S.branch a) ∨
        A.lift (lastEdge (S.wire j)) (S.branch b)≠fixed A c (S.branch b)) ↔
        (a=o ∨ b=o) ∧ A.lift (chosenAtCenter S o j) w≠c
      simp [hm,hmatch,ha,hb]

def otherEnd (j : K) (_hj : H.Incident j o) (hh : H.Loopless) : {a : B // a≠o} :=
  if h : (H.ends j).1=o then ⟨(H.ends j).2,fun hx => hh j (h.trans hx.symm)⟩
  else ⟨(H.ends j).1,h⟩

theorem otherEnd_joins (j : K) (hj : H.Incident j o) (hh : H.Loopless) :
    H.Joins j o (otherEnd o j hj hh).1 := by
  unfold otherEnd
  split
  · rename_i h
    exact Or.inl (Prod.ext h rfl)
  · rename_i h
    exact Or.inr (Prod.ext rfl (hj.resolve_left h))

theorem split_neighbor_port (hh : H.Loopless) (j : K) (hj : H.Incident j o) :
    (splitGraph A S o).Joins (.inl j)
      (.inr (if A.lift (chosenAtCenter S o j) w=A.left then false else true))
      (.inl (otherEnd o j hj hh)) := by
  have hj' : (H.ends j).1=o ∨ (H.ends j).2=o := hj
  rcases hj' with h|h
  · have hn : (H.ends j).2≠o := fun h' => hh j (h.trans h'.symm)
    exact Or.inl (by simp [splitGraph,splitEnd,chosenAtCenter,otherEnd,h,hn])
  · have hn : (H.ends j).1≠o := fun h' => hh j (h'.trans h.symm)
    exact Or.inr (by simp [splitGraph,splitEnd,chosenAtCenter,otherEnd,h,hn])

section Counting
variable [Fintype K]

def needsSet (c : V) : Finset K := Finset.univ.filter fun j => NeedsBridge A c (S.wire j)
def incidentSet : Finset K := Finset.univ.filter fun j => H.Incident j o

theorem needsSet_mem (c : V) (j : K) : j∈needsSet A S c ↔ NeedsBridge A c (S.wire j) := by
  simp [needsSet]

theorem incidentSet_mem (j : K) : j∈incidentSet (H:=H) o ↔ H.Incident j o := by
  simp [incidentSet]

include ho in
theorem both_needs_disjoint : Disjoint (needsSet A S A.left) (needsSet A S A.right) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have ha := (needsBridge_center A S o ho A.left j).mp ((needsSet_mem A S _ _).mp hj)
  have hb := (needsBridge_center A S o ho A.right j).mp ((needsSet_mem A S _ _).mp hk)
  exact (A.lift_w _).elim ha.2 hb.2

include ho in
theorem needs_union : needsSet A S A.left ∪ needsSet A S A.right=incidentSet (H:=H) o := by
  ext j
  rw [Finset.mem_union,needsSet_mem,needsSet_mem,incidentSet_mem,needsBridge_center A S o ho,
    needsBridge_center A S o ho]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    rcases A.lift_w (chosenAtCenter S o j) with hh|hh
    · exact Or.inr ⟨h,fun hx => A.distinct (hh.symm.trans hx)⟩
    · exact Or.inl ⟨h,fun hx => A.distinct (hx.symm.trans hh)⟩

include ho in
theorem needs_card :
    (needsSet A S A.left).card+(needsSet A S A.right).card=(incidentSet (H:=H) o).card := by
  rw [←Finset.card_union_of_disjoint (both_needs_disjoint A S o ho),needs_union A S o ho]

theorem needs_unique (c : V) (h : (needsSet A S c).card≤1) :
    ∀ j k,NeedsBridge A c (S.wire j) → NeedsBridge A c (S.wire k) → j=k :=
  fun j k hj hk => Finset.card_le_one.mp h _ ((needsSet_mem A S c j).mpr hj)
    _ ((needsSet_mem A S c k).mpr hk)

include A ho in
theorem low_degree_lifts (hd : (incidentSet (H:=H) o).card≤3) :
    Nonempty (Subdivision H G) := by
  have hs := needs_card A S o ho
  have hI : ∀ j,¬(S.wire j).Interior w := fun j h =>
    S.interior_avoids_branch j o (ho.symm ▸ h)
  by_cases h : (needsSet A S A.left).card≤1
  · exact ⟨retargetSubdivision A A.left (Or.inl rfl) S hI (needs_unique A S A.left h)⟩
  · have h' : (needsSet A S A.right).card≤1 := by omega
    exact ⟨retargetSubdivision A A.right (Or.inr rfl) S hI (needs_unique A S A.right h')⟩

omit [Fintype K] in
private theorem eq_if_joins_same_ends (hh : H.IsSimple)
    {e f : K} {a b : B} (he : H.Joins e a b) (hf : H.Joins f a b) : e=f := by
  apply hh.2 (ff:=f)
  rcases hf with h|h
  · rwa [h]
  · rw [h]
    exact he.symm

def twoNeedsEquiv (c : V) (h : (needsSet A S c).card=2) : Fin 2 ≃ ↥(needsSet A S c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,h])

include ho in
def twoLeaves (c : V) (hh : H.IsSimple) (h : (needsSet A S c).card=2) :
    Fin 2 ↪ {a : B // a≠o} :=
  ⟨fun i =>
    let j := twoNeedsEquiv A S c h i
    otherEnd o j.val ((needsBridge_center A S o ho c j.val).mp ((needsSet_mem A S c j.val).mp j.2)).1 hh.1,
  fun i k he => (twoNeedsEquiv A S c h).injective (Subtype.ext (by
    let j := twoNeedsEquiv A S c h i
    let l := twoNeedsEquiv A S c h k
    have hj := otherEnd_joins o j.val ((needsBridge_center A S o ho c j.val).mp
      ((needsSet_mem A S c j.val).mp j.2)).1 hh.1
    have hl := otherEnd_joins o l.val ((needsBridge_center A S o ho c l.val).mp
      ((needsSet_mem A S c l.val).mp l.2)).1 hh.1
    exact eq_if_joins_same_ends hh hj ((congrArg Subtype.val he).symm ▸ hl)))⟩

include ho in
theorem twoLeaves_disjoint (hh : H.IsSimple)
    (hleft : (needsSet A S A.left).card=2) (hright : (needsSet A S A.right).card=2) :
    ∀ i j,twoLeaves A S o ho A.right hh hright i≠twoLeaves A S o ho A.left hh hleft j := by
  intro i j h
  let a := twoNeedsEquiv A S A.right hright i
  let b := twoNeedsEquiv A S A.left hleft j
  have ha := otherEnd_joins o a.val ((needsBridge_center A S o ho A.right a.val).mp
      ((needsSet_mem A S A.right a.val).mp a.2)).1 hh.1
  have hb := otherEnd_joins o b.val ((needsBridge_center A S o ho A.left b.val).mp
      ((needsSet_mem A S A.left b.val).mp b.2)).1 hh.1
  have hab : a.val=b.val := eq_if_joins_same_ends hh ha ((congrArg Subtype.val h).symm ▸ hb)
  exact Finset.disjoint_left.mp (both_needs_disjoint A S o ho) b.2 (hab ▸ a.2)

include ho in
theorem left_leaf_join (hh : H.IsSimple) (hright : (needsSet A S A.right).card=2) (i : Fin 2) :
    ∃ e,(splitGraph A S o).Joins e (.inr false) (.inl (twoLeaves A S o ho A.right hh hright i)) := by
  let j := twoNeedsEquiv A S A.right hright i
  have h := (needsBridge_center A S o ho A.right j.val).mp ((needsSet_mem A S A.right _).mp j.2)
  have hj := split_neighbor_port A S o hh.1 j.val h.1
  have he := (A.lift_w _).resolve_right h.2
  rw [ite_eq_left he] at hj
  exact ⟨.inl j.val,hj⟩

include ho in
theorem right_leaf_join (hh : H.IsSimple) (hleft : (needsSet A S A.left).card=2) (i : Fin 2) :
    ∃ e,(splitGraph A S o).Joins e (.inr true) (.inl (twoLeaves A S o ho A.left hh hleft i)) := by
  let j := twoNeedsEquiv A S A.left hleft i
  have h := (needsBridge_center A S o ho A.left j.val).mp ((needsSet_mem A S A.left _).mp j.2)
  have hj := split_neighbor_port A S o hh.1 j.val h.1
  rw [ite_eq_right h.2] at hj
  exact ⟨.inl j.val,hj⟩

include A ho in
theorem degree_four_complete_lifts (hh : H.IsSimple)
    (hcomplete : ∀ a b : B,a≠b → ∃ j,H.Joins j a b)
    (hcard : (incidentSet (H:=H) o).card=4) :
    Nonempty (Subdivision H G) ∨ Nonempty (Subdivision Kind.K33.graph G) := by
  have hs := needs_card A S o ho
  rw [hcard] at hs
  have hI : ∀ j,¬(S.wire j).Interior w := fun j h =>
    S.interior_avoids_branch j o (ho.symm ▸ h)
  by_cases hl : (needsSet A S A.left).card≤1
  · exact Or.inl ⟨retargetSubdivision A A.left (Or.inl rfl) S hI (needs_unique A S A.left hl)⟩
  by_cases hr : (needsSet A S A.right).card≤1
  · exact Or.inl ⟨retargetSubdivision A A.right (Or.inr rfl) S hI (needs_unique A S A.right hr)⟩
  have hl₂ : (needsSet A S A.left).card=2 := by omega
  have hr₂ : (needsSet A S A.right).card=2 := by omega
  let left := twoLeaves A S o ho A.right hh hr₂
  let right := twoLeaves A S o ho A.left hh hl₂
  have hd : ∀ i j,left i≠right j := twoLeaves_disjoint A S o ho hh hl₂ hr₂
  have hj (i j : Fin 2) : ∃ e,(splitGraph A S o).Joins e (.inl (right i)) (.inl (left j)) := by
    obtain ⟨e,he⟩ := hcomplete _ _ (fun h => hd j i (Subtype.ext h.symm))
    exact ⟨.inl e,splitGraph_old_ordinary A S o he (right i).2 (left j).2⟩
  exact Or.inr ⟨twoTwoNative A S o ho left right hd
    (left_leaf_join A S o ho hh hr₂) (right_leaf_join A S o ho hh hl₂) hj⟩

#print axioms low_degree_lifts
#print axioms degree_four_complete_lifts
end Counting
end
end Kuratowski.SplitRep
