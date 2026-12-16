import Kuratowski.WeightedLedger
import Mathlib.Tactic.Ring

/-! Exact two-part scalar budgets; path, tripod, and drawing witnesses
are inputs, not constructed by the inequalities in this module. -/
namespace Kuratowski.TwoPartLedger

open scoped BigOperators
open WeightedLedger
universe u v x y a b
variable {V : Type u} {E : Type v} {I : Type x} {A : Type a}

theorem positive_product_saves (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b - 1 ≤ a * b := by
  let excess := a - 1
  have h : a = excess + 1 := by dsimp [excess]; omega
  have hm := Nat.mul_le_mul_left excess hb
  calc
    _ = excess + b := by omega
    _ ≤ excess * b + b := by simpa only [Nat.mul_one] using Nat.add_le_add_right hm b
    _ = _ := by rw [h,Nat.add_mul,Nat.one_mul]

section Connected

variable [DecidableEq I] [DecidableEq A]

/-- Every nonempty proper cut of the chosen terminal set has an actual
allowed-pair label, joining a terminal on each side. -/
def CutConnected (G : Graph I A) (term : Finset I) (allowed : Finset A) : Prop :=
  ∀ C ⊆ term, C.Nonempty → C ≠ term →
    ∃ e ∈ allowed, ∃ i ∈ C, ∃ j ∈ term, j ∉ C ∧ G.Joins e i j

def pairPrice (G : Graph I A) (mass : I → ℕ) (e : A) : ℕ :=
  mass (G.ends e).1 * mass (G.ends e).2

def closedOn (G : Graph I A) (C : Finset I) (used : Finset A) : Prop :=
  ∀ e ∈ used, (G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ C

/-- Grow a rooted spanning tree by crossing cuts. Each new pair pays
at least the mass of its new terminal, and no pair label is reused. -/
theorem connected_pair_mass (G : Graph I A) (term : Finset I) (allowed : Finset A)
    (connected : CutConnected G term allowed) (two : 2 ≤ term.card) (mass : I → ℕ)
    (positive : ∀ i ∈ term, 1 ≤ mass i) :
    (∑ i ∈ term, mass i) - 1 ≤ ∑ e ∈ allowed, pairPrice G mass e := by
  obtain ⟨root,hr⟩ := Finset.card_pos.mp (by omega : 0 < term.card)
  let price := pairPrice G mass
  have grow (n : ℕ) :
      ∀ C : Finset I, (term \ C).card = n → C ⊆ term → C.Nonempty →
      ∀ used : Finset A, used ⊆ allowed → closedOn G C used →
      (∑ i ∈ C, mass i) ≤ 1 + ∑ e ∈ used, price e →
      (∑ i ∈ term, mass i) ≤ 1 + ∑ e ∈ allowed, price e := by
    refine Nat.strong_induction_on n ?_
    intro n ih C hcard hsub hne used hused hclosed hpay
    by_cases hdone : C = term
    · subst C
      exact hpay.trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hused) _)
    obtain ⟨e,he,i,hi,j,hj,hnew,hjoin⟩ := connected C hsub hne hdone
    have cutoff : ∀ T : Finset I, i ∈ T → j ∈ T →
        (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T := by
      intro T hI hJ
      rcases hjoin with h|h
      · simpa [h] using And.intro hI hJ
      · simpa [h] using And.intro hJ hI
    have hfresh : e ∉ used := by
      intro h
      have hh := hclosed e h
      rcases hjoin with hJ|hJ
      · exact hnew (by simpa [hJ] using hh.2)
      · exact hnew (by simpa [hJ] using hh.1)
    have hprice : mass j ≤ price e := by
      have hp := Nat.mul_le_mul_right (mass j) (positive i (hsub hi))
      rcases hjoin with hJ|hJ
      · simpa [price,pairPrice,hJ] using hp
      · simpa [price,pairPrice,hJ,Nat.mul_comm] using hp
    have hf : insert j C ⊆ term := Finset.insert_subset_iff.mpr ⟨hj,hsub⟩
    have hcard' : (term \ insert j C).card < n := by
      have h₁ := Finset.card_sdiff_add_card_eq_card hsub
      have h₂ := Finset.card_sdiff_add_card_eq_card hf
      rw [hcard] at h₁
      rw [Finset.card_insert_of_notMem hnew] at h₂
      omega
    refine ih _ hcard' (insert j C) rfl hf (Finset.insert_nonempty _ _) (insert e used)
      (Finset.insert_subset_iff.mpr ⟨he,hused⟩) ?_ ?_
    · intro f hf'
      rcases Finset.mem_insert.mp hf' with rfl| hf'
      · exact cutoff _ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self _ _)
      · obtain ⟨hl,hh⟩ := hclosed f hf'
        exact ⟨Finset.mem_insert_of_mem hl,Finset.mem_insert_of_mem hh⟩
    · rw [Finset.sum_insert hnew, Finset.sum_insert hfresh]
      omega
  have hsingle : ({root} : Finset I) ≠ term := by
    intro heq
    rw [← heq, Finset.card_singleton] at two
    omega
  obtain ⟨e,he,i,hi,j,hj,hnew,hjoin⟩ :=
    connected {root} (Finset.singleton_subset_iff.mpr hr) (Finset.singleton_nonempty _) hsingle
  have ir := Finset.mem_singleton.mp hi
  subst i
  have hpair : price e = mass root * mass j := by
    rcases hjoin with h|h <;> simp [price,pairPrice,h,Nat.mul_comm]
  have hC : insert j ({root} : Finset I) ⊆ term :=
    Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr hr⟩
  have hclosed : closedOn G (insert j {root}) {e} := by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    rcases hjoin with h|h <;> simp [h]
  have hseed : (∑ i ∈ insert j ({root} : Finset I), mass i) ≤ 1 + ∑ f ∈ {e}, price f := by
    rw [Finset.sum_insert hnew, Finset.sum_singleton, Finset.sum_singleton, hpair]
    have h := positive_product_saves (mass root) (mass j) (positive root hr) (positive j hj)
    omega
  have hp := grow _ (insert j {root}) rfl hC (Finset.insert_nonempty _ _) {e}
    (Finset.singleton_subset_iff.mpr he) hclosed hseed
  change (∑ i ∈ term, mass i) - 1 ≤ ∑ e ∈ allowed, price e
  omega

end Connected

theorem bipartite_one_pair_saves (i j u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    i + j + u + v - 1 ≤ i*v + j*u + u*v := by
  have h1 : i ≤ i*v := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left i hv
  have h2 : j ≤ j*u := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left j hu
  have h3 := positive_product_saves u v hu hv
  omega

theorem triple_each_target_le (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a*b*c ∧ b ≤ a*b*c ∧ c ≤ a*b*c := by
  have ha' : a ≤ a*b := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hb
  have hb' : b ≤ a*b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b ha
  have hP : a*b ≤ a*b*c := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a*b) hc
  have hab : 1 ≤ a*b := ha.trans ha'
  exact ⟨ha'.trans hP,hb'.trans hP,by simpa only [Nat.one_mul] using Nat.mul_le_mul_right c hab⟩

theorem triple_outgoing_le_twice (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    b + c ≤ 2*(a*b*c) := by
  have hb' : b ≤ a*b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b ha
  have hbc : b ≤ a*b*c := hb'.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a*b) hc)
  have hc' : c ≤ a*b*c := by
    have hab : 1 ≤ a*b := hb.trans hb'
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right c hab
  omega

theorem k5_exception_tripods (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b + c - 1 ≤ a*b + 2*(a*b*c) := by
  have hab := positive_product_saves a b ha hb
  have hmass : 1 ≤ a*b := hb.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b ha)
  have hc : c ≤ a*b*c := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right c hmass
  omega


section GroupWeights

variable {J : Type y} {B : Type b}

theorem product_sum (S : Finset I) (T : Finset J) (p : I → ℕ) (q : J → ℕ) :
    (∑ z ∈ S.product T, p z.1 * q z.2) = (∑ i ∈ S, p i) * ∑ j ∈ T, q j := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, p i * q j :=
      Finset.sum_product S T (fun z => p z.1 * q z.2)
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

def groupMass (w : E → ℕ) (legs : I → Finset E) (i : I) : ℕ :=
  ∑ e ∈ legs i, w e

theorem groupMass_positive (w : E → ℕ) (wPositive : ∀ e, 1 ≤ w e)
    (legs : I → Finset E) (i : I) (nonempty : (legs i).Nonempty) :
    1 ≤ groupMass w legs i := by
  obtain ⟨e,he⟩ := nonempty
  exact (wPositive e).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)

theorem outgoing_le_total_minus_one [DecidableEq I] (term : Finset I) {root : I}
    (inside : root ∈ term) (mass : I → ℕ) (hp : 1 ≤ mass root) :
    (∑ i ∈ term.erase root, mass i) ≤ (∑ i ∈ term, mass i) - 1 := by
  have h := Finset.sum_erase_add term mass inside
  omega

theorem complete_bipartite_pair_mass (A D : Finset I) (M : I → ℕ)
    (hA : 1 ≤ ∑ i ∈ A, M i) (hD : 1 ≤ ∑ j ∈ D, M j) :
    (∑ i ∈ A, M i) + (∑ j ∈ D, M j) - 1 ≤ ∑ z ∈ A.product D, M z.1 * M z.2 := by
  rw [product_sum A D M M]
  exact positive_product_saves _ _ hA hD

theorem bipartite_erase_exact [DecidableEq I] (A D : Finset I) {a d : I}
    (ha : a ∈ A) (hd : d ∈ D) (M : I → ℕ) :
    (∑ z ∈ (A.product D).erase (a,d), M z.1 * M z.2) =
      M a * (∑ j ∈ D.erase d, M j) + M d * (∑ i ∈ A.erase a, M i) +
        (∑ i ∈ A.erase a, M i) * (∑ j ∈ D.erase d, M j) := by
  have hmem : (a,d) ∈ A.product D := Finset.mem_product.mpr ⟨ha,hd⟩
  have h := Finset.sum_erase_add (A.product D) (fun z => M z.1 * M z.2) hmem
  rw [product_sum] at h
  have haEq := Finset.sum_erase_add A M ha
  have hdEq := Finset.sum_erase_add D M hd
  rw [← haEq, ← hdEq] at h
  have hexpand :
      ((∑ i ∈ A.erase a, M i) + M a) * ((∑ j ∈ D.erase d, M j) + M d) =
        M a * M d + (M a * (∑ j ∈ D.erase d, M j) + M d * (∑ i ∈ A.erase a, M i) +
          (∑ i ∈ A.erase a, M i) * (∑ j ∈ D.erase d, M j)) := by ring
  dsimp only at h
  rw [hexpand] at h
  omega

/-- Literal removal of one opposite-class pair of terminal IDs. Both
residual classes must be nonempty; no factor for the deleted pair
enters the remaining sum. -/
theorem bipartite_erase_pair_mass [DecidableEq I] (A D : Finset I) {a d : I}
    (ha : a ∈ A) (hd : d ∈ D) (twoA : 2 ≤ A.card) (twoD : 2 ≤ D.card)
    (M : I → ℕ) (posA : ∀ i ∈ A, 1 ≤ M i) (posD : ∀ j ∈ D, 1 ≤ M j) :
    (∑ i ∈ A, M i) + (∑ j ∈ D, M j) - 1 ≤
      ∑ z ∈ (A.product D).erase (a,d), M z.1 * M z.2 := by
  have hnA : (A.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  have hnD : (D.erase d).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd]; omega)
  obtain ⟨i,hi⟩ := hnA
  obtain ⟨j,hj⟩ := hnD
  have hA : 1 ≤ ∑ i ∈ A.erase a, M i :=
    (posA i (Finset.mem_of_mem_erase hi)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have hD : 1 ≤ ∑ j ∈ D.erase d, M j :=
    (posD j (Finset.mem_of_mem_erase hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
  rw [bipartite_erase_exact A D ha hd M]
  have hs := bipartite_one_pair_saves (M a) (M d) _ _ hA hD
  have hsumA := Finset.sum_erase_add A M ha
  have hsumD := Finset.sum_erase_add D M hd
  omega

/-- Literal two-leg indices, tagged by their allowed terminal pair.
This is a finite collection of choices, not a graph count yet. -/
def pairLegs (G : Graph I A) (allowed : Finset A) (legs : I → Finset E) :
    Finset (Σ _ : A, E × E) :=
  allowed.sigma fun e => (legs (G.ends e).1).product (legs (G.ends e).2)

def bankMass (w : E → ℕ) (keys : Finset B) (paths : B → Finset E) : ℕ :=
  ∑ z ∈ keys, edgeMass w (paths z)

theorem pair_leg_weight_sum (G : Graph I A) (allowed : Finset A) (legs : I → Finset E)
    (w : E → ℕ) :
    (∑ z ∈ pairLegs G allowed legs, w z.2.1 * w z.2.2) =
      ∑ e ∈ allowed, pairPrice G (groupMass w legs) e := by
  calc
    _ = ∑ e ∈ allowed, ∑ z ∈ (legs (G.ends e).1).product (legs (G.ends e).2),
          w z.1 * w z.2 :=
      (Finset.sum_sigma' allowed
        (fun e => (legs (G.ends e).1).product (legs (G.ends e).2))
        (fun _ z => w z.1 * w z.2)).symm
    _ = _ := Finset.sum_congr rfl fun e _ => product_sum _ _ w w

end GroupWeights

section PathAndTripodBanks

variable [DecidableEq E]

omit [DecidableEq E] in
theorem edgeMass_mono (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    {A B : Finset E} (h : A ⊆ B) : edgeMass w A ≤ edgeMass w B :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun e _ _ => hw e)

theorem edgeMass_union (w : E → ℕ) {A B : Finset E} (h : Disjoint A B) :
    edgeMass w (A ∪ B) = edgeMass w A * edgeMass w B :=
  Finset.prod_union h

theorem pair_path_bank_mass (G : Graph I A) (allowed : Finset A) (legs : I → Finset E)
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (paths : (Σ _ : A, E × E) → Finset E)
    (different : ∀ z ∈ pairLegs G allowed legs, z.2.1 ≠ z.2.2)
    (retain : ∀ z ∈ pairLegs G allowed legs, {z.2.1,z.2.2} ⊆ paths z) :
    (∑ e ∈ allowed, pairPrice G (groupMass w legs) e) ≤ bankMass w (pairLegs G allowed legs) paths := by
  rw [← pair_leg_weight_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hprod : edgeMass w {z.2.1,z.2.2} = w z.2.1 * w z.2.2 :=
    Finset.prod_pair (different z hz)
  rw [← hprod]
  exact edgeMass_mono w hw (retain z hz)

def tripodLegs (A B C : Finset E) : Finset (E × E × E) := A.product (B.product C)

omit [DecidableEq E] in
theorem tripod_leg_weight_sum (A B C : Finset E) (w : E → ℕ) :
    (∑ z ∈ tripodLegs A B C, w z.1 * w z.2.1 * w z.2.2) =
      (∑ a ∈ A, w a) * (∑ b ∈ B, w b) * (∑ c ∈ C, w c) := by
  simpa only [tripodLegs, Nat.mul_assoc, product_sum] using
    (product_sum A (B.product C) w (fun z => w z.1 * w z.2)).trans
      (congrArg (fun n => (∑ a ∈ A, w a) * n) (product_sum B C w w))

theorem tripod_bank_mass (A B C : Finset E) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    (AB : Disjoint A B) (AC : Disjoint A C) (BC : Disjoint B C)
    (tripods : E × E × E → Finset E)
    (retain : ∀ z ∈ tripodLegs A B C, {z.1,z.2.1,z.2.2} ⊆ tripods z) :
    (∑ a ∈ A, w a) * (∑ b ∈ B, w b) * (∑ c ∈ C, w c) ≤
      bankMass w (tripodLegs A B C) tripods := by
  rw [← tripod_leg_weight_sum]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hA,hBC⟩ := Finset.mem_product.mp hz
  obtain ⟨hB,hC⟩ := Finset.mem_product.mp hBC
  have hAB : z.1 ≠ z.2.1 := fun h => Finset.disjoint_left.mp AB hA (h ▸ hB)
  have hAC : z.1 ≠ z.2.2 := fun h => Finset.disjoint_left.mp AC hA (h ▸ hC)
  have hBC' : z.2.1 ≠ z.2.2 := fun h => Finset.disjoint_left.mp BC hB (h ▸ hC)
  have hnot : z.1 ∉ ({z.2.1,z.2.2} : Finset E) := by simp [hAB,hAC]
  have hprod : edgeMass w {z.1,z.2.1,z.2.2} = w z.1 * w z.2.1 * w z.2.2 := by
    simp only [edgeMass,Finset.prod_insert hnot,Finset.prod_pair hBC',Nat.mul_assoc]
  rw [← hprod]
  exact edgeMass_mono w hw (retain z hz)

end PathAndTripodBanks


section PhysicalNodal

variable [DecidableEq E] [DecidableEq I] [DecidableEq A]

/-- Every path in the bank comes with its two actual leg labels. The
connected allowed-pair budget pays the whole outgoing terminal sum. -/
theorem connected_nodal_outgoing_paid (G : Graph I A) (term : Finset I) (allowed : Finset A)
    (connected : CutConnected G term allowed) (two : 2 ≤ term.card)
    (root : I) (hr : root ∈ term) (legs : I → Finset E)
    (nonempty : ∀ i ∈ term, (legs i).Nonempty)
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (paths : (Σ _ : A, E × E) → Finset E)
    (different : ∀ z ∈ pairLegs G allowed legs, z.2.1 ≠ z.2.2)
    (retain : ∀ z ∈ pairLegs G allowed legs, {z.2.1,z.2.2} ⊆ paths z) :
    (∑ i ∈ term.erase root, groupMass w legs i) ≤
      bankMass w (pairLegs G allowed legs) paths := by
  have hp i hi := groupMass_positive w hw legs i (nonempty i hi)
  exact (outgoing_le_total_minus_one term hr _ (hp root hr)).trans
    ((connected_pair_mass G term allowed connected two _ hp).trans
      (pair_path_bank_mass G allowed legs w hw paths different retain))

omit [DecidableEq A] in
theorem opposite_path_bank_after_one_exclusion (L R : Finset I) {i j : I}
    (hi : i ∈ L) (hj : j ∈ R) (twoL : 2 ≤ L.card) (twoR : 2 ≤ R.card)
    (legs : I → Finset E) (nonL : ∀ i ∈ L, (legs i).Nonempty)
    (nonR : ∀ j ∈ R, (legs j).Nonempty) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    (paths : (Σ _ : I × I, E × E) → Finset E)
    (different : ∀ z ∈ pairLegs (⟨id⟩ : Graph I (I × I)) ((L.product R).erase (i,j)) legs,
      z.2.1 ≠ z.2.2)
    (retain : ∀ z ∈ pairLegs (⟨id⟩ : Graph I (I × I)) ((L.product R).erase (i,j)) legs,
      {z.2.1,z.2.2} ⊆ paths z) :
    (∑ i ∈ L, groupMass w legs i) + (∑ j ∈ R, groupMass w legs j) - 1 ≤
      bankMass w (pairLegs (⟨id⟩ : Graph I (I × I)) ((L.product R).erase (i,j)) legs) paths := by
  have h := bipartite_erase_pair_mass L R hi hj twoL twoR (groupMass w legs)
    (fun x hx => groupMass_positive w hw legs x (nonL x hx))
    (fun x hx => groupMass_positive w hw legs x (nonR x hx))
  exact h.trans (pair_path_bank_mass ⟨id⟩ _ legs w hw paths different retain)

end PhysicalNodal

section ProductWitnesses

variable {J : Type y} [DecidableEq E]

/-- All combinations of two disjoint physical footprints. The old
trace records the variant independently of the two literal part
traces. Any larger graph inference is deliberately out of scope. -/
structure ProductBank (E : Type v) [DecidableEq E] (I : Type x) (J : Type y) where
  leftKeys : Finset I
  rightKeys : Finset J
  variants : ℕ
  leftFootprint : Finset E
  rightFootprint : Finset E
  core : Finset E
  disjoint : Disjoint leftFootprint rightFootprint
  leftSupport : I → Finset E
  rightSupport : J → Finset E
  leftIn : ∀ i ∈ leftKeys, leftSupport i ⊆ leftFootprint
  rightIn : ∀ j ∈ rightKeys, rightSupport j ⊆ rightFootprint
  witness : I → J → Fin variants → Finset E
  containsLeft : ∀ i ∈ leftKeys, ∀ j ∈ rightKeys, ∀ k, leftSupport i ⊆ witness i j k
  containsRight : ∀ i ∈ leftKeys, ∀ j ∈ rightKeys, ∀ k, rightSupport j ⊆ witness i j k
  decodeLeft : Finset E → Option I
  decodeRight : Finset E → Option J
  decodeVariant : I → J → Finset E → Option (Fin variants)
  readLeft : ∀ i ∈ leftKeys, ∀ j ∈ rightKeys, ∀ k,
    decodeLeft (witness i j k ∩ leftFootprint) = some i
  readRight : ∀ i ∈ leftKeys, ∀ j ∈ rightKeys, ∀ k,
    decodeRight (witness i j k ∩ rightFootprint) = some j
  readVariant : ∀ i ∈ leftKeys, ∀ j ∈ rightKeys, ∀ k,
    decodeVariant i j (witness i j k ∩ core) = some k

namespace ProductBank

variable (B : ProductBank E I J)

def keys : Finset (I × J × Fin B.variants) :=
  B.leftKeys.product (B.rightKeys.product Finset.univ)

def output (z : I × J × Fin B.variants) : Finset E := B.witness z.1 z.2.1 z.2.2

def supports : Finset (Finset E) := B.keys.image B.output

theorem output_injOn : Set.InjOn B.output ↑B.keys := by
  intro z hz z' hz' heq
  rcases z with ⟨i,j,k⟩
  rcases z' with ⟨p,q,m⟩
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz'
  have hj' := (Finset.mem_product.mp hj).1
  have hq' := (Finset.mem_product.mp hq).1
  change B.witness i j k = B.witness p q m at heq
  have hL : i = p := Option.some.inj ((B.readLeft i hi j hj' k).symm.trans
    ((congrArg (fun S => B.decodeLeft (S ∩ B.leftFootprint)) heq).trans
      (B.readLeft p hp q hq' m)))
  have hR : j = q := Option.some.inj ((B.readRight i hi j hj' k).symm.trans
    ((congrArg (fun S => B.decodeRight (S ∩ B.rightFootprint)) heq).trans
      (B.readRight p hp q hq' m)))
  subst p
  subst q
  have hK : k = m := Option.some.inj ((B.readVariant i hi j hj' k).symm.trans
    ((congrArg (fun S => B.decodeVariant i j (S ∩ B.core)) heq).trans
      (B.readVariant i hi j hj' m)))
  subst m
  rfl

theorem price_keys (l : I → ℕ) (r : J → ℕ) :
    (∑ z ∈ B.keys, l z.1 * r z.2.1) =
      B.variants * (∑ i ∈ B.leftKeys, l i) * (∑ j ∈ B.rightKeys, r j) := by
  have h : (∑ z ∈ B.rightKeys.product (Finset.univ : Finset (Fin B.variants)), r z.1) =
      (∑ j ∈ B.rightKeys, r j) * B.variants := by
    simpa using product_sum B.rightKeys (Finset.univ : Finset (Fin B.variants)) r (fun _ => 1)
  calc
    _ = (∑ i ∈ B.leftKeys, l i) * ∑ z ∈ B.rightKeys.product
          (Finset.univ : Finset (Fin B.variants)), r z.1 := product_sum _ _ _ _
    _ = _ := by rw [h]; ring

/-- The product lower bound is over actual distinct subdivision support
candidates, not over duplicated choices with the same edge labels. -/
theorem support_mass_ge (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    B.variants * bankMass w B.leftKeys B.leftSupport * bankMass w B.rightKeys B.rightSupport ≤
      ∑ S ∈ B.supports, edgeMass w S := by
  calc
    _ = ∑ z ∈ B.keys, edgeMass w (B.leftSupport z.1) * edgeMass w (B.rightSupport z.2.1) :=
      (B.price_keys _ _).symm
    _ ≤ ∑ z ∈ B.keys, edgeMass w (B.output z) := by
      apply Finset.sum_le_sum
      intro z hz
      have h := Finset.mem_product.mp hz
      have h' := (Finset.mem_product.mp h.2).1
      have hD := Disjoint.mono (B.leftIn z.1 h.1) (B.rightIn z.2.1 h') B.disjoint
      rw [← edgeMass_union w hD]
      exact edgeMass_mono w hw (Finset.union_subset
        (B.containsLeft z.1 h.1 z.2.1 h' z.2.2)
        (B.containsRight z.1 h.1 z.2.1 h' z.2.2))
    _ = _ := (Finset.sum_image B.output_injOn).symm

theorem supports_valid {G : Graph V E} {F : Finset E} {P : Type*} [DecidableEq P]
    (chords : Finset E) (owner : E → P)
    (valid : ∀ i ∈ B.leftKeys, ∀ j ∈ B.rightKeys, ∀ k,
      B.witness i j k ⊆ F ∧ IsKuratowski G (B.witness i j k) ∧
        familyOf B.core chords owner (B.witness i j k) = some .twoPart) :
    ∀ S ∈ B.supports, S ⊆ F ∧ IsKuratowski G S ∧ familyOf B.core chords owner S = some .twoPart := by
  intro S hs
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
  have h := Finset.mem_product.mp hz
  have h' := (Finset.mem_product.mp h.2).1
  exact valid _ h.1 _ h' _

theorem scalar_charge_paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (charge n l r : ℕ)
    (copies : n ≤ B.variants) (massL : l ≤ bankMass w B.leftKeys B.leftSupport)
    (massR : r ≤ bankMass w B.rightKeys B.rightSupport) (budget : charge ≤ n*l*r) :
    charge ≤ ∑ S ∈ B.supports, edgeMass w S :=
  budget.trans ((Nat.mul_le_mul (Nat.mul_le_mul copies massL) massR).trans (B.support_mass_ge w hw))

/-- The fixed standard mixed path contains the literal thread edge.
For a nodal group, either an allowed path bank (one copy) or the
two-tripod bank (two copies) pays the whole aggregate, without an
edgewise injection inside the nodal group. -/
theorem protected_thread_paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (charge n r : ℕ)
    {i : I} (hi : i ∈ B.leftKeys) {e : E} (thread : e ∈ B.leftSupport i)
    (copies : n ≤ B.variants) (nodal : r ≤ bankMass w B.rightKeys B.rightSupport)
    (budget : charge ≤ n*w e*r) : charge ≤ ∑ S ∈ B.supports, edgeMass w S := by
  have h : w e ≤ bankMass w B.leftKeys B.leftSupport :=
    (edgeMass_ge_edge w _ thread (fun x _ => hw x)).trans
      (Finset.single_le_sum (f := fun i => edgeMass w (B.leftSupport i))
        (fun _ _ => Nat.zero_le _) hi)
  exact B.scalar_charge_paid w hw charge n (w e) r copies h nodal budget

theorem same_class_S_S_paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (charge τ σ : ℕ)
    (retainedPositions : 3 ≤ B.variants)
    (massL : τ ≤ bankMass w B.leftKeys B.leftSupport)
    (massR : σ ≤ bankMass w B.rightKeys B.rightSupport)
    (offDiagonalBudget : charge ≤ 2*τ*σ) : charge ≤ ∑ S ∈ B.supports, edgeMass w S := by
  exact B.scalar_charge_paid w hw charge 2 τ σ (by omega) massL massR offDiagonalBudget

theorem opposite_class_S_S_paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (charge τ σ : ℕ)
    (replacedPositions : 9 ≤ B.variants)
    (massL : τ ≤ bankMass w B.leftKeys B.leftSupport)
    (massR : σ ≤ bankMass w B.rightKeys B.rightSupport)
    (outgoingBudget : charge ≤ 4*τ*σ) : charge ≤ ∑ S ∈ B.supports, edgeMass w S := by
  exact B.scalar_charge_paid w hw charge 4 τ σ (by omega) massL massR outgoingBudget

theorem S_T_paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (charge τ m : ℕ)
    (retainedPositions : 2 ≤ B.variants)
    (tripods : τ ≤ bankMass w B.leftKeys B.leftSupport)
    (oppositePaths : m ≤ bankMass w B.rightKeys B.rightSupport)
    (outgoingBudget : charge ≤ 2*τ*m) : charge ≤ ∑ S ∈ B.supports, edgeMass w S :=
  B.scalar_charge_paid w hw charge 2 τ m retainedPositions tripods oppositePaths outgoingBudget

end ProductBank
end ProductWitnesses

section EventGroups

variable [DecidableEq E] {G : Graph V E} {F : Finset E}

def eventGroupCost (D : PL.Drawing G F) (events : Finset (Fin D.crossings)) (w : E → ℕ) : ℕ :=
  ∑ i ∈ events, w (D.event i).first.val * w (D.event i).second.val

def hasLiteralPair (D : PL.Drawing G F) (i : Fin D.crossings) (p : E × E) : Prop :=
  ((D.event i).first.val = p.1 ∧ (D.event i).second.val = p.2) ∨
    ((D.event i).first.val = p.2 ∧ (D.event i).second.val = p.1)

omit [DecidableEq E] in
theorem eventGroupCost_union (D : PL.Drawing G F) (w : E → ℕ)
    {A B : Finset (Fin D.crossings)} (disjoint : Disjoint A B) :
    eventGroupCost D (A ∪ B) w = eventGroupCost D A w + eventGroupCost D B w :=
  Finset.sum_union disjoint

omit [DecidableEq E] in
/-- One point per literal thread pair in the group. The chosen edge
pair may reverse the order of the drawing's event record. -/
theorem event_group_le_product_sum (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (L R : Finset E) (bill : events ↪ (E × E))
    (inside : ∀ i, bill i ∈ L.product R)
    (literal : ∀ i, hasLiteralPair D i.val (bill i)) (w : E → ℕ) :
    eventGroupCost D events w ≤ (∑ e ∈ L, w e) * (∑ f ∈ R, w f) := by
  let price (z : E × E) : ℕ := w z.1 * w z.2
  calc
    _ = ∑ i ∈ events.attach, w (D.event i.val).first.val * w (D.event i.val).second.val :=
      (Finset.sum_attach events _).symm
    _ = ∑ i ∈ events.attach, price (bill i) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases literal i with h|h
      · simp [price,h.1,h.2]
      · simp [price,h.1,h.2,Nat.mul_comm]
    _ = ∑ z ∈ events.attach.map bill, price z := (Finset.sum_map _ bill price).symm
    _ ≤ ∑ z ∈ L.product R, price z := by
      apply Finset.sum_le_sum_of_subset
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      exact inside i
    _ = _ := product_sum _ _ w w

omit [DecidableEq E] in
/-- For a fixed mixed thread, billing is injective only on actual nodal
outgoing edge IDs. The other part may pay with aggregated path/tripod
weights rather than assigning a separate witness to each crossing. -/
theorem fixed_thread_group_le (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (e : E) (outgoing : Finset E) (target : events ↪ E)
    (inside : ∀ i, target i ∈ outgoing)
    (literal : ∀ i, hasLiteralPair D i.val (e,target i)) (w : E → ℕ) :
    eventGroupCost D events w ≤ w e * (∑ f ∈ outgoing, w f) := by
  let bill : events ↪ (E × E) :=
    ⟨fun i => (e,target i), fun _ _ h => target.injective (congrArg Prod.snd h)⟩
  have h := event_group_le_product_sum D events {e} outgoing bill
    (fun i => Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, inside i⟩) literal w
  simpa only [Finset.sum_singleton] using h

omit [DecidableEq E] in
/-- Same-class S/S: only the two off-diagonal target groups are
recorded. The two diagonal target-pair charges are not spent. -/
theorem off_diagonal_event_groups_le (D : PL.Drawing G F)
    (A B : Finset (Fin D.crossings)) (disjoint : Disjoint A B)
    (L0 L1 R0 R1 : Finset E) (mapA : A ↪ E × E) (mapB : B ↪ E × E)
    (inA : ∀ i, mapA i ∈ L0.product R1) (inB : ∀ i, mapB i ∈ L1.product R0)
    (litA : ∀ i, hasLiteralPair D i.val (mapA i))
    (litB : ∀ i, hasLiteralPair D i.val (mapB i)) (w : E → ℕ) (τ σ : ℕ)
    (l0 : (∑ e ∈ L0, w e) ≤ τ) (l1 : (∑ e ∈ L1, w e) ≤ τ)
    (r0 : (∑ f ∈ R0, w f) ≤ σ) (r1 : (∑ f ∈ R1, w f) ≤ σ) :
    eventGroupCost D (A ∪ B) w ≤ 2*τ*σ := by
  rw [eventGroupCost_union D w disjoint]
  have hA := (event_group_le_product_sum D A L0 R1 mapA inA litA w).trans (Nat.mul_le_mul l0 r1)
  have hB := (event_group_le_product_sum D B L1 R0 mapB inB litB w).trans (Nat.mul_le_mul l1 r0)
  rw [Nat.mul_assoc, Nat.two_mul]
  exact Nat.add_le_add hA hB

theorem k5_exception_paid (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (e : E) (outgoing : Finset E) (target : events ↪ E)
    (inside : ∀ i, target i ∈ outgoing)
    (literal : ∀ i, hasLiteralPair D i.val (e,target i)) (w : E → ℕ)
    (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (pathBank tripodBank : Finset (Finset E)) (differentTraces : Disjoint pathBank tripodBank)
    (outBound : (∑ f ∈ outgoing, w f) ≤ a+b+c-1)
    (pathMass : w e * (a*b) ≤ ∑ H ∈ pathBank, edgeMass w H)
    (tripodMass : w e * (2*(a*b*c)) ≤ ∑ H ∈ tripodBank, edgeMass w H) :
    eventGroupCost D events w ≤ ∑ H ∈ pathBank ∪ tripodBank, edgeMass w H := by
  rw [Finset.sum_union differentTraces]
  calc
    _ ≤ w e * (∑ f ∈ outgoing, w f) := fixed_thread_group_le D events e outgoing target inside literal w
    _ ≤ w e * (a*b+2*(a*b*c)) := Nat.mul_le_mul_left _ (outBound.trans (k5_exception_tripods a b c ha hb))
    _ = w e * (a*b) + w e * (2*(a*b*c)) := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add pathMass tripodMass


/-- Individual exceptional events, such as a reciprocal T/T meeting,
use one genuinely distinct support retaining both physical thread
labels. This is separate from the product-of-group-sums method. -/
theorem individual_event_group_paid (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (uses : events → Finset E) (inj : Function.Injective uses)
    (retain : ∀ i, {(D.event i.val).first.val,(D.event i.val).second.val} ⊆ uses i)
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    eventGroupCost D events w ≤ ∑ H ∈ events.attach.image uses, edgeMass w H := by
  calc
    _ = ∑ i ∈ events.attach, w (D.event i.val).first.val * w (D.event i.val).second.val :=
      (Finset.sum_attach events _).symm
    _ ≤ ∑ i ∈ events.attach, edgeMass w (uses i) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (D.event i.val).first.val ≠ (D.event i.val).second.val :=
        fun e => (D.event i.val).distinct (Subtype.ext e)
      have hp : edgeMass w {(D.event i.val).first.val,(D.event i.val).second.val} =
          w (D.event i.val).first.val * w (D.event i.val).second.val := Finset.prod_pair h
      rw [← hp]
      exact edgeMass_mono w hw (retain i)
    _ = _ := (Finset.sum_image inj.injOn).symm

namespace ProductBank

variable {J : Type y} (B : ProductBank E I J)

/-- Actual mixed/nodal cost via the fixed ordinary mixed path, an
injective list of the physically met nodal legs, and the allowed
nodal bank. A single opposite-path bank or two tripod variants
are recovered by taking n equal to one or two. -/
theorem protected_thread_group_paid (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (e : E) (outgoing : Finset E) (target : events ↪ E)
    (inside : ∀ i, target i ∈ outgoing)
    (literal : ∀ i, hasLiteralPair D i.val (e,target i))
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (n r : ℕ)
    {i : I} (hi : i ∈ B.leftKeys) (thread : e ∈ B.leftSupport i)
    (copies : n ≤ B.variants) (nodal : r ≤ bankMass w B.rightKeys B.rightSupport)
    (outBound : (∑ f ∈ outgoing, w f) ≤ n*r) :
    eventGroupCost D events w ≤ ∑ S ∈ B.supports, edgeMass w S := by
  apply B.protected_thread_paid w hw _ n r hi thread copies nodal
  calc
    _ ≤ w e * (∑ f ∈ outgoing, w f) := fixed_thread_group_le D events e outgoing target inside literal w
    _ ≤ w e * (n*r) := Nat.mul_le_mul_left _ outBound
    _ = _ := by ring

/-- Two outward groups of literal legs, allowing one or two terminal
groups per side. The nL*nR factors cover the connected-pair,
opposite-class S/S, and S/T comparisons. -/
theorem paired_event_group_paid (D : PL.Drawing G F) (events : Finset (Fin D.crossings))
    (L R : Finset E) (bill : events ↪ E × E)
    (inside : ∀ i, bill i ∈ L.product R) (literal : ∀ i, hasLiteralPair D i.val (bill i))
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) (nL nR l r : ℕ)
    (copies : nL*nR ≤ B.variants)
    (massL : l ≤ bankMass w B.leftKeys B.leftSupport)
    (massR : r ≤ bankMass w B.rightKeys B.rightSupport)
    (outL : (∑ e ∈ L, w e) ≤ nL*l) (outR : (∑ e ∈ R, w e) ≤ nR*r) :
    eventGroupCost D events w ≤ ∑ S ∈ B.supports, edgeMass w S := by
  apply B.scalar_charge_paid w hw _ (nL*nR) l r copies massL massR
  calc
    _ ≤ (∑ e ∈ L, w e) * (∑ f ∈ R, w f) := event_group_le_product_sum D events L R bill inside literal w
    _ ≤ (nL*l)*(nR*r) := Nat.mul_le_mul outL outR
    _ = _ := by ring

theorem same_class_S_S_event_groups_paid (D : PL.Drawing G F)
    (A B' : Finset (Fin D.crossings)) (disjoint : Disjoint A B')
    (L0 L1 R0 R1 : Finset E) (mapA : A ↪ E × E) (mapB : B' ↪ E × E)
    (inA : ∀ i, mapA i ∈ L0.product R1) (inB : ∀ i, mapB i ∈ L1.product R0)
    (litA : ∀ i, hasLiteralPair D i.val (mapA i))
    (litB : ∀ i, hasLiteralPair D i.val (mapB i)) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    (τ σ : ℕ) (retainedPositions : 3 ≤ B.variants)
    (massL : τ ≤ bankMass w B.leftKeys B.leftSupport)
    (massR : σ ≤ bankMass w B.rightKeys B.rightSupport)
    (l0 : (∑ e ∈ L0, w e) ≤ τ) (l1 : (∑ e ∈ L1, w e) ≤ τ)
    (r0 : (∑ f ∈ R0, w f) ≤ σ) (r1 : (∑ f ∈ R1, w f) ≤ σ) :
    eventGroupCost D (A ∪ B') w ≤ ∑ S ∈ B.supports, edgeMass w S :=
  B.same_class_S_S_paid w hw _ τ σ retainedPositions massL massR
    (off_diagonal_event_groups_le D A B' disjoint L0 L1 R0 R1 mapA mapB inA inB litA litB w τ σ l0 l1 r0 r1)

end ProductBank
end EventGroups

section DistinctRows

variable [DecidableEq E]

/-- Dependent right-hand banks, for example deleting the current
left-hand pair from the allowed opposite-class pairs. The authentic
left trace, not the name of the bank, prevents reuse across rows. -/
theorem dependent_rows_paid (w : E → ℕ) (rows : Finset I)
    (uses : I → Finset (Finset E)) (footprint : Finset E) (decode : Finset E → Option I)
    (recover : ∀ i ∈ rows, ∀ S ∈ uses i, decode (S ∩ footprint) = some i)
    (cost : I → ℕ) (rowBound : ∀ i ∈ rows, cost i ≤ ∑ H ∈ uses i, edgeMass w H) :
    (∑ i ∈ rows, cost i) ≤ ∑ H ∈ rows.biUnion uses, edgeMass w H := by
  have hD (i) (hi : i ∈ rows) (j) (hj : j ∈ rows) (hne : i ≠ j) :
      Disjoint (uses i) (uses j) := by
    apply Finset.disjoint_left.mpr
    intro H hI hJ
    exact hne (Option.some.inj ((recover i hi H hI).symm.trans (recover j hj H hJ)))
  calc
    _ ≤ ∑ i ∈ rows, ∑ H ∈ uses i, edgeMass w H := Finset.sum_le_sum rowBound
    _ = _ := (Finset.sum_biUnion (s := rows) (t := uses) (f := edgeMass w) hD).symm

theorem uniform_dependent_rows_paid (w : E → ℕ) (rows : Finset I)
    (uses : I → Finset (Finset E)) (footprint : Finset E) (decode : Finset E → Option I)
    (recover : ∀ i ∈ rows, ∀ S ∈ uses i, decode (S ∩ footprint) = some i)
    (left : I → ℕ) (right : ℕ)
    (rowBound : ∀ i ∈ rows, left i * right ≤ ∑ H ∈ uses i, edgeMass w H) :
    (∑ i ∈ rows, left i) * right ≤ ∑ H ∈ rows.biUnion uses, edgeMass w H := by
  rw [Finset.sum_mul]
  exact dependent_rows_paid w rows uses footprint decode recover _ rowBound

end DistinctRows

end Kuratowski.TwoPartLedger
