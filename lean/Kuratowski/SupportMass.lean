import Kuratowski.SupportCuts

/-! Graph-side inequalities and simplification of the parallel weights. -/
namespace Kuratowski.SupportCuts
open Classical
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

def redirect (a b e : E) : E := if e=b then a else e

theorem redirect_image {a b : E} (ha : a ∈ F) (hne : a ≠ b) :
    F.image (redirect a b) = F.erase b := by
  ext e
  constructor
  · intro hm
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
    by_cases h : f=b
    · simp [redirect,h,hne,ha]
    · simp [redirect,h,hf]
  · intro hm
    obtain ⟨h,he⟩ := Finset.mem_erase.mp hm
    exact Finset.mem_image.mpr ⟨e,he,ite_eq_right h⟩

theorem weight_keep {a b : E} (ha : a∈F) (hb : b∈F) (hne : a≠b) (w : E→ℕ) :
    Bundles.weight (redirect a b) F w a = w a + w b := by
  have hf : Bundles.fiber (redirect a b) F a = {a,b} := by
    ext x
    by_cases hx : x=b
    · simp [Bundles.fiber,redirect,hx,hb]
    · by_cases he : x=a
      · simp [Bundles.fiber,redirect,he,ha,hne]
      · simp [Bundles.fiber,redirect,he,hx]
  rw [Bundles.weight,hf,Finset.sum_insert (by simpa),Finset.sum_singleton]

theorem weight_else {a b e : E} (he : e∈F) (hea : e≠a) (heb : e≠b) (w : E→ℕ) :
    Bundles.weight (redirect a b) F w e = w e := by
  have hf : Bundles.fiber (redirect a b) F e = {e} := by
    ext x
    by_cases hx : x=b
    · simp [Bundles.fiber,redirect,hx,hea.symm,heb.symm]
    · by_cases hm : x=e
      · simp [Bundles.fiber,redirect,hm,he,heb]
      · simp [Bundles.fiber,redirect,hx,hm]
  rw [Bundles.weight,hf,Finset.sum_singleton]

theorem weight_positive {a b : E} (ha : a∈F) (hb : b∈F) (hne : a≠b)
    (w : E→ℕ) (hw : ∀ e∈F, 1 ≤ w e) :
    ∀ e ∈ F.erase b, 1 ≤ Bundles.weight (redirect a b) F w e := by
  intro e he
  obtain ⟨heb,he⟩ := Finset.mem_erase.mp he
  by_cases hx : e=a
  · subst e
    rw [weight_keep ha hb hne]
    exact (hw a ha).trans (Nat.le_add_right _ _)
  · rw [weight_else he hx heb]
    exact hw e he

theorem redirect_mass [Fintype E] {a b : E} (ha : a∈F) (hne : a ≠ b)
    (hp : G.Parallel a b) (w : E→ℕ) :
    weightedCount G w F = weightedCount G (Bundles.weight (redirect a b) F w) (F.erase b) := by
  have joins (e) : G.Joins (redirect a b e) (G.ends e).1 (G.ends e).2 := by
    by_cases h : e=b
    · subst e
      rw [redirect,ite_eq_left rfl]
      exact hp
    · rw [redirect,ite_eq_right h]
      exact Or.inl (Prod.eta _).symm
  have h := ParallelCollapse.weightedCount_collapse (G:=G) (H:=G) (redirect a b) joins F w
  rw [redirect_image ha hne] at h
  exact h

theorem support_nonempty {S : Finset E} (h : IsKuratowski G S) : S.Nonempty := by
  obtain ⟨k,X,rfl⟩ := h
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (by
    have := k.vertex_card
    exact lt_of_lt_of_le (by decide : 1 < 5) this))
  have hv := X.kuratowski_branch_degree v
  rw [Graph.degreeOn_eq] at hv
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hv)
  exact ⟨e,(Finset.mem_filter.mp he).1⟩

/-- Only disjointness and inclusion are needed for the zero/one join;
a spanning subdivision, if any, can simply remain unused. -/
theorem disjoint_mass [Fintype E] (G : Graph V E) (hd : Disjoint A B) (w : E→ℕ) :
    weightedCount G w A + weightedCount G w B ≤ weightedCount G w (A ∪ B) := by
  have d : Disjoint (kuratowskiSets G A) (kuratowskiSets G B) := by
    refine Finset.disjoint_left.mpr ?_
    intro S hA hB
    obtain ⟨ha,hS⟩ := (mem_kuratowskiSets _ _ _).mp hA
    obtain ⟨hb,_⟩ := (mem_kuratowskiSets _ _ _).mp hB
    obtain ⟨e,he⟩ := support_nonempty hS
    exact Finset.disjoint_left.mp hd (ha he) (hb he)
  unfold weightedCount
  rw [← Finset.sum_union d]
  apply Finset.sum_le_sum_of_subset
  intro S hs
  rw [mem_kuratowskiSets]
  rcases Finset.mem_union.mp hs with h|h
  · obtain ⟨hA,hS⟩ := (mem_kuratowskiSets _ _ _).mp h
    exact ⟨hA.trans Finset.subset_union_left,hS⟩
  · obtain ⟨hB,hS⟩ := (mem_kuratowskiSets _ _ _).mp h
    exact ⟨hB.trans Finset.subset_union_right,hS⟩

theorem augmented_card (A : Finset E) : (augmented A).card = A.card+1 := by
  unfold augmented
  rw [Finset.card_insert_of_notMem,Finset.card_map]
  simp [someEmbedding]

theorem augmented_positive {p : ℕ} (hp : 1 ≤ p) {w : E→ℕ} (hw : ∀ e∈A, 1≤w e) :
    ∀ f ∈ augmented A, 1 ≤ augmentedWeight w p f := by
  rintro (_|e) h
  · exact hp
  · exact hw _ (by simpa [augmented,someEmbedding] using h)

#print axioms redirect_mass
#print axioms disjoint_mass
end
end Kuratowski.SupportCuts
