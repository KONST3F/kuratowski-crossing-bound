import Kuratowski.SharpDrawing

/-! The crossing number is the least number of recorded double points in
a genuine polygonal drawing. The extremal spectrum records attained minima;
the theorems below never use a default value of an empty infimum or of an
unbounded supremum. The upper-bound premise is explicit in the reductions.
-/
namespace Kuratowski.PL.Extremal
open Classical
noncomputable section

variable {V E : Type} [Fintype E]

def counts (G : Graph V E) : Set ℕ :=
  {n | ∃ D : Drawing G Finset.univ, D.crossings = n}

def crossingNumber (G : Graph V E) : ℕ := sInf (counts G)

def occurrences (G : Graph V E) : ℕ := (kuratowskiSets G Finset.univ).card

theorem crossing_min (G : Graph V E) (h : (counts G).Nonempty) :
    IsLeast (counts G) (crossingNumber G) :=
  ⟨Nat.sInf_mem h,fun _ hn => Nat.sInf_le hn⟩

theorem attained (G : Graph V E) {m : ℕ} (h : ∃ D : Drawing G Finset.univ, D.crossings ≤ m) :
    IsLeast (counts G) (crossingNumber G) ∧ crossingNumber G ≤ m := by
  obtain ⟨D,hD⟩ := h
  have hd : D.crossings ∈ counts G := ⟨D,rfl⟩
  exact ⟨crossing_min G ⟨_,hd⟩,(Nat.sInf_le hd).trans hD⟩

theorem unit_bound (G : Graph V E) (h : WeightedBound G Finset.univ) :
    ∃ D : Drawing G Finset.univ, D.crossings ≤ occurrences G := by
  obtain ⟨D,hD⟩ := h (fun _ => 1) (fun _ _ => le_rfl)
  rw [Drawing.cost_one,weightedCount_one] at hD
  exact ⟨D,hD⟩

theorem sharp_crossing (k : ℕ) :
    occurrences (Sharp.copies k) = k ∧ crossingNumber (Sharp.copies k) = k := by
  obtain ⟨hc,⟨D,hD⟩,hl⟩ := Sharp.sharp_example k
  obtain ⟨⟨A,hA⟩,hu⟩ := crossing_min (Sharp.copies k) ⟨k,⟨D,hD⟩⟩
  exact ⟨hc,le_antisymm (hu (show k ∈ counts _ from ⟨D,hD⟩)) ((hl A).trans_eq hA)⟩

/-- At fixed k, the set of actual minimum crossing counts for graphs
with exactly k distinct Kuratowski edge sets. A drawing must exist. -/
def spectrum (k : ℕ) : Set ℕ :=
  {n | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Graph V E),
      occurrences G = k ∧ IsLeast (counts G) n}

def F (k : ℕ) : ℕ := sSup (spectrum k)

theorem sharp_attained (k : ℕ) : k ∈ spectrum k := by
  obtain ⟨hk,⟨D,hD⟩,hl⟩ := Sharp.sharp_example k
  refine ⟨Sharp.Vert k,Sharp.Edge k,inferInstance,inferInstance,Sharp.copies k,
    hk,⟨D,hD⟩,?_⟩
  rintro n ⟨D',rfl⟩
  exact hl D'

theorem greatest_of_upper
    (upper : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      ∃ D : Drawing G Finset.univ, D.crossings ≤ occurrences G) (k : ℕ) :
    IsGreatest (spectrum k) k := by
  refine ⟨sharp_attained k,?_⟩
  rintro n ⟨V,E,hV,hE,G,hk,⟨_,hl⟩⟩
  obtain ⟨D,hD⟩ := upper G
  exact (hl (show D.crossings ∈ counts G from ⟨D,rfl⟩)).trans (hD.trans_eq hk)

theorem formula_of_upper
    (upper : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      ∃ D : Drawing G Finset.univ, D.crossings ≤ occurrences G) (k : ℕ) :
    F k = k := (greatest_of_upper upper k).csSup_eq

end
end Kuratowski.PL.Extremal
