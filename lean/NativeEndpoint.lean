import Kuratowski.PLDrawing

/-! The zero-obstruction base case of the actual crossing endpoint.
These statements expose, rather than assume, the missing no-subdivision
to planar-drawing theorem. -/
namespace Kuratowski.NativeEndpoint
open Classical
noncomputable section

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Graph V E) (F : Finset E)

def NoKuratowski : Prop := ¬ ∃ S : Finset E, S⊆F ∧ IsKuratowski G S

def PlanarPL : Prop := ∃ D : PL.Drawing G F, D.crossings=0

theorem noKuratowski_iff_count_zero :
    NoKuratowski G F ↔ (kuratowskiSets G F).card=0 := by
  rw [Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
  constructor
  · intro hn ⟨S,hS⟩
    exact hn ⟨S,(mem_kuratowskiSets _ _ _).mp hS⟩
  · intro hn ⟨S,hS⟩
    exact hn ⟨S,(mem_kuratowskiSets _ _ _).mpr hS⟩

theorem zero_obstruction_base_equiv (hn : NoKuratowski G F) :
    PlanarPL G F ↔ PL.HasAtMost G F (fun _=>1) (weightedCount G (fun _=>1) F) := by
  have hc := (noKuratowski_iff_count_zero G F).mp hn
  rw [weightedCount_one,hc]
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D,by rw [D.cost_one,hD]⟩
  · rintro ⟨D,hD⟩
    rw [D.cost_one] at hD
    exact ⟨D,by omega⟩

/-- An unconditional unit crossing theorem would include the genuine
forward direction of Kuratowski's planarity theorem, even if the
positive-obstruction cases were handled by separate machinery. -/
theorem planar_of_weightedBound (ht : PL.WeightedBound G F) (hn : NoKuratowski G F) :
    PlanarPL G F :=
  (zero_obstruction_base_equiv G F hn).mpr (ht (fun _=>1) (fun _ _=>Nat.le_refl _))

#print axioms planar_of_weightedBound
end
end Kuratowski.NativeEndpoint
