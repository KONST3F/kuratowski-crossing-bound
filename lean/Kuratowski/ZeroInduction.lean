import Kuratowski.ZeroBase

/-! Classical Kuratowski criterion, obstruction-free direction, on a
deletion-three connected graph. Induction is on vertex count, not on
a fixed vertex type. -/
namespace Kuratowski.Zero
open Rotation
open scoped Classical
noncomputable section

private theorem spherical_induction (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    Fintype.card V=n → 2≤n → G.IsSimple → UnitRouting.Stage.DeletionThree G →
    (∀ S,¬IsKuratowski G S) → Nonempty (Sphere G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ G hsize hn hG hc hNo
    by_cases h4 : Fintype.card V≤4
    · exact small_sphere hG hc (by omega) h4
    have h5 : 5≤Fintype.card V := by omega
    let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    obtain ⟨e,hd,hq4,hlt,hq,hc'⟩ := SimpleContraction.exists_smaller_three G hG.1 hc h5
    let Q := SimpleContraction.graph G hd
    let : Fintype (SimpleContraction.Edge G hd) :=
      Fintype.ofInjective _ (SimpleContraction.repEmbedding G hd).injective
    have he : G.Joins e (G.ends e).1 (G.ends e).2 := Or.inl rfl
    have hNo' (S) : ¬IsKuratowski Q S := by
      intro hS
      obtain ⟨T,hT⟩ := SimpleContraction.lift_kuratowski_set G hd he hS
      exact hNo _ hT
    obtain ⟨B⟩ := ih _ (hlt.trans_eq hsize) Q rfl (by omega) hq hc' hNo'
    exact uncontract hd hG hc h5 hNo he hc' hq4 B

/-- A spherical native rotation on the whole graph. No embedding
hypothesis is needed, and subdivision obstructions use actual edge IDs. -/
theorem spherical {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (hG : G.IsSimple) (hc : UnitRouting.Stage.DeletionThree G)
    (h2 : 2≤Fintype.card V) (hNo : ∀ S,¬IsKuratowski G S) : Nonempty (Sphere G) :=
  spherical_induction _ G rfl h2 hG hc hNo

#print axioms spherical
end
end Kuratowski.Zero
