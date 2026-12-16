
import CrossingReplacement

/-! A foreign arc whose open trace avoids the isolated cell has exactly
the old exterior events with a reconstructed arc. -/
namespace Kuratowski.PL.CrossingReplacement
namespace IsolatedChain
variable {cell : Plane→Prop} {L M R : Arc} (H : IsolatedChain cell L M R)

theorem attach_foreign_meetings (D : Arc)
    (hAvoid : ∀ X, D.interiorContains X → ¬cell X) (X : Plane) :
    (H.attach.interiorContains X ∧ D.interiorContains X) ↔
      (L.interiorContains X ∧ D.interiorContains X) ∨ (R.interiorContains X ∧ D.interiorContains X) := by
  rw [H.attach_interior]
  constructor
  · rintro ⟨h,hD⟩
    rcases h with h | rfl | h | rfl | h
    · exact Or.inl ⟨h,hD⟩
    · exact (hAvoid _ hD (H.center_inside zeroT)).elim
    · exact (hAvoid _ hD (H.middle_interior_inside h)).elim
    · exact (hAvoid _ hD (H.center_inside oneT)).elim
    · exact Or.inr ⟨h,hD⟩
  · rintro (⟨h,hD⟩|⟨h,hD⟩)
    · exact ⟨Or.inl h,hD⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))),hD⟩

theorem attach_foreign_proper_events (D : Arc)
    (hAvoid : ∀ X, D.interiorContains X → ¬cell X) (X : Plane) :
    H.attach.ProperBetween D X ↔ L.ProperBetween D X ∨ R.ProperBetween D X := by
  rw [H.attach_proper_left]
  constructor
  · rintro (h|h|h)
    · exact Or.inl h
    · obtain ⟨i,j,hM,hD,_⟩ := h
      have hMi := Arc.onOpenPiece_isInterior M i X hM
      have hDi := Arc.onOpenPiece_isInterior D j X hD
      exact (hAvoid _ hDi (H.middle_interior_inside hMi)).elim
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem foreign_attach_proper_events (D : Arc)
    (hAvoid : ∀ X, D.interiorContains X → ¬cell X) (X : Plane) :
    D.ProperBetween H.attach X ↔ D.ProperBetween L X ∨ D.ProperBetween R X := by
  rw [Arc.properBetween_swap D H.attach X,H.attach_foreign_proper_events D hAvoid,
    Arc.properBetween_swap L D X,Arc.properBetween_swap R D X]

end IsolatedChain
end Kuratowski.PL.CrossingReplacement
