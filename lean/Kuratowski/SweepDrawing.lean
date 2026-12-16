import Kuratowski.SweepFive

/-! Extracting an actual recorded crossing in any labelled copy of K5. -/
namespace Kuratowski.PL.Sweep
open Classical
noncomputable section

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

def Separate (G : Graph V E) (e f : E) : Prop :=
  ∀ v, G.Incident e v → ¬ G.Incident f v

theorem separate_swap {e f : E} (h : Separate G e f) : Separate G f e :=
  fun v hf he => h v he hf

theorem placed_on_wire (C : CurveSystem G F) (e : F) (v : V) (t : UnitInterval)
    (h : (C.arc e).point t = C.place v) : G.Incident e.val v := by
  rcases (show zeroT ≤ t from t.property.1).eq_or_lt with h₁|h₁
  · rw [← h₁,C.begin_at] at h
    exact Or.inl (C.place.injective h)
  rcases (show t ≤ oneT from t.property.2).eq_or_lt with h₂|h₂
  · rw [h₂,C.end_at] at h
    exact Or.inr (C.place.injective h)
  exact (C.avoid_vertices e v ⟨t,h₁,h₂,h⟩).elim

theorem meeting_interior (C : CurveSystem G F) {e f : F} (h : Separate G e.val f.val)
    {t u : UnitInterval} (he : (C.arc e).point t = (C.arc f).point u) :
    (C.arc e).interiorContains ((C.arc e).point t) := by
  rcases (show zeroT ≤ t from t.property.1).eq_or_lt with h₁|h₁
  · rw [← h₁,C.begin_at] at he
    exact (h _ (Or.inl rfl) (placed_on_wire C f _ u he.symm)).elim
  rcases (show t ≤ oneT from t.property.2).eq_or_lt with h₂|h₂
  · rw [h₂,C.end_at] at he
    exact (h _ (Or.inr rfl) (placed_on_wire C f _ u he.symm)).elim
  exact ⟨t,h₁,h₂,rfl⟩

theorem recorded_meeting (D : Drawing G F) {e f : F} (h : Separate G e.val f.val)
    {t u : UnitInterval} (he : (D.curves.arc e).point t = (D.curves.arc f).point u) :
    ∃ i : Fin D.crossings, ((D.event i).first = e ∧ (D.event i).second = f) ∨
      ((D.event i).first = f ∧ (D.event i).second = e) := by
  have hn : e ≠ f := by
    rintro rfl
    exact h _ (Or.inl rfl) (Or.inl rfl)
  have he₁ := meeting_interior D.curves h he
  have he₂ := meeting_interior D.curves (separate_swap h) he.symm
  rw [← he] at he₂
  obtain ⟨i,_,hi⟩ := D.all_recorded _ _ hn _ (D.all_meetings_proper _ _ hn _ he₁ he₂)
  exact ⟨i,hi⟩

/-- A labelled five-clique in a drawing has an internal recorded event,
even if it belongs to a much larger ambient multigraph. -/
theorem clique_event (D : Drawing G F) (f : Fin 5 ↪ V)
    (edge : (i j : Fin 5) → i < j → F)
    (endpoints : ∀ i j h, G.ends (edge i j h).val = (f i,f j)) :
    ∃ i : Fin D.crossings, (∃ a b h, (D.event i).first = edge a b h) ∧
                           (∃ c d h, (D.event i).second = edge c d h) := by
  let A : Wires := fun a b h => D.curves.arc (edge a b h)
  have hl (a b : Fin 5) (h : a < b) : (A a b h).point zeroT = (f.trans D.curves.place) a := by
    unfold A
    rw [D.curves.begin_at,endpoints]
    rfl
  have hr (a b : Fin 5) (h : a < b) : (A a b h).point oneT = (f.trans D.curves.place) b := by
    unfold A
    rw [D.curves.end_at,endpoints]
    rfl
  obtain ⟨a,b,c,d,hab,hcd,⟨hac,had,hbc,hbd⟩,t,u,he⟩ :=
    independent_meeting (f.trans D.curves.place) A hl hr
  have hs : Separate G (edge a b hab).val (edge c d hcd).val := by
    intro v hv hw
    simp only [Graph.Incident,endpoints] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with g|g <;>
      exact (by first | exact hac (f.injective g.symm) | exact had (f.injective g.symm) |
                exact hbc (f.injective g.symm) | exact hbd (f.injective g.symm))
  obtain ⟨i,hi⟩ := recorded_meeting D hs he
  rcases hi with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨i,⟨a,b,hab,hx⟩,⟨c,d,hcd,hy⟩⟩
  · exact ⟨i,⟨c,d,hcd,hx⟩,⟨a,b,hab,hy⟩⟩

end
end Kuratowski.PL.Sweep
