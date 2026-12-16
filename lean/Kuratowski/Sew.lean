import Kuratowski.SewApart
import Kuratowski.SewExpose

/-! Geometric zero- and one-sums. These results take actual PL drawings
and output an actual drawing of the union. Neither a chosen outer face
nor any embedding data or local compatibility are hypotheses. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {A B : Finset E}

private theorem contact {D : Drawing G A} {T : Drawing G B}
    {M : ImageMap D} {N : ImageMap T} {v : V}
    (hM : M.map (D.curves.place v)=(0,0))
    (hN : N.map (T.curves.place v)=(0,0))
    (hl : ∀ p∈carrier D, p≠D.curves.place v → (M.map p).1<0)
    (hr : ∀ q∈carrier T, q≠T.curves.place v → 0<(N.map q).1)
    {p q : Plane} (hp : p∈carrier D) (hq : q∈carrier T) (he : M.map p=N.map q) :
    p=D.curves.place v ∧ q=T.curves.place v := by
  by_cases a : p=D.curves.place v
  · exact ⟨a,N.inj hq (.inl ⟨v,rfl⟩) (he.symm.trans (a ▸ hM.trans hN.symm))⟩
  have b : q≠T.curves.place v := fun h =>
    a (M.inj hp (.inl ⟨v,rfl⟩) (he.trans (h ▸ hN.trans hM.symm)))
  have ht := hl _ hp a
  rw [he] at ht
  exact (lt_asymm ht (hr _ hq b)).elim

theorem pointed_union [Finite V] (D : Drawing G A) (T : Drawing G B)
    (hd : Disjoint A B) (v : V) (hu : ∀ p, uses G A p → uses G B p → p=v) :
    ∃ R : Drawing G (A ∪ B), R.certificate.events=D.certificate.events++T.certificate.events := by
  obtain ⟨M,hM,hl⟩ := expose_left D v
  obtain ⟨N,hN,hr⟩ := expose_right T v
  have meet := @contact _ _ _ _ _ D T M N v hM hN hl hr
  have H : Aligned M.drawing N.drawing := by
    refine ⟨hd,?_,?_,?_,?_,?_⟩
    · intro p h₁ h₂
      rw [hu p h₁ h₂]
      exact hM.trans hN.symm
    · intro p q eq
      obtain ⟨h₁,h₂⟩ := meet (.inl ⟨p,rfl⟩) (.inl ⟨q,rfl⟩) eq
      exact (D.curves.place.injective h₁).trans (T.curves.place.injective h₂).symm
    · rintro e q ⟨t,h₁,h₂,he⟩
      have hh := meet (.inr ⟨e,t,rfl⟩) (.inl ⟨q,rfl⟩) ((M.arc_point e t).symm.trans he)
      exact D.curves.avoid_vertices _ v ⟨t,h₁,h₂,hh.1⟩
    · rintro f p ⟨t,h₁,h₂,he⟩
      have hh := meet (.inl ⟨p,rfl⟩) (.inr ⟨f,t,rfl⟩) (he.symm.trans (N.arc_point f t))
      exact T.curves.avoid_vertices _ v ⟨t,h₁,h₂,hh.2⟩
    · rintro e f _ ⟨t,h₁,h₂,rfl⟩ ⟨s,_,_,hs⟩
      have hh := meet (.inr ⟨e,t,rfl⟩) (.inr ⟨f,s,rfl⟩)
        ((M.arc_point e t).symm.trans (hs.symm.trans (N.arc_point f s)))
      exact D.curves.avoid_vertices _ v ⟨t,h₁,h₂,hh.1⟩
  exact ⟨H.join,H.events.trans (congrArg₂ List.append M.events N.events)⟩

theorem thin_union [Finite V] (D : Drawing G A) (T : Drawing G B)
    (hd : Disjoint A B)
    (hu : ∀ x y, uses G A x → uses G B x → uses G A y → uses G B y → x=y) :
    ∃ R : Drawing G (A ∪ B), R.certificate.events=D.certificate.events++T.certificate.events := by
  by_cases h : ∃ v, uses G A v ∧ uses G B v
  · obtain ⟨v,h₁,h₂⟩ := h
    exact pointed_union D T hd v (fun p a b => hu p v a b h₁ h₂)
  exact separated_union D T hd (fun v a b => h ⟨v,a,b⟩)

/-- The thin surgery interface. No positivity, simplicity or looplessness
is needed for the stronger event-list theorem above. -/
theorem sew {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    (_hG : G.Loopless) (A B : Finset E) (hd : Disjoint A B)
    (hu : ∀ x y, uses G A x → uses G B x → uses G A y → uses G B y → x=y)
    (w : E → ℕ) (_hw : ∀ e∈A∪B,1≤w e) (D : Drawing G A) (T : Drawing G B) :
    HasAtMost G (A ∪ B) w (D.certificate.cost w + T.certificate.cost w) := by
  obtain ⟨R,hR⟩ := thin_union D T hd hu
  exact ⟨R,by simp [WeightedCrossing.Certificate.cost,hR]⟩

#print axioms pointed_union
#print axioms thin_union
#print axioms sew
end
end Kuratowski.PL.Sew

