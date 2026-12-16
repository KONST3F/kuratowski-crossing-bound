import SpliceSide

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
variable {V E : Type}

theorem touch_side_iff (G : Graph V E) (S : Finset E) (s t x : V) :
    Touch (G.addVirtual s t) (augmented S) x ↔ Touch G S x ∨ x=s ∨ x=t := by
  constructor
  · rintro ⟨e,he,hx⟩
    cases e with
    | none =>
      exact .inr (hx.elim (fun h => .inl h.symm) (fun h => .inr h.symm))
    | some e =>
      exact .inl ⟨e,realPart_subset (Finset.Subset.rfl (s := augmented S)) ((mem_realPart _ _).mpr he),hx⟩
  · rintro (⟨e,he,hx⟩|rfl|rfl)
    · exact ⟨some e,(originalEdge S ⟨e,he⟩).property,hx⟩
    · exact ⟨none,(virtualEdge S).property,.inl rfl⟩
    · exact ⟨none,(virtualEdge S).property,.inr rfl⟩

theorem touch_union_iff (G : Graph V E) (A B : Finset E) (x : V) :
    Touch G (A∪B) x ↔ Touch G A x ∨ Touch G B x := by
  constructor
  · rintro ⟨e,h,hx⟩
    rcases Finset.mem_union.mp h with h|h
    · exact .inl ⟨e,h,hx⟩
    · exact .inr ⟨e,h,hx⟩
  · rintro (⟨e,h,hx⟩|⟨e,h,hx⟩)
    · exact ⟨e,Finset.mem_union_left _ h,hx⟩
    · exact ⟨e,Finset.mem_union_right _ h,hx⟩

def excludeBoth {A : Type} (a b : A) (l : List A) : List A :=
  l.filter fun v => decide (v≠a ∧ v≠b)

@[simp] theorem mem_excludeBoth {A : Type} (a b v : A) (l : List A) :
    v ∈ excludeBoth a b l ↔ v ∈ l ∧ v ≠ a ∧ v ≠ b := by
  simp [excludeBoth]

theorem list_with_poles {A : Type} (a b : A) (h : a≠b) (l : List A)
    (hn : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) :
    (a :: b :: excludeBoth a b l).Nodup ∧ (a :: b :: excludeBoth a b l).Perm l := by
  have hn' : (a :: b :: excludeBoth a b l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,hn.filter _⟩⟩ <;> simp [h]
  refine ⟨hn',(List.perm_ext_iff_of_nodup hn' hn).mpr (fun x => ?_)⟩
  by_cases hx : x=a
  · subst x
    simp [ha]
  by_cases hx' : x=b
  · subst x
    simp [hb]
  simp [hx,hx']

/-- Images of two side-specific off-pole vertex lists partition the actual
union support. The indexing maps are injective even with parallel edge IDs. -/
theorem offPole_partition {G : Graph V E} (Z : TwoPole G) (l r u : List V)
    (hl : l.Nodup) (hr : r.Nodup) (hu : u.Nodup)
    (hL : ∀ x, x∈l ↔ Touch G Z.left x ∧ x≠Z.s ∧ x≠Z.t)
    (hR : ∀ x, x∈r ↔ Touch G Z.right x ∧ x≠Z.s ∧ x≠Z.t)
    (hU : ∀ x, x∈u ↔ Touch G (Z.left∪Z.right) x ∧ x≠Z.s ∧ x≠Z.t) :
    (l++r).Perm u := by
  have hd : (l++r).Nodup := List.nodup_append.mpr ⟨hl,hr,fun a ha b hb he => by
    subst b
    obtain ⟨HT,Hs,Ht⟩ := (hL a).mp ha
    exact (Z.common a HT ((hR a).mp hb).1).elim Hs Ht⟩
  refine (List.perm_ext_iff_of_nodup hd hu).mpr (fun x => ?_)
  rw [List.mem_append,hL,hR,hU,touch_union_iff]
  tauto

end
end Kuratowski.Rotation.Painted
