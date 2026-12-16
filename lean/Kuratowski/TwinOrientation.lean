import Kuratowski.ZeroBook

/-! A consistent side of a doubled strand. Two partial matchings give
a simultaneous two-colouring, including on closed unused components.
The proof uses no component enumeration or parity assumption: the two
orbits under their product cannot meet across a matched pair. -/
namespace Kuratowski.Twin
open scoped Classical
noncomputable section

variable {α : Type}

private def orbit (f : α→α) : Setoid α where
  r x y := ∃ i j : ℕ, f^[i] x=f^[j] y
  iseqv := {
    refl := fun _ => ⟨0,0,rfl⟩
    symm := fun ⟨i,j,h⟩ => ⟨j,i,h.symm⟩
    trans := by
      rintro x y z ⟨i,j,h⟩ ⟨k,l,g⟩
      refine ⟨k+i,j+l,?_⟩
      rw [Function.iterate_add_apply,h,← Function.iterate_add_apply,Nat.add_comm k j,
        Function.iterate_add_apply,g,Function.iterate_add_apply]
  }

private theorem no_meeting (j k : α→α) (hj : Function.Involutive j) (hk : Function.Involutive k)
    (nj : ∀ x,j x≠x) (nk : ∀ x,k x≠x) (x : α) (n : ℕ) :
    (k ∘ j)^[n] x≠j x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => exact Ne.symm (nj x)
    | 1 => exact nk _
    | n+2 =>
      intro e
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply] at e
      apply ih n (by omega) ((k ∘ j) x)
      apply (hk.injective.comp hj.injective)
      rw [e]
      simp only [Function.comp_apply,hj _,hk _]

private theorem disjoint_orbits (j k : α→α) (hj : Function.Involutive j) (hk : Function.Involutive k)
    (nj : ∀ x,j x≠x) (nk : ∀ x,k x≠x) (x : α) :
    ¬(orbit (k ∘ j)).r x (j x) := by
  rintro ⟨m,n,h⟩
  have inj := hk.injective.comp hj.injective
  rcases Nat.le_total m n with hmn|hnm
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Function.iterate_add_apply] at h
    apply no_meeting j k hj hk nj nk (j x) r
    rw [hj]
    exact ((inj.iterate m) h).symm
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Function.iterate_add_apply] at h
    exact no_meeting j k hj hk nj nk x r ((inj.iterate n) h)

private theorem free_colour (j k : α→α) (hj : Function.Involutive j) (hk : Function.Involutive k)
    (nj : ∀ x,j x≠x) (nk : ∀ x,k x≠x) :
    ∃ b : α→Bool,(∀ x,b (j x)= !b x) ∧ (∀ x,b (k x)= !b x) := by
  let R := orbit (k ∘ j)
  let c : α → Quotient R := Quotient.mk R
  let b := fun x => decide (WellOrderingRel (c x) (c (j x)))
  have hb (x : α) : b (j x) = !b x := by
    unfold b
    rw [hj]
    rcases trichotomous_of WellOrderingRel (c x) (c (j x)) with h|h|h
    · simp [h,asymm h]
    · exact (disjoint_orbits j k hj hk nj nk x (Quotient.exact h)).elim
    · simp [h,asymm h]
  refine ⟨b,hb,?_⟩
  intro x
  rw [← hb]
  have h1 : c (k x)=c (j x) := Quotient.sound (show R.r _ _ from
    ⟨0,1,by simp [hj _]⟩)
  have h2 : c (j (k x))=c (j (j x)) := Quotient.sound (show R.r _ _ from
    ⟨1,0,by simp [hj _,hk _]⟩)
  unfold b
  rw [h1,h2]

private def totalize (j : α→α) (x : α×Bool) : α×Bool :=
  (j x.1,if j x.1=x.1 then !x.2 else x.2)

private theorem total_invol (j : α→α) (hj : Function.Involutive j) :
    Function.Involutive (totalize j) := by
  rintro ⟨x,b⟩
  by_cases h : j x=x
  · simp [totalize,h]
  · simp [totalize,h,hj x,Ne.symm h]

private theorem total_free (j : α→α) (x : α×Bool) : totalize j x≠x := by
  intro h
  have hh : j x.1=x.1 := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  simp [totalize,hh] at he

theorem orient (j k : α→α) (hj : Function.Involutive j) (hk : Function.Involutive k) :
    ∃ b : α→Bool,(∀ x,j x≠x → b (j x)= !b x) ∧ (∀ x,k x≠x → b (k x)= !b x) := by
  obtain ⟨b,h1,h2⟩ := free_colour _ _ (total_invol _ hj) (total_invol _ hk) (total_free _) (total_free _)
  exact ⟨fun x => b (x,false),fun x hx => by simpa [totalize,hx] using h1 (x,false),
    fun x hx => by simpa [totalize,hx] using h2 (x,false)⟩

#print axioms orient
end
end Kuratowski.Twin
