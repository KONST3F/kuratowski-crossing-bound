import Kuratowski.LaneStacks

/-! Pair the two local comparison bits belonging to a shared strip.
Only bits on a shared strip can change when track orders change. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : Kind}

namespace Lanes
abbrev Reading := ℕ × Bool × Bool
abbrev Bit := ZMod 2

def truth (p : Prop) : Bit := if p then 1 else 0

def back (p q : FiniteRoutes.Route) (x : Reading) : Reading :=
  if x.1 ∈ p ∧ x.1 ∈ q then
    match neighbour p x.1 x.2.1, neighbour q x.1 x.2.2 with
    | some r, some s => if r = s then (r,!x.2.1,!x.2.2) else x
    | _,_ => x
  else x

theorem back_step {p q : FiniteRoutes.Route} {r s : ℕ} {b c : Bool}
    (ht : r ∈ p) (hu : r ∈ q)
    (hts : neighbour p r b = some s) (hus : neighbour q r c = some s) :
    back p q (r,b,c) = (s,!b,!c) := by
  simp [back,ht,hu,hts,hus]

theorem back_cases (p q : FiniteRoutes.Route) (r : ℕ) (b c : Bool) :
    (back p q (r,b,c) = (r,b,c) ∧
      (∀ s, r ∈ p → r ∈ q → neighbour p r b = some s → neighbour q r c ≠ some s)) ∨
    (∃ s, r ∈ p ∧ r ∈ q ∧ neighbour p r b = some s ∧ neighbour q r c = some s ∧
      back p q (r,b,c) = (s,!b,!c)) := by
  by_cases h : ∃ s, r ∈ p ∧ r ∈ q ∧ neighbour p r b = some s ∧ neighbour q r c = some s
  · obtain ⟨s,ht,hu,h₁,h₂⟩ := h
    exact .inr ⟨s,ht,hu,h₁,h₂,back_step ht hu h₁ h₂⟩
  refine .inl ⟨?_,fun s ht hu h₁ h₂ => h ⟨s,ht,hu,h₁,h₂⟩⟩
  unfold back
  split
  · rename_i h'
    cases h₁ : neighbour p r b with
    | none => rfl
    | some s =>
      cases h₂ : neighbour q r c with
      | none => rfl
      | some v =>
        have ne : s ≠ v := by
          intro he; subst v; exact h ⟨s,h'.1,h'.2,h₁,h₂⟩
        simp [ne]
  · rfl

def readings : Finset Reading := Finset.range 9 ×ˢ Finset.univ

theorem readings_iff {x : Reading} : x ∈ readings ↔ x.1 < 9 := by
  simp [readings]

end Lanes

namespace Plan
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem back_twice (t u : P.Thread) (x : Reading) :
    back (P.route t) (P.route u) (back (P.route t) (P.route u) x) = x := by
  obtain ⟨r,b,c⟩ := x
  rcases back_cases (P.route t) (P.route u) r b c with ⟨h,_⟩|⟨s,ht,hu,h₁,h₂,h⟩
  · rw [h,h]
  · obtain ⟨hts,et⟩ := P.return_neighbour t ht h₁
    obtain ⟨hus,eu⟩ := P.return_neighbour u hu h₂
    rw [h,back_step hts hus et eu,Bool.not_not,Bool.not_not]

theorem back_mem (t u : P.Thread) (x : Reading) (hx : x ∈ readings) :
    back (P.route t) (P.route u) x ∈ readings := by
  obtain ⟨r,b,c⟩ := x
  rcases back_cases (P.route t) (P.route u) r b c with ⟨h,_⟩|⟨s,ht,_,h₁,_,h⟩
  · rwa [h]
  · rw [h,readings_iff]
    exact P.room_lt t (P.return_neighbour t ht h₁).1

namespace Address
variable {P} {α : Type} [DecidableEq α] {A : P.Address α}

theorem Stacked.flipped (H : A.Stacked) (i : P.M.Segment) (b : Bool)
    {j k : Fin P.width} (hne : j ≠ k) :
    (A.trackIdx i b j < A.trackIdx i b k ↔ ¬ A.trackIdx i (!b) j < A.trackIdx i (!b) k) := by
  have ne : A.trackIdx i (!b) j ≠ A.trackIdx i (!b) k := A.unequal_tracks hne
  have h : A.trackIdx i b j < A.trackIdx i b k ↔ A.trackIdx i (!b) k < A.trackIdx i (!b) j := by
    cases b
    · exact H.opposite i _ _ hne
    · exact (H.opposite i _ _ hne.symm).symm
  omega

theorem Stacked.reverse_slot (H : A.Stacked) (st : P.Lanes)
    {t u : P.Thread} (htu : t ≠ u) {r s : ℕ} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h₁ : neighbour (P.route t) r b = some s) (h₂ : neighbour (P.route u) r c = some s) :
    (A.slot st r t b < A.slot st r u c ↔ ¬ A.slot st s t (!b) < A.slot st s u (!c)) := by
  obtain ⟨hts,et⟩ := P.return_neighbour t ht h₁
  obtain ⟨hus,eu⟩ := P.return_neighbour u hu h₂
  rw [A.slot_track st ht h₁,A.slot_track st hu h₂,A.slot_track st hts et,A.slot_track st hus eu,
    P.M.gate_back (P.itinerary t ht h₁).1]
  exact H.flipped _ _ (fun h => htu (P.line_injective st _ h))

variable (A)

def comparison (st : P.Lanes) (t u : P.Thread) (x : Reading) : Bit :=
  if x.1 ∈ P.route t ∧ x.1 ∈ P.route u then
    truth (A.slot st x.1 t x.2.1 < A.slot st x.1 u x.2.2)
  else 0

def change (st z : P.Lanes) (t u : P.Thread) (x : Reading) : Bit :=
  A.comparison st t u x - A.comparison z t u x

variable {A}
theorem Stacked.cancel (H : A.Stacked) (st z : P.Lanes) {t u : P.Thread} (htu : t ≠ u)
    (x : Reading) : A.change st z t u x +
      A.change st z t u (back (P.route t) (P.route u) x) = 0 := by
  obtain ⟨r,b,c⟩ := x
  rcases back_cases (P.route t) (P.route u) r b c with ⟨h,_⟩|⟨s,ht,hu,h₁,h₂,h⟩
  · rw [h,CharTwo.add_self_eq_zero]
  · have hts := (P.return_neighbour t ht h₁).1
    have hus := (P.return_neighbour u hu h₂).1
    rw [h]
    simp only [change,comparison,ht,hu,hts,hus,and_self,ite_true,
      H.reverse_slot st htu ht hu h₁ h₂,H.reverse_slot z htu ht hu h₁ h₂,truth]
    split_ifs <;> decide

theorem Stacked.moves (H : A.Stacked) (st z : P.Lanes) {t u : P.Thread} (htu : t ≠ u)
    (x : Reading) (hn : A.change st z t u x ≠ 0) : back (P.route t) (P.route u) x ≠ x := by
  obtain ⟨r,b,c⟩ := x
  rcases back_cases (P.route t) (P.route u) r b c with ⟨_,h⟩|⟨s,_,_,_,_,h⟩
  · exfalso
    apply hn
    by_cases hr : r ∈ P.route t ∧ r ∈ P.route u
    · have eq := H.same st z hr.1 hr.2 htu (b := b) (c := c) (fun s => h s hr.1 hr.2)
      simp only [change,comparison,hr,eq,sub_self]
    · simp [change,comparison,hr]
  · rw [h]
    intro he
    have hb : (!b) = b := congrArg (fun x : Reading => x.2.1) he
    cases b <;> contradiction

theorem Stacked.sum_same (H : A.Stacked) (st z : P.Lanes) {t u : P.Thread} (htu : t ≠ u) :
    ∑ x ∈ readings, A.comparison st t u x = ∑ x ∈ readings, A.comparison z t u x := by
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  exact Finset.sum_involution (fun x _ => back (P.route t) (P.route u) x)
    (fun x _ => H.cancel st z htu x) (fun x _ => H.moves st z htu x)
    (P.back_mem t u) (fun x _ => P.back_twice t u x)

#print axioms Stacked.sum_same
end Address
end Plan
end
end Kuratowski.OnePart
