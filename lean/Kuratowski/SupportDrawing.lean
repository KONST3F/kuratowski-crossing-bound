import Kuratowski.SupportRestriction
import PLTranslate

/-!
Extending a drawing from the active support does not change any edge,
any crossing point or either label of any event. Unused vertices are
placed on a fresh line strictly to the right of the compact picture.
-/
namespace Kuratowski.SupportCuts
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

def activeName (e : F) : (Finset.univ : Finset F) := ⟨e,Finset.mem_univ _⟩

theorem activeName_ne {e f : F} (h : e ≠ f) : activeName e ≠ activeName f :=
  fun he => h (congrArg Subtype.val he)

def inactivePlace [Fintype V] (b : ℝ) (v : V) : Plane :=
  (b+1,((Fintype.equivFin V v).val:ℝ))

theorem inactive_injective [Fintype V] (b : ℝ) :
    Function.Injective (inactivePlace (V:=V) b) := by
  intro u v h
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective (R:=ℝ)
    (congrArg Prod.snd h)))

variable [Fintype V] (D : Drawing (native G F) Finset.univ)

/-- Obtain a placement of the *whole* vertex type, including every isolate. -/
theorem extendPlace :
    ∃ place : V ↪ Plane,
      (∀ a : Vert G F, place a.val = D.curves.place a) ∧
      ∀ e : F, ∀ v : V, ¬ (D.curves.arc (activeName e)).interiorContains (place v) := by
  obtain ⟨_,b,hv,he⟩ := D.x_bounds
  let p := fun x : V => if h : Touch G F x then D.curves.place ⟨x,h⟩ else inactivePlace b x
  have far (v : Vert G F) (z : V) : D.curves.place v ≠ inactivePlace b z := by
    intro h
    have hh := (hv v).2
    rw [h] at hh
    exact (not_lt_of_ge hh) (lt_add_one b)
  have hp : Function.Injective p := by
    intro x y h
    dsimp only [p] at h
    by_cases hx : Touch G F x <;> by_cases hy : Touch G F y
    · rw [dite_eq_left hx,dite_eq_left hy] at h
      exact congrArg Subtype.val (D.curves.place.injective h)
    · rw [dite_eq_left hx,dite_eq_right hy] at h
      exact (far _ _ h).elim
    · rw [dite_eq_right hx,dite_eq_left hy] at h
      exact (far _ _ h.symm).elim
    · rw [dite_eq_right hx,dite_eq_right hy] at h
      exact inactive_injective b h
  refine ⟨⟨p,hp⟩,fun a => ?_,fun e v h => ?_⟩
  · exact dite_eq_left a.property
  · change (D.curves.arc (activeName e)).interiorContains (p v) at h
    unfold p at h
    by_cases H : Touch G F v
    · rw [dite_eq_left H] at h
      exact D.curves.avoid_vertices _ _ h
    · rw [dite_eq_right H] at h
      obtain ⟨t,_,_,ht⟩ := h
      have hh := (he (activeName e) t).2
      rw [ht] at hh
      exact (not_lt_of_ge hh) (lt_add_one b)

theorem ambient_drawing :
    ∃ D' : Drawing G F, D'.crossings = D.crossings ∧
      ∀ w : E → ℕ, D'.certificate.cost w = D.certificate.cost (fun e => w e.val) := by
  obtain ⟨p,hp,havoid⟩ := extendPlace D
  let C : CurveSystem G F :=
    { place := p
      arc := fun e => D.curves.arc (activeName e)
      begin_at := fun e => (D.curves.begin_at (activeName e)).trans
        (hp ((native G F).ends e).1).symm
      end_at := fun e => (D.curves.end_at (activeName e)).trans
        (hp ((native G F).ends e).2).symm
      avoid_vertices := havoid }
  let crossing : Fin D.crossings → C.Crossing := fun i =>
    { first := (D.event i).first.val
      second := (D.event i).second.val
      distinct := fun h => (D.event i).distinct (Subtype.ext h)
      location := (D.event i).location
      proper := (D.event i).proper }
  let D' : Drawing G F :=
    { curves := C
      all_meetings_proper := fun e f h x he hf =>
        D.all_meetings_proper (activeName e) (activeName f) (activeName_ne h) x he hf
      no_triple := fun e f g h₁ h₂ h₃ x he hf =>
        D.no_triple (activeName e) (activeName f) (activeName g)
          (activeName_ne h₁) (activeName_ne h₂) (activeName_ne h₃) x he hf
      crossings := D.crossings
      event := crossing
      no_duplicates := D.no_duplicates
      all_recorded := by
        intro e f hef x hx
        obtain ⟨i,hi,h⟩ := D.all_recorded _ _ (activeName_ne hef) x hx
        exact ⟨i,hi,h.imp
          (fun H => ⟨congrArg Subtype.val H.1,congrArg Subtype.val H.2⟩)
          (fun H => ⟨congrArg Subtype.val H.1,congrArg Subtype.val H.2⟩)⟩ }
  refine ⟨D',rfl,fun w => ?_⟩
  simp only [WeightedCrossing.Certificate.cost,Drawing.certificate,List.map_ofFn]
  rfl

theorem native_bound [Fintype E] (G : Graph V E) (F : Finset E)
    (hn : WeightedBound (native G F) Finset.univ) : WeightedBound G F := by
  intro w hw
  obtain ⟨d,hd⟩ := hn (fun e => w e.val) (fun e _ => hw e.val e.property)
  obtain ⟨d',_,heq⟩ := ambient_drawing d
  exact ⟨d', (heq w).trans_le (hd.trans (native_mass_le G F w))⟩

#print axioms ambient_drawing
#print axioms native_bound
end
end Kuratowski.SupportCuts
