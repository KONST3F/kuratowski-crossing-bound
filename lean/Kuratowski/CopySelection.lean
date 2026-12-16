import Kuratowski.PLDrawing
import Kuratowski.ParallelCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-! Integral edge weights by choosing one copy in each parallel bundle.
No optimality or generic position beyond the finite PL drawing axioms is needed. -/
namespace Kuratowski.PL.CopySelection
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} [Fintype E] {G : Graph V E} {w : E→ℕ}

abbrev Copy (w : E→ℕ) := Σ e : E, Fin (w e)
abbrev Choice (w : E→ℕ) := ∀ e : E, Fin (w e)
abbrev All (A : Type) [Fintype A] := ↥(Finset.univ : Finset A)

def bundles (G : Graph V E) (w : E→ℕ) : Graph V (Copy w) :=
  ⟨fun x => G.ends x.1⟩

def take (χ : Choice w) (e : All E) : All (Copy w) :=
  ⟨⟨e.val,χ e.val⟩, Finset.mem_univ _⟩

def base (x : All (Copy w)) : All E := ⟨x.val.1, Finset.mem_univ _⟩

theorem take_inj (χ : Choice w) : Function.Injective (take χ) := by
  intro e f h
  exact congrArg base h

def used (χ : Choice w) (x : All (Copy w)) : Prop := χ x.val.1 = x.val.2

theorem used_iff (χ : Choice w) (x : All (Copy w)) : used χ x ↔ take χ (base x) = x := by
  rcases x with ⟨⟨e,a⟩,_⟩
  simp [used,take,base]

variable (D : Drawing (bundles G w) Finset.univ) (χ : Choice w)

def survives (i : Fin D.crossings) : Prop :=
  used χ (D.event i).first ∧ used χ (D.event i).second

def curves : CurveSystem G Finset.univ where
  place := D.curves.place
  arc := fun e => D.curves.arc (take χ e)
  begin_at := fun e => D.curves.begin_at (take χ e)
  end_at := fun e => D.curves.end_at (take χ e)
  avoid_vertices := fun e => D.curves.avoid_vertices (take χ e)

def subEvent (i : {i // survives D χ i}) : (curves D χ).Crossing where
  first := base (D.event i.val).first
  second := base (D.event i.val).second
  distinct := fun h => (D.event i.val).distinct (by
    rw [← (used_iff _ _).mp i.property.1, ← (used_iff _ _).mp i.property.2, h])
  location := (D.event i.val).location
  proper := by
    change D.curves.Proper (take χ (base (D.event i.val).first))
      (take χ (base (D.event i.val).second)) _
    rw [(used_iff _ _).mp i.property.1, (used_iff _ _).mp i.property.2]
    exact (D.event i.val).proper

/-- Literally discard the other parallel copies; no smoothing or changes
to the selected arcs. All and only surviving crossings are recorded. -/
def restrict : Drawing G Finset.univ where
  curves := curves D χ
  all_meetings_proper := fun e f h =>
    D.all_meetings_proper _ _ ((take_inj χ).ne h)
  no_triple := fun e f g h h' h'' =>
    D.no_triple _ _ _ ((take_inj χ).ne h) ((take_inj χ).ne h') ((take_inj χ).ne h'')
  crossings := Fintype.card {i // survives D χ i}
  event := fun i => subEvent D χ ((Fintype.equivFin _).symm i)
  no_duplicates := by
    intro i j h
    exact (Fintype.equivFin _).symm.injective (Subtype.ext (D.no_duplicates h))
  all_recorded := by
    intro e f h x hx
    obtain ⟨i,hi,h'⟩ := D.all_recorded _ _ ((take_inj χ).ne h) x hx
    have hu : survives D χ i := by
      unfold survives
      rcases h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> exact ⟨rfl,rfl⟩
    refine ⟨Fintype.equivFin _ ⟨i,hu⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    refine ⟨hi,?_⟩
    change (base (D.event i).first = e ∧ base (D.event i).second = f) ∨
      (base (D.event i).first = f ∧ base (D.event i).second = e)
    rcases h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl ⟨congrArg base h₁,congrArg base h₂⟩
    · exact .inr ⟨congrArg base h₁,congrArg base h₂⟩

def charge (i : Fin D.crossings) :=
  w (D.event i).first.val.1 * w (D.event i).second.val.1

theorem restrict_cost :
    (restrict D χ).certificate.cost w = ∑ i, if survives D χ i then charge D i else 0 := by
  rw [← Finset.sum_filter,Finset.sum_subtype (p:=survives D χ) _ (fun x => by simp),WeightedCrossing.Certificate.cost,
    Drawing.certificate,List.map_ofFn,List.sum_ofFn]
  exact (Fintype.equivFin {i // survives D χ i}).symm.sum_comp (fun i => charge D i.val)

private def replaceEquiv {e f : E} (hne : e ≠ f) (a : Fin (w e)) (b : Fin (w f)) :
    ({χ : Choice w // χ e=a ∧ χ f=b} × Fin (w e) × Fin (w f)) ≃ Choice w where
  toFun := fun p => Function.update (Function.update p.1.val e p.2.1) f p.2.2
  invFun := fun ψ =>
    (⟨Function.update (Function.update ψ e a) f b,
      by rw [Function.update_of_ne hne,Function.update_self],
      by rw [Function.update_self]⟩,ψ e,ψ f)
  left_inv := by
    rintro ⟨⟨ψ,h₁,h₂⟩,a',b'⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · funext g
      by_cases hg : g=e
      · subst g
        simp [Function.update_of_ne hne,h₁]
      by_cases hk : g=f
      · subst g
        simp [h₂]
      simp [Function.update_of_ne hg,Function.update_of_ne hk]
    · simp [Function.update_of_ne hne]
    · simp
  right_inv := by
    intro ψ
    funext g
    by_cases hg : g=e
    · subst g
      simp [Function.update_of_ne hne]
    by_cases hk : g=f
    · subst g
      simp
    simp [Function.update_of_ne hg,Function.update_of_ne hk]

theorem two_free_coordinates {e f : E} (hne : e ≠ f) (a : Fin (w e)) (b : Fin (w f)) :
    (∑ χ : Choice w, if χ e=a ∧ χ f=b then w e * w f else 0) = Fintype.card (Choice w) := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Fintype.card_subtype]
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_congr (replaceEquiv hne a b)

theorem one_event (i : Fin D.crossings) :
    (∑ χ : Choice w, if survives D χ i then charge D i else 0) =
      if (D.event i).first.val.1 = (D.event i).second.val.1 then 0 else Fintype.card (Choice w) := by
  split
  next h =>
    have he : base (D.event i).first = base (D.event i).second := Subtype.ext h
    refine Finset.sum_eq_zero (fun χ _ => ite_eq_right ?_)
    intro hu
    exact (D.event i).distinct (((used_iff _ _).mp hu.1).symm.trans
      ((congrArg (take χ) he).trans ((used_iff _ _).mp hu.2)))
  next h =>
    simpa [survives,used,charge] using two_free_coordinates h (D.event i).first.val.2 (D.event i).second.val.2

/-- Each old crossing between different original edges contributes exactly
one on average; a crossing inside one bundle is never retained. -/
theorem average_identity :
    (∑ χ : Choice w, (restrict D χ).certificate.cost w) =
      (∑ i, if (D.event i).first.val.1 = (D.event i).second.val.1
        then 0 else Fintype.card (Choice w)) := by
  simp only [restrict_cost]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => one_event D i

theorem select (hw : ∀ e, 1 ≤ w e) :
    ∃ χ : Choice w, (restrict D χ).certificate.cost w ≤ D.crossings := by
  by_contra! h
  have hn : (Finset.univ : Finset (Choice w)).Nonempty :=
    ⟨fun e => ⟨0,hw e⟩,Finset.mem_univ _⟩
  have H := Finset.sum_lt_sum_of_nonempty hn (fun χ _ => h χ)
  rw [average_identity,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at H
  refine not_lt.mpr ?_ H
  calc
    _ ≤ ∑ _i : Fin D.crossings, Fintype.card (Choice w) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      split <;> simp
    _ = D.crossings * Fintype.card (Choice w) := by simp

private theorem weight_of_bundle (e : E) :
    Bundles.weight (Sigma.fst : Copy w → E) Finset.univ (fun _ => 1) e = w e := by
  let s := Bundles.fiber (Sigma.fst : Copy w → E) Finset.univ e
  have hc : (Finset.univ : Finset (Fin (w e))).card = s.card := by
    refine Finset.card_bij (fun i _ => (⟨e,i⟩ : Copy w)) (fun _ _ => ?_) ?_ ?_
    · simp [s,Bundles.fiber]
    · intro a _ b _ hab
      exact eq_of_heq (Sigma.mk.inj hab).2
    · rintro ⟨f,b⟩ hf
      have h : f=e := (Finset.mem_filter.mp hf).2
      subst f
      exact ⟨b,Finset.mem_univ _,rfl⟩
  rw [Finset.card_univ,Fintype.card_fin] at hc
  change (∑ _x ∈ s, 1) = w e
  simp [hc]

theorem bundle_count (G : Graph V E) (hw : ∀ e, 1 ≤ w e) :
    (kuratowskiSets (bundles G w) Finset.univ).card = weightedCount G w Finset.univ := by
  let π := (Sigma.fst : Copy w → E)
  have pres : ∀ e, G.Joins (π e) ((bundles G w).ends e).1 ((bundles G w).ends e).2 :=
    fun e => Or.inl (Prod.eta _).symm
  have im : Finset.univ.image π = Finset.univ := by
    ext e
    exact ⟨fun _ => Finset.mem_univ _,fun _ =>
      Finset.mem_image.mpr ⟨⟨e,⟨0,hw e⟩⟩,Finset.mem_univ _,rfl⟩⟩
  have wt : Bundles.weight π Finset.univ (fun _ => 1) = w := funext weight_of_bundle
  have H := ParallelCollapse.weightedCount_collapse (G:=bundles G w) (H:=G)
    π pres Finset.univ (fun _ => 1)
  rwa [weightedCount_one,im,wt] at H

/-- The nontrivial direction of the integer corollary, using only
the unweighted result for the indicated bundle graph. -/
theorem weighted_of_bundle (G : Graph V E) (hw : ∀ e, 1 ≤ w e)
    (h : ∃ D : Drawing (bundles G w) Finset.univ,
      D.crossings ≤ (kuratowskiSets (bundles G w) Finset.univ).card) :
    HasAtMost G Finset.univ w (weightedCount G w Finset.univ) := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨χ,hχ⟩ := select D hw
  exact ⟨restrict D χ,hχ.trans (hD.trans_eq (bundle_count G hw))⟩

theorem integer_equivalence :
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card) ↔
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      WeightedBound G Finset.univ) := by
  constructor
  · intro h V E _ _ G w hw
    exact weighted_of_bundle G (fun e => hw e (Finset.mem_univ _)) (h _)
  · intro h V E _ _ G
    obtain ⟨D,hD⟩ := h G (fun _ => 1) (fun _ _ => le_rfl)
    exact ⟨D,by rwa [Drawing.cost_one, weightedCount_one] at hD⟩

#print axioms average_identity
#print axioms select
#print axioms bundle_count
#print axioms weighted_of_bundle
#print axioms integer_equivalence
end
end Kuratowski.PL.CopySelection
