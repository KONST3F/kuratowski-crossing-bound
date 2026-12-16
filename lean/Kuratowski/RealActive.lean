import Kuratowski.RealMinimum

/-! Only prices on active edges are relevant. In fact one finite menu
of drawings contains an optimum at every admissible price vector.
This assertion is weaker than a single simultaneous drawing. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}

theorem cost_agrees (D : Drawing G F) {w v : E→ℝ} (h : ∀ e∈F, w e=v e) :
    D.realCost w = D.realCost v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (h _ (D.event i).first.property) (h _ (D.event i).second.property)

variable [Fintype E]

theorem mass_agrees (G : Graph V E) {w v : E→ℝ} (h : ∀ e∈F, w e=v e) :
    realWeightedCount G w F = realWeightedCount G v F := by
  apply Finset.sum_congr rfl
  intro S hS
  exact Finset.prod_congr rfl (fun e he => h e (((mem_kuratowskiSets _ _ _).mp hS).1 he))

theorem active_real (h : Bound G F) (w : E→ℝ) (hw : ∀ e∈F,1≤w e) :
    ∃ D : Drawing G F, D.realCost w ≤ realWeightedCount G w F ∧
      ∀ T : Drawing G F, D.realCost w ≤ T.realCost w := by
  let v : E→ℝ := fun e => max 1 (w e)
  have he : ∀ e∈F, w e=v e := fun e ha => (max_eq_right (hw e ha)).symm
  obtain ⟨D,h₁,h₂⟩ := real_minimum h v (fun _ => le_max_left _ _)
  exact ⟨D,by rwa [cost_agrees D he,mass_agrees G he],fun T => by
    rw [cost_agrees D he,cost_agrees T he]
    exact h₂ T⟩

/-- Finitely many coefficientwise minimal crossing profiles suffice,
independently of prices. This statement does not need a mass bound. -/
theorem finite_profiles (G : Graph V E) (F : Finset E) :
    ∃ A : Finset (Drawing G F), ∀ T : Drawing G F, ∃ D∈A,
      (drawingTally D).profile ≤ (drawingTally T).profile := by
  let c : Drawing G F → Option E × Option E → ℕ := fun D => (drawingTally D).profile
  let U := Set.range c
  let M := {m | Minimal (· ∈ U) m}
  have antichain : IsAntichain (· ≤ ·) M := by
    intro x hx y hy hn hxy
    exact hn (le_antisymm hxy (hy.2 hx.1 hxy))
  let : Fintype M := (WellQuasiOrderedLE.finite_of_isAntichain antichain).fintype
  let make : M → Drawing G F := fun m => Classical.choose (show m.val ∈ Set.range c from m.property.1)
  have hmake (m : M) : c (make m)=m.val :=
    Classical.choose_spec (show m.val ∈ Set.range c from m.property.1)
  refine ⟨Finset.univ.image make,fun T => ?_⟩
  obtain ⟨m,hm,hu⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal (Set.mem_range_self T)
  let a : M := ⟨m,hu⟩
  refine ⟨make a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
  change c (make a) ≤ c T
  rw [hmake]
  exact hm

theorem finite_menu (h : Bound G F) :
    ∃ A : Finset (Drawing G F), ∀ w : E→ℝ, (∀ e∈F,1≤w e) →
      ∃ D∈A, D.realCost w ≤ realWeightedCount G w F ∧
        ∀ T : Drawing G F, D.realCost w ≤ T.realCost w := by
  obtain ⟨A,hA⟩ := finite_profiles G F
  refine ⟨A,fun w hw => ?_⟩
  obtain ⟨B,h₁,h₂⟩ := active_real h w hw
  obtain ⟨D,hD,hd⟩ := hA B
  have cmp : D.realCost w ≤ B.realCost w := by
    let v : E→ℝ := fun e => max 1 (w e)
    have he : ∀ e∈F, w e=v e := fun e ha => (max_eq_right (hw e ha)).symm
    rw [cost_agrees D he,cost_agrees B he]
    change (drawingTally D).amount v ≤ (drawingTally B).amount v
    rw [Tally.amount_eq,Tally.amount_eq]
    exact Tally.mono v (fun e => zero_le_one.trans (le_max_left _ _)) hd
  exact ⟨D,hD,cmp.trans h₁,fun T => cmp.trans (h₂ T)⟩

end
end Kuratowski.SupportCuts.Prices
#print axioms Kuratowski.SupportCuts.Prices.active_real
#print axioms Kuratowski.SupportCuts.Prices.finite_menu
