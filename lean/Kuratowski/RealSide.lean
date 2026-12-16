import Kuratowski.RealPrices
import Kuratowski.SupportPolePaths

/-! A distinct real-edge first (or last) incidence at a pole
accounts for a distinct simple path. No rational approximation of
the side tariffs is necessary. -/
namespace Kuratowski.SupportCuts.Prices
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

private theorem prod_above (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) (S : Finset E) :
    1 ≤ ∏ e ∈ S,w e := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S h ih =>
    rw [Finset.prod_insert h]
    exact one_le_mul_of_one_le_of_one_le (hw e) ih

private theorem pole_billed (w : E → ℝ) (hw : ∀ e, 1 ≤ w e) {s t x : V}
    (hx : x = s ∨ x = t)
    (hasPath : ∀ e ∈ F, G.Incident e x → ∃ S ∈ pathSets G F s t, e ∈ S) :
    star G F w x ≤ path G F w s t := by
  let I := F.filter fun e => G.Incident e x
  have hc (e : I) : ∃ S ∈ pathSets G F s t, e.val ∈ S := by
    have he := Finset.mem_filter.mp e.property
    exact hasPath e.val he.1 he.2
  choose f H hmem using hc
  have hi (e : I) : G.Incident e.val x := (Finset.mem_filter.mp e.property).2
  have inj : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    obtain ⟨_,P,hP⟩ := (mem_pathSets _ _ _ _ _).mp (H e)
    have he : e.val ∈ P.edges := hP.symm ▸ hmem e
    have hg : g.val ∈ P.edges := (hP.trans h).symm ▸ hmem g
    rcases hx with rfl|rfl
    · exact P.initial_incident_unique he hg (hi e) (hi g)
    · exact P.terminal_incident_unique he hg (hi e) (hi g)
  change (∑ e ∈ I, w e) ≤ ∑ S ∈ pathSets G F s t, ∏ e ∈ S,w e
  rw [← Finset.sum_attach I w]
  calc
    (∑ e ∈ I.attach, w e.val) ≤ ∑ e ∈ I.attach, ∏ a ∈ f e,w a := by
      apply Finset.sum_le_sum
      intro e _
      rw [← Finset.mul_prod_erase _ w (hmem e)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hw e.val)) (prod_above w hw _)
    _ = ∑ S ∈ I.attach.image f, ∏ a ∈ S,w a := by rw [Finset.sum_image inj.injOn]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S h
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
        exact H e
      · exact fun S _ _ => zero_le_one.trans (prod_above w hw S)

theorem side_real {s t : V} (hG : G.Loopless)
    (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B) (hb : B.Nonempty)
    (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t)
    (hs : Touch G A s) (w : E→ℝ) (hw : ∀ e, 1 ≤ w e) :
    1 ≤ path G A w s t ∧
    star G A w s ≤ path G A w s t ∧
    star G A w t ≤ path G A w s t := by
  have hp := first_edge_in_path hG h hu hd hb hc
  obtain ⟨e,he,hi⟩ := hs
  obtain ⟨S,hS,_⟩ := hp e he hi
  exact ⟨(prod_above w hw S).trans (Finset.single_le_sum
      (fun X _ => zero_le_one.trans (prod_above w hw X)) hS),
    pole_billed w hw (.inl rfl) hp,
    pole_billed w hw (.inr rfl) (last_edge_in_path hG h hu hd hb hc)⟩

#print axioms side_real
end
end Kuratowski.SupportCuts.Prices
