import Kuratowski.ArcRefine

/-! Piecewise affine coordinate calculus on an arc, allowing a set of
protected parameter values at which no new knot may be introduced.
The maximum operation is used only when its two arguments are strictly
ordered at every protected value. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section

def clean (S : Finset UnitInterval) (u v : UnitInterval) : Prop :=
  ∀ t ∈ S, ¬ (u < t ∧ t < v)

def rate (u t v : UnitInterval) : ℝ := ((t:ℝ)-(u:ℝ))/((v:ℝ)-(u:ℝ))

theorem rate_bounds {u t v : UnitInterval} (hu : u<v) (h₁ : u≤t) (h₂ : t≤v) :
    0 ≤ rate u t v ∧ rate u t v ≤ 1 := by
  have hd : 0 < (v:ℝ)-u := sub_pos.mpr hu
  exact ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right (show (t:ℝ) ≤ v from h₂) (u:ℝ))⟩

def LinearOn (f : UnitInterval → ℝ) (u v : UnitInterval) : Prop :=
  ∀ t, u ≤ t → t ≤ v → f t = (1-rate u t v)*f u + rate u t v*f v

def Spline (Z : UnitInterval → Prop) (f : UnitInterval → ℝ) : Prop :=
  Continuous f ∧ ∃ S : Finset UnitInterval, zeroT ∈ S ∧ oneT ∈ S ∧
    (∀ t ∈ S, ¬ Z t) ∧ ∀ u v, u < v → clean S u v → LinearOn f u v

private theorem covers {S : Finset UnitInterval} (h₀ : zeroT ∈ S) (h₁ : oneT ∈ S)
    {u v : UnitInterval} (hu : u<v) (hc : clean S u v) :
    ∃ a∈S, ∃ b∈S, a ≤ u ∧ v ≤ b ∧ clean S a b := by
  let R := SortedKnots.make S h₀ h₁
  obtain ⟨m,hm,hm'⟩ := exists_between hu
  let T := Finset.univ.filter (fun i : Fin (R.pieces+1) => m ≤ R.knot i)
  have he (i : Fin (R.pieces+1)) : i ∈ T ↔ m ≤ R.knot i := by simp [T]
  have hl : m ≤ R.knot (Fin.last R.pieces) := by rw [R.last]; exact m.property.2
  have hn : T.Nonempty := ⟨_,(he _).mpr hl⟩
  let j := T.min' hn
  have hj : m ≤ R.knot j := (he _).mp (Finset.min'_mem T hn)
  have hj0 : j ≠ 0 := by
    intro h; rw [h,R.first] at hj
    exact hm.not_ge (hj.trans u.property.1)
  have hv : j.val ≠ 0 := fun hh => hj0 (Fin.ext hh)
  let i : Fin R.pieces := ⟨j.val-1,by have := j.isLt; omega⟩
  have hJ : i.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
  have hI : i.castSucc<j := by change j.val-1<j.val; omega
  have hT : R.knot i.castSucc < m := by
    by_contra ht
    have hS : i.castSucc ∈ T := (he _).mpr (le_of_not_gt ht)
    exact (not_le_of_gt hI) (Finset.min'_le T _ hS)
  refine ⟨_,R.listed i.castSucc,_,R.listed i.succ,?_,?_,fun _ h => R.no_between i h⟩
  · exact le_of_not_gt fun h => hc _ (R.listed _) ⟨h,hT.trans hm'⟩
  · exact le_of_not_gt fun h => hc _ (R.listed _) ⟨hm.trans_le (hJ.symm ▸ hj),h⟩

namespace Spline
variable {Z : UnitInterval → Prop} {f g : UnitInterval → ℝ}

theorem const (a : ℝ) (h₀ : ¬ Z zeroT) (h₁ : ¬ Z oneT) : Spline Z (fun _ => a) := by
  refine ⟨continuous_const,{zeroT,oneT},by simp,by simp,?_,?_⟩
  · intro t h; simp at h; rcases h with rfl|rfl <;> assumption
  · intro _ _ _ _ _ _ _
    ring

theorem scalar (hf : Spline Z f) (a : ℝ) : Spline Z (fun t => a * f t) := by
  obtain ⟨hc,S,h₀,h₁,hZ,hL⟩ := hf
  refine ⟨continuous_const.mul hc,S,h₀,h₁,hZ,?_⟩
  intro u v hu h t ht ht'
  dsimp only
  rw [hL u v hu h t ht ht']
  ring

theorem add (hf : Spline Z f) (hg : Spline Z g) : Spline Z (fun t => f t + g t) := by
  obtain ⟨hc,S,h₀,h₁,hZ,hL⟩ := hf
  obtain ⟨hd,T,_,_,hZ',hL'⟩ := hg
  refine ⟨hc.add hd,S∪T,Finset.subset_union_left h₀,Finset.subset_union_left h₁,?_,?_⟩
  · intro t h; exact (Finset.mem_union.mp h).elim (hZ _) (hZ' _)
  · intro u v hu h t ht ht'
    dsimp only
    rw [hL u v hu (fun t ht => h _ (Finset.subset_union_left ht)) t ht ht',
      hL' u v hu (fun t ht => h _ (Finset.subset_union_right ht)) t ht ht']
    ring

theorem neg (hf : Spline Z f) : Spline Z (fun t => -f t) := by
  simpa only [neg_one_mul] using hf.scalar (-1)

theorem sub (hf : Spline Z f) (hg : Spline Z g) : Spline Z (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div (hf : Spline Z f) (a : ℝ) : Spline Z (fun t => f t / a) := by
  simpa only [div_eq_mul_inv,mul_comm (a⁻¹)] using hf.scalar a⁻¹

private theorem strict_root {u v : UnitInterval} (hf : Continuous f) (hu : u<v)
    (h : f u < 0 ∧ 0 < f v ∨ 0 < f u ∧ f v < 0) :
    ∃ t, u<t ∧ t<v ∧ f t=0 := by
  have H : (0:ℝ) ∈ f '' Set.Icc u v := by
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · exact intermediate_value_Icc hu.le hf.continuousOn ⟨h.le,h'.le⟩
    · exact intermediate_value_Icc' hu.le hf.continuousOn ⟨h'.le,h.le⟩
  obtain ⟨t,⟨h1,h2⟩,ht⟩ := H
  refine ⟨t,lt_of_le_of_ne h1 ?_,lt_of_le_of_ne h2 ?_,ht⟩
  · rintro rfl; rcases h with h|h <;> linarith
  · rintro rfl; rcases h with h|h <;> linarith

private theorem zeros (hf : Spline Z f) (hZf : ∀ t, Z t → f t ≠ 0) :
    ∃ S : Finset UnitInterval, zeroT ∈ S ∧ oneT ∈ S ∧
      (∀ t∈S, ¬ Z t) ∧ ∀ u v, u<v → clean S u v →
        LinearOn f u v ∧ (f u ≤ 0 ∧ f v ≤ 0 ∨ 0 ≤ f u ∧ 0 ≤ f v) := by
  obtain ⟨hc,S,h₀,h₁,hZ,hL⟩ := hf
  let pick (p : UnitInterval × UnitInterval) : UnitInterval :=
    if h : ∃ t, p.1 ≤ t ∧ t ≤ p.2 ∧ f t = 0 then Classical.choose h else zeroT
  let U := S ∪ ((S ×ˢ S).image pick)
  refine ⟨U,Finset.subset_union_left h₀,Finset.subset_union_left h₁,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · exact hZ _ h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    unfold pick
    split
    next hx => exact fun hz => hZf _ hz (Classical.choose_spec hx).2.2
    next => exact hZ _ h₀
  intro u v hu h
  have hold : clean S u v := fun t ht => h _ (Finset.subset_union_left ht)
  refine ⟨hL u v hu hold,?_⟩
  by_contra hn
  have hop : f u < 0 ∧ 0 < f v ∨ 0 < f u ∧ f v < 0 := by
    rcases lt_trichotomy (f u) 0 with h|h|h
    · exact .inl ⟨h,lt_of_not_ge (fun hv => hn (.inl ⟨h.le,hv⟩))⟩
    · exact (hn ((le_total (f v) 0).elim (fun hv => .inl ⟨h.le,hv⟩)
        (fun hv => .inr ⟨h.ge,hv⟩))).elim
    · exact .inr ⟨h,lt_of_not_ge (fun hv => hn (.inr ⟨h.le,hv⟩))⟩
  obtain ⟨t,ht,ht',hz⟩ := strict_root hc hu hop
  obtain ⟨a,ha,b,hb,hau,hvb,hab⟩ := covers h₀ h₁ hu hold
  have hab' := hau.trans_lt (hu.trans_le hvb)
  have hr : ∃ s, a ≤ s ∧ s ≤ b ∧ f s = 0 := ⟨t,hau.trans ht.le,ht'.le.trans hvb,hz⟩
  have hq : a ≤ pick (a,b) ∧ pick (a,b) ≤ b ∧ f (pick (a,b))=0 := by
    unfold pick
    rw [dite_eq_left hr]
    exact Classical.choose_spec hr
  have hL' := hL a b hab' hab
  have hnab : f a ≠ f b := by
    intro he
    have eq1 := hL' u hau (hu.le.trans hvb)
    have eq2 := hL' v (hau.trans hu.le) hvb
    rw [he] at eq1 eq2
    rcases hop with hop|hop <;> linarith
  have ht0 := hL' t (hau.trans ht.le) (ht'.le.trans hvb)
  have hp0 := hL' (pick (a,b)) hq.1 hq.2.1
  have hd : (b:ℝ)-a ≠ 0 := (sub_pos.mpr (show (a:ℝ)<b from hab')).ne'
  have hrate : rate a t b = rate a (pick (a,b)) b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hnab)
    linarith only [ht0,hp0,hz,hq.2.2]
  have htq : pick (a,b) = t := Subtype.ext (sub_left_inj.mp ((div_left_inj₀ hd).mp hrate.symm))
  exact h _ (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,htq⟩))) ⟨ht,ht'⟩

theorem posPart (hf : Spline Z f) (hZf : ∀ t, Z t → f t ≠ 0) :
    Spline Z (fun t => max (f t) 0) := by
  obtain ⟨S,h₀,h₁,hZ,hL⟩ := zeros hf hZf
  refine ⟨hf.1.max continuous_const,S,h₀,h₁,hZ,?_⟩
  intro u v hu h t h1 h2
  obtain ⟨hl,hh⟩ := hL u v hu h
  obtain ⟨hr,hr'⟩ := rate_bounds hu h1 h2
  dsimp only
  rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ht : f t ≤ 0 := by
      rw [hl t h1 h2]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') ha)
        (mul_nonpos_of_nonneg_of_nonpos hr hb)
    rw [max_eq_right ha,max_eq_right hb,max_eq_right ht]
    ring
  · have ht : 0 ≤ f t := by
      rw [hl t h1 h2]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr') ha) (mul_nonneg hr hb)
    rw [max_eq_left ha,max_eq_left hb,max_eq_left ht]
    exact hl t h1 h2

theorem max (hf : Spline Z f) (hg : Spline Z g) (hZf : ∀ t, Z t → f t ≠ g t) :
    Spline Z (fun t => max (f t) (g t)) := by
  have eq : (fun t => Max.max (f t) (g t)) = (fun t => Max.max (f t - g t) 0 + g t) := by
    funext t
    rw [← max_add_add_right,sub_add_cancel,zero_add]
  rw [eq]
  exact ((hf.sub hg).posPart (fun t ht => sub_ne_zero.mpr (hZf t ht))).add hg

theorem abs (hf : Spline Z f) (hZf : ∀ t, Z t → f t ≠ 0) :
    Spline Z (fun t => |f t|) := by
  have h := hf.max hf.neg (fun t ht hh => hZf t ht (by linarith))
  simpa only [abs_eq_max_neg] using h

end Spline
end
end Kuratowski.PL.Sew
