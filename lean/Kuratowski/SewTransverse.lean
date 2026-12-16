import Kuratowski.ArcRefine

/-! A finite set of intersections of open straight pieces is necessarily
transverse. In particular a PL map which is injective on the drawing and
does not put new knots at the old meetings preserves proper crossings. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section

def base (A : Arc) (i : Fin A.pieces) := A.point (A.knot i.castSucc)
def tip (A : Arc) (i : Fin A.pieces) := A.point (A.knot i.succ)
def pos (a v : Plane) (r : ℝ) : Plane := (a.1 + r*v.1,a.2 + r*v.2)

private theorem affine_eq (a b : Plane) (r : ℝ) :
    affine r a b = pos a (displacement a b) r := by
  apply Prod.ext <;> simp only [affine,pos,displacement] <;> ring

private theorem as_param {A : Arc} {i : Fin A.pieces} {X : Plane}
    (h : A.onOpenSegment i X) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ pos (base A i) (A.direction i) r = X := by
  obtain ⟨t,h₁,h₂,rfl⟩ := h
  have ht : (A.knot i.castSucc:ℝ)<t := h₁
  have hu : (t:ℝ)<A.knot i.succ := h₂
  have hd := sub_pos.mpr (ht.trans hu)
  exact ⟨_,div_pos (sub_pos.mpr ht) hd,(div_lt_one hd).mpr (sub_lt_sub_right hu _),
    (affine_eq _ _ _).symm.trans (A.segment_affine i t h₁.le h₂.le).symm⟩

private theorem param_inside (A : Arc) (i : Fin A.pieces) (r : ℝ)
    (hr : 0<r) (hu : r<1) :
    A.interiorContains (pos (base A i) (A.direction i) r) := by
  let a := A.knot i.castSucc
  let b := A.knot i.succ
  have hd : 0 < (b:ℝ)-a := sub_pos.mpr (A.ordered Fin.castSucc_lt_succ)
  let m := (a:ℝ)+r*(b.val-a.val)
  have hlo : (a:ℝ)<m := lt_add_of_pos_right _ (mul_pos hr hd)
  have hhi : m<(b:ℝ) := by
    have := mul_lt_mul_of_pos_right hu hd
    unfold m
    linarith
  let t : UnitInterval := ⟨m,le_trans a.property.1 hlo.le,le_trans hhi.le b.property.2⟩
  have he : ((t:ℝ)-a)/((b:ℝ)-a) = r := by
    apply (div_eq_iff hd.ne').mpr
    change m - _ = _
    exact add_sub_cancel_left _ _
  refine ⟨t,lt_of_le_of_lt (show zeroT ≤ a from a.property.1) hlo,
    lt_of_lt_of_le hhi (show b ≤ oneT from b.property.2),?_⟩
  rw [A.segment_affine i t hlo.le hhi.le]
  change affine (((t:ℝ)-a)/((b:ℝ)-a)) _ _ = _
  rw [he,affine_eq]
  rfl

private theorem direction_nonzero {A : Arc} {i : Fin A.pieces} {X : Plane}
    (h : A.onOpenSegment i X) : A.direction i ≠ (0,0) := by
  intro he
  obtain ⟨t,ha,hb,_⟩ := h
  have ha' := congrArg Prod.fst he
  have hb' := congrArg Prod.snd he
  simp only [Arc.direction,displacement,sub_eq_zero] at ha' hb'
  have hu : A.point t = A.point (A.knot i.castSucc) := by
    rw [A.segment_affine i t ha.le hb.le, Prod.ext ha' hb']
    apply Prod.ext <;> simp only [affine] <;> ring
  rcases A.simple _ _ hu with h|h|h
  · exact ha.ne' h
  · exact (lt_of_le_of_lt (show zeroT ≤ A.knot i.castSucc from (A.knot i.castSucc).property.1)
      ha).ne' h.1
  · exact (lt_of_lt_of_le hb (show A.knot i.succ ≤ oneT from (A.knot i.succ).property.2)).ne h.1

private theorem proportional {a b : Plane} (hb : b ≠ (0,0)) (h : det a b=0) :
    ∃ c : ℝ, a.1=c*b.1 ∧ a.2=c*b.2 := by
  unfold det at h
  by_cases h₁ : b.1=0
  · have h₂ : b.2 ≠ 0 := fun h₂ => hb (Prod.ext h₁ h₂)
    rw [h₁,mul_zero,sub_zero] at h
    exact ⟨a.2/b.2,by rw [h₁,mul_zero]; exact (mul_eq_zero.mp h).resolve_right h₂,
      (div_mul_cancel₀ _ h₂).symm⟩
  · refine ⟨a.1/b.1,(div_mul_cancel₀ _ h₁).symm,?_⟩
    field_simp
    linarith

private theorem infinite_meet {a b u v : Plane} {r s : ℝ}
    (hu : u ≠ (0,0)) (hv : v ≠ (0,0)) (he : pos a u r = pos b v s)
    (hr : 0<r) (hr' : r<1) (hs : 0<s) (hs' : s<1) (h : det u v=0) :
    {X | (∃ i : ℝ, 0 < i ∧ i<1 ∧ pos a u i=X) ∧
         (∃ j : ℝ, 0 < j ∧ j<1 ∧ pos b v j=X)}.Infinite := by
  obtain ⟨c,hc,hc'⟩ := proportional hv h
  let d := min (1-r) (min s (1-s) / (|c|+1))
  have hg : 0 < |c|+1 := by linarith [abs_nonneg c]
  have hpos : 0 < d := lt_min (sub_pos.mpr hr') (div_pos (lt_min hs (sub_pos.mpr hs')) hg)
  let g (t : ℝ) := pos a u (r+t)
  have hi : Function.Injective g := by
    intro x y heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    simp only [g,pos,add_right_inj] at h₁ h₂
    by_cases hx : u.1 = 0
    · have hy : u.2 ≠ 0 := fun hy => hu (Prod.ext hx hy)
      exact add_left_cancel (mul_right_cancel₀ hy h₂)
    · exact add_left_cancel (mul_right_cancel₀ hx h₁)
  apply (Set.Infinite.image hi.injOn (Set.Ioo_infinite hpos)).mono
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  obtain ⟨hl,hh⟩ := lt_min_iff.mp ht'
  have hmul := (lt_div_iff₀ hg).mp hh
  have haux : |t*c| < min s (1-s) := by
    rw [abs_mul,abs_of_pos ht]
    linarith
  obtain ⟨hlo,hhi⟩ := abs_lt.mp haux
  have hmin := min_le_left s (1-s)
  have hmax := min_le_right s (1-s)
  refine ⟨⟨r+t,by linarith,by linarith,rfl⟩,⟨s+t*c,by linarith,by linarith,?_⟩⟩
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  unfold g
  simp only [pos,hc,hc'] at hx hy ⊢
  apply Prod.ext <;> simp only <;> linarith

theorem transverse {A B : Arc} {i : Fin A.pieces} {j : Fin B.pieces} {X : Plane}
    (ha : A.onOpenSegment i X) (hb : B.onOpenSegment j X)
    (P : Finset Plane) (hp : ∀ Y, A.interiorContains Y → B.interiorContains Y → Y ∈ P) :
    det (A.direction i) (B.direction j) ≠ 0 := by
  intro h
  obtain ⟨r,hr,hr',he⟩ := as_param ha
  obtain ⟨s,hs,hs',hf⟩ := as_param hb
  obtain ⟨Y,⟨⟨r',h₁,h₂,rfl⟩,⟨s',h₃,h₄,hY⟩⟩,hn⟩ :=
    (infinite_meet (direction_nonzero ha) (direction_nonzero hb) (he.trans hf.symm)
      hr hr' hs hs' h).exists_notMem_finset P
  exact hn (hp _ (param_inside A i r' h₁ h₂) (hY ▸ param_inside B j s' h₃ h₄))

#print axioms transverse
end
end Kuratowski.PL.Sew

