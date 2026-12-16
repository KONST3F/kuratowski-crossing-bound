import Kuratowski.ArcRefine
import Kuratowski.Polygon

/-! A fresh, one-sided wedge at an arbitrary point of a finite drawing.
Its slope is steeper than every nonvertical segment. Crucially its radius
also avoids displaced segments: controlling slopes alone does not suffice.
The wedge includes the outer and sloping sides but excludes its apex. -/
namespace Kuratowski.PL.Loop
open Classical
noncomputable section

def Wedge (c : Plane) (M r : ℝ) (p : Plane) : Prop :=
  0 < p.1-c.1 ∧ p.1-c.1 ≤ r ∧ M*(p.1-c.1) ≤ p.2-c.2 ∧ p.2-c.2 ≤ (M+1)*(p.1-c.1)

def slope (p q : Plane) : ℝ := (q.2-p.2)/(q.1-p.1)

theorem one_line (c p q : Plane) (M : ℝ) (hm : slope p q < M) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ¬ Wedge c M r (affine t p q) := by
  by_cases hv : q.1=p.1
  · have vert (t : ℝ) : (affine t p q).1=p.1 := by simp only [affine,hv]; ring
    by_cases h : 0 < p.1-c.1
    · refine ⟨(p.1-c.1)/2,by linarith,fun t ht => ?_⟩
      have hh := ht.2.1
      rw [vert] at hh
      linarith
    · refine ⟨1,by norm_num,fun t ht => h ?_⟩
      simpa only [vert] using ht.1
  let m := slope p q
  let b := p.2-c.2-m*(p.1-c.1)
  have he : m*(q.1-p.1) = q.2-p.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hv)
  have line (t : ℝ) : (affine t p q).2-c.2 = m*((affine t p q).1-c.1) + b := by
    dsimp only [affine,b]
    calc
      _ = p.2-c.2 + t*(q.2-p.2) := by ring
      _ = _ := by rw [← he]; ring
  change m < M at hm
  by_cases hb : 0 < b
  · have hd : 0 < M+2-m := by linarith
    refine ⟨b/(M+2-m),div_pos hb hd,fun t ht => ?_⟩
    have hh := (le_div_iff₀ hd).mp ht.2.1
    have hx := ht.1
    have hy := ht.2.2.2
    rw [line] at hy
    linarith
  · refine ⟨1,by norm_num,fun t ht => ?_⟩
    have hh := mul_lt_mul_of_pos_right hm ht.1
    have hy := ht.2.2.1
    rw [line] at hy
    linarith

theorem finite_lines {ι : Type} [Fintype ι] (c : Plane) (p q : ι → Plane) :
    ∃ M r : ℝ, 0 < r ∧ ∀ i : ι, ∀ t : ℝ, ¬ Wedge c M r (affine t (p i) (q i)) := by
  let S := insert (0:ℝ) (Finset.univ.image (fun i => slope (p i) (q i)))
  have hs : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let M := S.max' hs+1
  have hm (i : ι) : slope (p i) (q i) < M :=
    (Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))).trans_lt (lt_add_one _)
  have ex (i : ι) := one_line c (p i) (q i) M (hm i)
  choose r hr hh using ex
  let L := insert (1:ℝ) (Finset.univ.image r)
  have hl : L.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨M,L.min' hl,?_,fun i t ht => hh i t ⟨ht.1,ht.2.1.trans ?_,ht.2.2⟩⟩
  · have hpos : ∀ a ∈ L, 0 < a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · norm_num
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact hr j
    exact hpos _ (Finset.min'_mem _ _)
  · exact Finset.min'_le L _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

variable {V E : Type} [Fintype V] {G : Graph V E} {F : Finset E}

theorem fresh (C : CurveSystem G F) (c : Plane) :
    ∃ M r : ℝ, 0 < r ∧ (∀ v, ¬ Wedge c M r (C.place v)) ∧
      ∀ e t, ¬ Wedge c M r ((C.arc e).point t) := by
  let I := V ⊕ Σ e : F, Fin (C.arc e).pieces
  let p : I → Plane := Sum.elim C.place
    (fun s => (C.arc s.1).point ((C.arc s.1).knot s.2.castSucc))
  let q : I → Plane := Sum.elim C.place
    (fun s => (C.arc s.1).point ((C.arc s.1).knot s.2.succ))
  obtain ⟨M,r,hr,hh⟩ := finite_lines c p q
  refine ⟨M,r,hr,fun v => ?_,fun e t => ?_⟩
  · have h := hh (Sum.inl v) 0
    change ¬ Wedge c M r (affine 0 (C.place v) (C.place v)) at h
    simpa [affine] using h
  · obtain ⟨i,hl,hu⟩ := (C.arc e).knot_cover t
    rw [(C.arc e).segment_affine i t hl hu]
    exact hh (Sum.inr ⟨e,i⟩) _

#print axioms fresh
end
end Kuratowski.PL.Loop
