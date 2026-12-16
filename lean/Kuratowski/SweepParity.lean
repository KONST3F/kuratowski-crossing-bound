import Kuratowski.PLDrawing
import Kuratowski.BinaryCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A parity obstruction for disjoint polygonal arcs. We order the endpoints
lexicographically. Only weak containment in an x-projection is used, so
vertical pieces and ties in the first coordinate require no perturbation. -/
namespace Kuratowski.PL.Sweep
open Classical
open scoped BigOperators
noncomputable section

abbrev Bit := ZMod 2

theorem twice (x : Bit) : x + x = 0 := TripodRank.add_self_char_two x

def Before (a b : Plane) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def ltBit (a b : Plane) : Bit := if Before a b then 1 else 0

theorem before_le {a b : Plane} (h : Before a b) : a.1 ≤ b.1 :=
  h.elim le_of_lt (fun e => le_of_eq e.1)

theorem before_not {a b : Plane} (h : Before a b) : ¬ Before b a := by
  intro k
  rcases h with h | ⟨h,h'⟩ <;> rcases k with k | ⟨k,k'⟩ <;> linarith

theorem before_total {a b : Plane} (h : a ≠ b) : Before a b ∨ Before b a := by
  rcases lt_trichotomy a.1 b.1 with h₁ | h₁ | h₁
  · exact Or.inl (Or.inl h₁)
  · rcases lt_trichotomy a.2 b.2 with h₂ | h₂ | h₂
    · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
    · exact (h (Prod.ext h₁ h₂)).elim
    · exact Or.inr (Or.inr ⟨h₁.symm,h₂⟩)
  · exact Or.inr (Or.inl h₁)

theorem ltBit_symm {a b : Plane} (h : a ≠ b) : ltBit a b + ltBit b a = 1 := by
  rcases before_total h with H|H <;> simp only [ltBit,ite_eq_left H,ite_eq_right (before_not H),zero_add,add_zero]

def spanBit (a b p : Plane) : Bit := ltBit a p + ltBit b p

def On (a b p : Plane) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = affine t a b

def Apart (a b c d : Plane) : Prop := ∀ p, On a b p → ¬ On c d p

def Above (a b c d : Plane) : Prop :=
  ∃ p q, On a b p ∧ On c d q ∧ p.1 = q.1 ∧ q.2 < p.2

def ray (a b q : Plane) : Bit :=
  if ∃ p, On a b p ∧ p.1 = q.1 ∧ q.2 < p.2 then spanBit a b q else 0

theorem on_left (a b : Plane) : On a b a :=
  ⟨0,le_rfl,zero_le_one,by simp [affine]⟩

theorem on_right (a b : Plane) : On a b b :=
  ⟨1,zero_le_one,le_rfl,by simp [affine]⟩

theorem on_swap {a b p : Plane} (h : On a b p) : On b a p := by
  obtain ⟨t,ht,ht',rfl⟩ := h
  exact ⟨1-t,by linarith,by linarith,by ext <;> simp only [affine] <;> ring⟩

theorem on_mix {a b p q : Plane} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : On a b p) (hq : On a b q) : On a b (affine t p q) := by
  obtain ⟨x,hx,hx',rfl⟩ := hp
  obtain ⟨y,hy,hy',rfl⟩ := hq
  refine ⟨(1-t)*x+t*y,add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_nonneg ht hy),?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx'),
               mul_nonneg ht (sub_nonneg.mpr hy')]
  · ext <;> simp only [affine] <;> ring

theorem on_projection {a b : Plane} {x : ℝ} (h₁ : a.1 ≤ x) (h₂ : x ≤ b.1) :
    ∃ p, On a b p ∧ p.1 = x := by
  rcases (h₁.trans h₂).eq_or_lt with h|h
  · exact ⟨a,on_left _ _,by linarith⟩
  have H := sub_pos.mpr h
  let t := (x-a.1)/(b.1-a.1)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) H.le
  have ht' : t ≤ 1 := (div_le_one H).mpr (by linarith)
  refine ⟨affine t a b,⟨t,ht,ht',rfl⟩,?_⟩
  have hh : t*(b.1-a.1)=x-a.1 := div_mul_cancel₀ _ H.ne'
  simp only [affine]
  linarith

theorem on_of_span {a b q : Plane} (h : spanBit a b q ≠ 0) :
    ∃ p, On a b p ∧ p.1=q.1 := by
  have right {x : Plane} (hx : ¬ Before x q) : q.1 ≤ x.1 :=
    le_of_not_gt (fun h' => hx (Or.inl h'))
  by_cases ha : Before a q
  · by_cases hb : Before b q
    · exact (h (by simp only [spanBit,ltBit,ite_eq_left ha,ite_eq_left hb,twice])).elim
    · exact on_projection (before_le ha) (right hb)
  · by_cases hb : Before b q
    · obtain ⟨p,hp,e⟩ := on_projection (before_le hb) (right ha)
      exact ⟨p,on_swap hp,e⟩
    · exact (h (by simp [spanBit,ltBit,ha,hb])).elim

theorem apart_symm {a b c d : Plane} (h : Apart a b c d) : Apart c d a b :=
  fun p hp hq => h p hq hp

/-- Two disjoint segments cannot reverse vertical order anywhere on their
common projection: interpolation of two competing orders gives a meeting. -/
theorem not_both {a b c d : Plane} (h : Apart a b c d) (u : Above a b c d) :
    ¬ Above c d a b := by
  obtain ⟨p,q,hp,hq,hx,hy⟩ := u
  rintro ⟨r,s,hr,hs,hx',hy'⟩
  let den := (p.2-q.2)+(r.2-s.2)
  have hd : 0 < den := add_pos (sub_pos.mpr hy) (sub_pos.mpr hy')
  let t := (p.2-q.2)/den
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right (sub_nonneg.mpr hy'.le))
  have hm : t * ((p.2-q.2)+(r.2-s.2)) = p.2-q.2 := div_mul_cancel₀ _ hd.ne'
  have he : affine t p s = affine t q r := by
    apply Prod.ext
    · simp only [affine,hx,hx']
    · simp only [affine]
      linarith
  exact h _ (on_mix ht ht' hp hs) (he.symm ▸ on_mix ht ht' hq hr)

theorem ray_zero {a b c d q : Plane} (h : ¬ Above a b c d) (hq : On c d q) :
    ray a b q = 0 := by
  unfold ray
  apply ite_eq_right
  rintro ⟨p,hp,hx,hy⟩
  exact h ⟨p,q,hp,hq,hx,hy⟩

theorem ray_span {a b c d q : Plane} (h : Apart a b c d) (h' : ¬ Above c d a b)
    (hq : On c d q) : ray a b q = spanBit a b q := by
  by_cases he : spanBit a b q = 0
  · simp [ray,he]
  obtain ⟨p,hp,hx⟩ := on_of_span he
  unfold ray
  apply ite_eq_left
  refine ⟨p,hp,hx,?_⟩
  rcases lt_trichotomy q.2 p.2 with g|g|g
  · exact g
  · exact (h p hp (by rwa [Prod.ext hx g.symm])).elim
  · exact (h' ⟨q,p,hq,hp,hx.symm,g⟩).elim

theorem spans_symmetric {a b c d : Plane} (h : Apart a b c d) :
    spanBit a b c + spanBit a b d = spanBit c d a + spanBit c d b := by
  have ne {p q : Plane} (hp : On a b p) (hq : On c d q) : p ≠ q :=
    fun e => h p hp (e.symm ▸ hq)
  have hac := ltBit_symm (ne (on_left a b) (on_left c d))
  have had := ltBit_symm (ne (on_left a b) (on_right c d))
  have hbc := ltBit_symm (ne (on_right a b) (on_left c d))
  have hbd := ltBit_symm (ne (on_right a b) (on_right c d))
  apply add_right_cancel (b := spanBit c d a + spanBit c d b)
  rw [twice]
  unfold spanBit
  calc
    _ = (ltBit a c + ltBit c a) + (ltBit a d + ltBit d a) +
        ((ltBit b c + ltBit c b) + (ltBit b d + ltBit d b)) := by abel
    _ = 0 := by rw [hac,had,hbc,hbd,twice]

theorem disjoint_segments_parity {a b c d : Plane} (h : Apart a b c d) :
    (ray a b c + ray a b d) + (ray c d a + ray c d b) =
    spanBit a b c + spanBit a b d := by
  by_cases ha : Above a b c d
  · have hh := not_both h ha
    rw [ray_span h hh (on_left _ _), ray_span h hh (on_right _ _),
        ray_zero hh (on_left _ _),ray_zero hh (on_right _ _),zero_add,add_zero]
  · rw [ray_zero ha (on_left _ _),ray_zero ha (on_right _ _),
        ray_span (apart_symm h) ha (on_left _ _),ray_span (apart_symm h) ha (on_right _ _),
        zero_add,zero_add,spans_symmetric h]

end
end Kuratowski.PL.Sweep
