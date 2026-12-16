import Kuratowski.SewFrame

/-! Any designated vertex can be exposed on the boundary of a half-plane
without changing a single labelled crossing. The affine preparation puts
the drawing in a closed annulus with the vertex alone on the inner square.
The square inversion and a final linear turn then expose the vertex. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

def enlarge (s : ℝ) (p : Plane) : Plane := (1+s*p.1,1+s*p.2)

theorem enlarge_cont (s : ℝ) : Continuous (enlarge s) :=
  (continuous_const.add (continuous_fst.const_mul s)).prodMk
    (continuous_const.add (continuous_snd.const_mul s))

theorem enlarge_inj {s : ℝ} (hs : 0<s) : Function.Injective (enlarge s) := by
  intro p q eq
  have he := Prod.mk.inj eq
  exact Prod.ext (mul_left_cancel₀ hs.ne' (add_left_cancel he.1))
    (mul_left_cancel₀ hs.ne' (add_left_cancel he.2))

private theorem big_gap {p : Plane} {s : ℝ} (hs : 0<s) (h : 10<s*margin p) : Gap (enlarge s p) := by
  have h₀ : 10 < |s*p.1| := by
    rw [abs_mul,abs_of_pos hs]
    exact h.trans_le (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hs.le)
  have h₁ : 10 < |s*p.2| := by
    rw [abs_mul,abs_of_pos hs]
    exact h.trans_le (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hs.le)
  have h₂ : 10 < |s*(p.1+p.2)| := by
    rw [abs_mul,abs_of_pos hs]
    exact h.trans_le (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hs.le)
  have h₃ : 10 < |s*(p.1-p.2)| := by
    rw [abs_mul,abs_of_pos hs]
    exact h.trans_le (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hs.le)
  unfold enlarge
  constructor <;> dsimp only
  · rcases lt_abs.mp h₀ with h|h <;> linarith
  · rcases lt_abs.mp h₁ with h|h <;> linarith
  · rcases lt_abs.mp h₂ with h|h
    · exact lt_abs.mpr (.inl (by linarith))
    · exact lt_abs.mpr (.inr (by linarith))
  · rw [show (1+s*p.1)-(1+s*p.2)=s*(p.1-p.2) by ring]
    linarith

private theorem big_rad {s x : ℝ} (hs : 0<s) (h : 10<s*|x|) : 1 < |1+s*x| := by
  rw [←abs_of_pos hs,←abs_mul] at h
  rcases lt_abs.mp h with h|h
  · exact lt_abs.mpr (.inl (by linarith))
  · exact lt_abs.mpr (.inr (by linarith))

private theorem big_square {s : ℝ} {p : Plane} (hs : 0<s) (hn : p≠(0,0))
    (h : out p ∨ 10 < s*sq p) : 1<sq (enlarge s p) := by
  rcases h with (h|h|h)|h
  · exact (hn h).elim
  · exact lt_max_of_lt_left (lt_abs.mpr (.inl (lt_add_of_pos_right _ (mul_pos hs h))))
  · exact lt_max_of_lt_right (lt_abs.mpr (.inl (lt_add_of_pos_right _ (mul_pos hs h))))
  · unfold sq at h
    rcases le_total |p.1| |p.2| with h'|h'
    · rw [max_eq_right h'] at h; exact lt_max_of_lt_right (big_rad hs h)
    · rw [max_eq_left h'] at h; exact lt_max_of_lt_left (big_rad hs h)

private theorem choose_scale {I : Type} [Finite I] {d : ℝ} (hd : 0<d)
    (m : I → ℝ) (hm : ∀ i, 0<m i) :
    ∃ s : ℝ, 0<s ∧ 10<s*d ∧ ∀ i, 10<s*m i := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => 10/m i)).bddAbove
  let s := max M (10/d)+1
  have hh : 10/d<s := by unfold s; linarith [le_max_right M (10/d)]
  refine ⟨s,lt_trans (div_pos (by norm_num) hd) hh,(div_lt_iff₀ hd).mp hh,?_⟩
  intro i
  have hi : 10/m i ≤ M := hM ⟨i,rfl⟩
  exact (div_lt_iff₀ (hm i)).mp (by unfold s; linarith [le_max_left M (10/d)])

structure Frame (D : Drawing G F) (v : V) where
  map : Plane → Plane
  inj : Function.Injective map
  center : map (D.curves.place v)=(1,1)
  valid : ∀ e : F, Spline (guarded D e) (fun t => (map ((D.curves.arc e).point t)).1) ∧
    Spline (guarded D e) (fun t => (map ((D.curves.arc e).point t)).2)
  radius : ℝ
  wide : 1<radius
  upper : ∀ p∈carrier D, sq (map p)<radius
  inner : ∀ p∈carrier D, p≠D.curves.place v → 1<sq (map p)
  gap : ∀ k, Gap (map (D.event k).location)

theorem has_frame [Finite V] (D : Drawing G F) (v : V) : Nonempty (Frame D v) := by
  obtain ⟨c,hc,hg⟩ := frame_choice D v
  let a := D.curves.place v
  obtain ⟨d,hd,hd'⟩ := frame_distance D v c
  obtain ⟨s,hs,hsd,hsm⟩ := choose_scale hd (fun k => margin (fan a c (D.event k).location)) hg
  let T := enlarge s ∘ fan a c
  have hT : Continuous T := (enlarge_cont s).comp (fan_cont _ _)
  obtain ⟨M,hM⟩ := (compact_carrier D).bddAbove_image (sq_cont.comp hT).continuousOn
  let R := max M 1 + 1
  refine ⟨⟨T,(enlarge_inj hs).comp (fan_inj _ _),?_,?_,R,?_,?_,?_,
    fun i => big_gap hs (hsm i)⟩⟩
  · change enlarge s (fan a c a)=(1,1)
    rw [fan_center]; simp [enlarge]
  · intro e
    obtain ⟨hx,hy⟩ := guarded_spline D e
    have H (b : ℝ) := Spline.const b (no_guard_zero D e) (no_guard_one D e)
    have Ky := hy.sub (H a.2)
    have Kx := (hx.sub (H a.1)).add (Ky.scalar c)
    exact ⟨(H 1).add (Kx.scalar s),(H 1).add ((Ky.sub (Kx.scalar 2)).scalar s)⟩
  · unfold R; linarith [le_max_right M (1:ℝ)]
  · intro p hp
    have hh : sq (T p) ≤ M := hM ⟨p,hp,rfl⟩
    unfold R; linarith [le_max_left M (1:ℝ)]
  · intro p hp hn
    have hn' : fan a c p≠(0,0) := fun he => hn (fan_inj _ _ (he.trans (fan_center a c).symm))
    refine big_square hs hn' ?_
    exact (cone_or_away hc hp).imp_right fun hh =>
      hsd.trans_le (mul_le_mul_of_nonneg_left (hd' _ hh) hs.le)

def diagonal (R b : ℝ) (p : Plane) : Plane := (b*(2*R-p.1-p.2),p.1-p.2)

private theorem diagonal_inj {b : ℝ} (hb : b≠0) (R : ℝ) : Function.Injective (diagonal R b) := by
  intro p q eq
  have he := Prod.mk.inj eq
  have h₁ := mul_left_cancel₀ hb he.1
  have h₂ := he.2
  exact Prod.ext (by linarith) (by linarith)

namespace Frame
variable {D : Drawing G F} {v : V} (H : Frame D v)

theorem lower (p : Plane) (hp : p∈carrier D) : 1≤sq (H.map p) := by
  by_cases he : p=D.curves.place v
  · rw [he,H.center]; norm_num [sq]
  exact (H.inner p hp he).le

theorem clear (p : Plane) (hp : p∈carrier D) (hne : p≠D.curves.place v) :
    0 < 2*H.radius-(invert H.radius (H.map p)).1-(invert H.radius (H.map p)).2 := by
  have h : sq (invert H.radius (H.map p)) < H.radius := by
    rw [invert_radius H.wide (H.lower p hp) (H.upper p hp)]
    linarith [H.inner _ hp hne]
  have h₁ := (le_abs_self _).trans_lt ((le_max_left _ _).trans_lt h)
  have h₂ := (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt h)
  linarith

def expose (b : ℝ) (hb : b≠0) : ImageMap D where
  map p := diagonal H.radius b (invert H.radius (H.map p))
  inj := fun _ hp _ hq eq => H.inj (invert_inj H.wide (H.lower _ hp) (H.upper _ hp)
    (H.lower _ hq) (H.upper _ hq) (diagonal_inj hb _ eq))
  valid := by
    intro e
    obtain ⟨hx,hy⟩ := H.valid e
    have hg (t : UnitInterval) (ht : guarded D e t) :
        1<sq (H.map ((D.curves.arc e).point t)) ∧
        sq (H.map ((D.curves.arc e).point t))<H.radius ∧
        Gap (H.map ((D.curves.arc e).point t)) := by
      obtain ⟨k,hk⟩ := ht.2
      rw [←hk]
      exact ⟨H.inner _ (event_carrier D k) (event_not_vertex D k v),
        H.upper _ (event_carrier D k),H.gap k⟩
    obtain ⟨hx',hy'⟩ := invert_spline (p:=fun t => H.map ((D.curves.arc e).point t)) H.wide hx hy hg
    have hR := Spline.const (2*H.radius) (no_guard_zero D e) (no_guard_one D e)
    exact ⟨((hR.sub hx').sub hy').scalar b,hx'.sub hy'⟩

theorem expose_center (b : ℝ) (hb : b≠0) :
    (H.expose b hb).map (D.curves.place v)=(0,0) := by
  change diagonal _ b (invert _ (H.map (D.curves.place v)))=(0,0)
  rw [H.center,invert_corner H.wide]
  unfold diagonal
  ext <;> dsimp only <;> ring

end Frame

theorem expose_left [Finite V] (D : Drawing G F) (v : V) :
    ∃ M : ImageMap D, M.map (D.curves.place v)=(0,0) ∧
      ∀ p∈carrier D, p≠D.curves.place v → (M.map p).1<0 := by
  obtain ⟨H⟩ := has_frame D v
  refine ⟨H.expose (-1) (by norm_num),H.expose_center _ _,?_⟩
  intro p hp hne
  exact mul_neg_of_neg_of_pos (by norm_num) (H.clear p hp hne)

theorem expose_right [Finite V] (D : Drawing G F) (v : V) :
    ∃ M : ImageMap D, M.map (D.curves.place v)=(0,0) ∧
      ∀ p∈carrier D, p≠D.curves.place v → 0<(M.map p).1 := by
  obtain ⟨H⟩ := has_frame D v
  refine ⟨H.expose 1 one_ne_zero,H.expose_center _ _,?_⟩
  intro p hp hne
  exact mul_pos one_pos (H.clear p hp hne)

#print axioms has_frame
#print axioms expose_left
#print axioms expose_right
end
end Kuratowski.PL.Sew

