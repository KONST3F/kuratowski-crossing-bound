import Kuratowski.Spokes
import Kuratowski.Polygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Geometric fold across a common polygonal chain. The fold is a homeomorphism,
fixes its chain, and is affine on each vertical slab. Integer parabolic
breakpoints supply the strict separation between open residual chords and
the reflected tree side. Combinatorial cell identification is separate. -/
namespace Kuratowski.PL.Fold
open Kuratowski.PL
noncomputable section

def reflect (γ : ℝ→ℝ) (p : Plane) : Plane := (p.1,2*γ p.1-p.2)

@[simp] theorem reflect_twice (γ : ℝ→ℝ) (p : Plane) : reflect γ (reflect γ p)=p := by
  apply Prod.ext
  · rfl
  · change 2*γ p.1-(2*γ p.1-p.2)=p.2
    ring

theorem reflect_injective (γ : ℝ→ℝ) : Function.Injective (reflect γ) :=
  fun _ _ h => by simpa only [reflect_twice] using congrArg (reflect γ) h

theorem continuous_reflect {γ : ℝ→ℝ} (h : Continuous γ) : Continuous (reflect γ) :=
  continuous_fst.prodMk ((continuous_const.mul (h.comp continuous_fst)).sub continuous_snd)

def homeomorph (γ : ℝ→ℝ) (h : Continuous γ) : Plane ≃ₜ Plane where
  toEquiv := ⟨reflect γ,reflect γ,reflect_twice γ,reflect_twice γ⟩
  continuous_toFun := continuous_reflect h
  continuous_invFun := continuous_reflect h

theorem reflect_fixed_iff (γ : ℝ→ℝ) (p : Plane) :
    reflect γ p=p ↔ p.2=γ p.1 := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    change 2*γ p.1-p.2=p.2 at he
    linarith only [he]
  · intro h
    apply Prod.ext
    · rfl
    · change 2*γ p.1-p.2=p.2
      linarith only [h]

theorem reflect_below_iff (γ : ℝ→ℝ) (p : Plane) :
    (reflect γ p).2  ≤  γ (reflect γ p).1 ↔ γ p.1  ≤  p.2 := by
  change 2*γ p.1-p.2  ≤  γ p.1 ↔ γ p.1  ≤  p.2
  constructor <;> intro H <;> linarith only [H]

theorem reflect_strict_below_iff (γ : ℝ→ℝ) (p : Plane) :
    (reflect γ p).2<γ (reflect γ p).1 ↔ γ p.1<p.2 := by
  change 2*γ p.1-p.2<γ p.1 ↔ γ p.1<p.2
  constructor <;> intro H <;> linarith only [H]

theorem reflect_affine {γ : ℝ→ℝ} {a b : Plane} {r : ℝ}
    (h : γ (affine r a b).1=(1-r)*γ a.1+r*γ b.1) :
    reflect γ (affine r a b)=affine r (reflect γ a) (reflect γ b) := by
  apply Prod.ext
  · rfl
  · change 2*γ (affine r a b).1-((1-r)*a.2+r*b.2) =
      (1-r)*(2*γ a.1-a.2)+r*(2*γ b.1-b.2)
    rw [h]
    ring

def chain (n : ℕ) (x : ℝ) : ℝ := Polygon.coord n (fun j => (j:ℝ)^2) (x/n)

theorem chain_continuous (n : ℕ) : Continuous (chain n) :=
  (Polygon.coord_continuous n _).comp (continuous_id.div_const _)

def chain_homeomorph (n : ℕ) : Plane ≃ₜ Plane := homeomorph (chain n) (chain_continuous n)

theorem chain_step {n i : ℕ} (hi : i<n) {x : ℝ} (hl : (i:ℝ)  ≤  x) (hh : x  ≤  i+1) :
    chain n x=(1-(x-i))*(i:ℝ)^2+(x-i)*((i:ℝ)+1)^2 := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt hi)
  have he : (n:ℝ)*(x/n)=x := by field_simp [hn]
  unfold chain
  rw [Polygon.coord_segment n i _ (x/n) hi (by rwa [he]) (by rwa [he]),he,Nat.cast_succ]

theorem chain_at {n i : ℕ} (hn : 0<n) (hi : i  ≤  n) : chain n (i:ℝ)=(i:ℝ)^2 := by
  by_cases h : i<n
  · rw [chain_step h le_rfl (by linarith)]
    simp
  · have e : i=n := le_antisymm hi (Nat.le_of_not_gt h)
    subst i
    have hh : n-1+1=n := by omega
    have hC : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast hh
    have hW : (n:ℝ)-((n-1:ℕ):ℝ)=1 := by linarith only [hC]
    rw [chain_step (i:=n-1) (by omega) (by exact_mod_cast Nat.sub_le n 1) (by rw [hC]),
      hC,hW]
    ring

theorem fixes_parabolic_port {n i : ℕ} (hn : 0<n) (hi : i  ≤  n) :
    reflect (chain n) (Spokes.parabola i)=Spokes.parabola i := by
  apply (reflect_fixed_iff _ _).mpr
  exact (chain_at hn hi).symm

/-- Each reflected routed segment is straight on any one common vertical
slab. A segment passing several slabs can be cut at their finitely many
shared vertical boundaries. -/
theorem reflect_single_slab {n i : ℕ} (hi : i<n) {a b : Plane} {r : ℝ}
    (hr : 0  ≤  r) (hr' : r  ≤  1) (ha : (i:ℝ)  ≤  a.1) (ha' : a.1  ≤  i+1)
    (hb : (i:ℝ)  ≤  b.1) (hb' : b.1  ≤  i+1) :
    reflect (chain n) (affine r a b)=affine r (reflect (chain n) a) (reflect (chain n) b) := by
  have H0 : (i:ℝ)  ≤  (affine r a b).1 := by
    have H := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ha)
    have H' := mul_nonneg hr (sub_nonneg.mpr hb)
    change (i:ℝ)  ≤  (1-r)*a.1+r*b.1
    linarith only [H,H']
  have H1 : (affine r a b).1  ≤  (i:ℝ)+1 := by
    have H := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ha')
    have H' := mul_nonneg hr (sub_nonneg.mpr hb')
    change (1-r)*a.1+r*b.1  ≤  (i:ℝ)+1
    linarith only [H,H']
  apply reflect_affine
  rw [chain_step hi H0 H1,chain_step hi ha ha',chain_step hi hb hb']
  simp only [affine]
  ring

def secant (a b x : ℝ) : ℝ := (a+b)*x-a*b

theorem chord_y (a b r : ℝ) :
    (affine r (Spokes.parabola a) (Spokes.parabola b)).2 =
      secant a b (affine r (Spokes.parabola a) (Spokes.parabola b)).1 := by
  unfold affine Spokes.parabola secant
  dsimp only
  ring

theorem index_slab {n : ℕ} (hn : 0<n) {x : ℝ} (hl : 0  ≤  x) (hh : x  ≤  n) :
    ∃ i : Fin n, (i.val:ℝ)  ≤  x ∧ x  ≤  i.val+1 := by
  have hd : (0:ℝ)<n := by exact_mod_cast hn
  let t : UnitInterval := ⟨x/n,div_nonneg hl hd.le,(div_le_one hd).mpr hh⟩
  have he : (n:ℝ)*(t:ℝ)=x := by
    change (n:ℝ)*(x/n)=x
    field_simp [hd.ne']
  obtain ⟨i,hi,hi'⟩ := Polygon.exists_segment hn t
  exact ⟨i,he ▸ hi,he ▸ hi'⟩

/-- Two real ports with at least one dummy breakpoint between them
have their entire open chord strictly above the polygonal chain. -/
theorem chain_strictly_below_secant {n a b : ℕ} (hgap : a+2  ≤  b) (hb : b  ≤  n) {x : ℝ}
    (hx : (a:ℝ)<x) (hx' : x<b) : chain n x<secant a b x := by
  have hn : 0<n := by omega
  have h0 : 0  ≤  x := (show (0:ℝ)  ≤  a by positivity).trans hx.le
  have hn' : x  ≤  n := hx'.le.trans (by exact_mod_cast hb)
  obtain ⟨i,hl,hh⟩ := index_slab hn h0 hn'
  have haI : a  ≤  i.val := by
    by_contra h
    have H : i.val+1  ≤  a := by omega
    have H' : (i.val:ℝ)+1  ≤  a := by exact_mod_cast H
    exact (not_lt_of_ge (hh.trans H')) hx
  have hiB : i.val+1  ≤  b := by
    by_contra h
    have H : b  ≤  i.val := by omega
    have H' : (b:ℝ)  ≤  i.val := by exact_mod_cast H
    exact (not_lt_of_ge (H'.trans hl)) hx'
  have hA : (a:ℝ)  ≤  i.val := by exact_mod_cast haI
  have hB : (i.val:ℝ)+1  ≤  b := by exact_mod_cast hiB
  have hEq : secant a b x-chain n x =
      (1-(x-i.val))*((i.val:ℝ)-a)*((b:ℝ)-(i.val:ℝ))+(x-i.val)*((i.val:ℝ)+1-a)*((b:ℝ)-((i.val:ℝ)+1)) := by
    rw [chain_step i.isLt hl hh]
    unfold secant
    ring
  have ng0 : 0  ≤  ((i.val:ℝ)-a)*((b:ℝ)-(i.val:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (by linarith only [hB]))
  have ng1 : 0  ≤  ((i.val:ℝ)+1-a)*((b:ℝ)-((i.val:ℝ)+1)) :=
    mul_nonneg (sub_nonneg.mpr (by linarith only [hA])) (sub_nonneg.mpr hB)
  have hPos : 0<secant a b x-chain n x := by
    rw [hEq, mul_assoc (1-(x-i.val)),mul_assoc (x-i.val)]
    by_cases h : (i.val:ℝ)=x
    · have hp : 0<((i.val:ℝ)-a)*((b:ℝ)-(i.val:ℝ)) := mul_pos
        (sub_pos.mpr (h.symm ▸ hx)) (sub_pos.mpr (h.symm ▸ hx'))
      simpa [← h] using hp
    · by_cases h' : x=(i.val:ℝ)+1
      · have hp : 0<((i.val:ℝ)+1-a)*((b:ℝ)-((i.val:ℝ)+1)) := mul_pos
          (sub_pos.mpr (h' ▸ hx)) (sub_pos.mpr (h' ▸ hx'))
        simpa [h'] using hp
      · have hleft : 0<x-i.val := sub_pos.mpr (lt_of_le_of_ne hl h)
        have hright : 0<1-(x-i.val) := by
          have HH := lt_of_le_of_ne hh h'
          linarith only [HH]
        by_cases H : a < i.val
        · have H' : (a:ℝ) < i.val := by exact_mod_cast H
          have hp : 0<((i.val:ℝ)-a)*((b:ℝ)-(i.val:ℝ)) :=
            mul_pos (sub_pos.mpr H') (sub_pos.mpr (by linarith only [hB]))
          exact add_pos_of_pos_of_nonneg (mul_pos hright hp) (mul_nonneg hleft.le ng1)
        · have hai : i.val=a := le_antisymm (Nat.le_of_not_gt H) haI
          have hB' : i.val+1<b := by omega
          have hB'' : (i.val:ℝ)+1<b := by exact_mod_cast hB'
          have hp : 0<((i.val:ℝ)+1-a)*((b:ℝ)-((i.val:ℝ)+1)) :=
            mul_pos (sub_pos.mpr (by linarith only [hA])) (sub_pos.mpr hB'')
          exact add_pos_of_nonneg_of_pos (mul_nonneg hright.le ng0) (mul_pos hleft hp)
  exact sub_pos.mp hPos

theorem residual_chord_above {n a b : ℕ} (hgap : a+2  ≤  b) (hb : b  ≤  n) {r : ℝ}
    (hr : 0<r) (hr' : r<1) :
    chain n (affine r (Spokes.parabola a) (Spokes.parabola b)).1 <
      (affine r (Spokes.parabola a) (Spokes.parabola b)).2 := by
  rw [chord_y]
  have hAB : (a:ℝ)<b := by exact_mod_cast (show a<b by omega)
  have h0 := mul_pos hr (sub_pos.mpr hAB)
  have h1 := mul_pos (sub_pos.mpr hr') (sub_pos.mpr hAB)
  apply chain_strictly_below_secant hgap hb
  · change (a:ℝ)<(1-r)*(a:ℝ)+r*(b:ℝ)
    linarith only [h0]
  · change (1-r)*(a:ℝ)+r*(b:ℝ)<(b:ℝ)
    linarith only [h1]

/-- Every residual open chord is disjoint from a reflected tree trace
originally on or above the common chain. -/
theorem residual_avoids_reflected_tree {n a b : ℕ} (hgap : a+2  ≤  b) (hb : b  ≤  n)
    {r : ℝ} (hr : 0<r) (hr' : r<1) {p : Plane} (hp : chain n p.1  ≤  p.2) :
    affine r (Spokes.parabola a) (Spokes.parabola b)≠reflect (chain n) p := by
  intro h
  have hd := residual_chord_above hgap hb hr hr'
  rw [h] at hd
  exact (not_lt_of_ge ((reflect_below_iff (chain n) p).mpr hp)) hd

end
end Kuratowski.PL.Fold

