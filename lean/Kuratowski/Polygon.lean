import Kuratowski.PLDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Explicit continuous parametrization for finite polygonal coordinates.
The simple-arc condition must be checked geometrically; it is not created
by the parametrization. -/
namespace Kuratowski.PL.Polygon
open Kuratowski.PL
open scoped BigOperators
noncomputable section

def clamp (t : ℝ) : ℝ := min 1 (max 0 t)

theorem clamp_of_ge (x : ℝ) (h : 1 ≤ x) : clamp x=1 :=
  min_eq_left (le_trans h (le_max_right _ _))

theorem clamp_of_le (x : ℝ) (h : x ≤ 0) : clamp x=0 := by
  rw [clamp,max_eq_left h,min_eq_right (by norm_num)]

theorem clamp_id (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) : clamp x=x := by
  rw [clamp,max_eq_right h,min_eq_right h']

theorem clamp_continuous : Continuous clamp :=
  continuous_const.min (continuous_const.max continuous_id)

def coord (n : ℕ) (f : ℕ→ℝ) (t : ℝ) : ℝ :=
  f 0 + ∑ j ∈ Finset.range n, clamp ((n:ℝ)*t-j)*(f (j+1)-f j)

theorem coord_continuous (n : ℕ) (f : ℕ→ℝ) : Continuous (coord n f) := by
  exact continuous_const.add (continuous_finsetSum
    (f:=fun (j : ℕ) (t : ℝ) => clamp ((n:ℝ)*t-j)*(f (j+1)-f j))
    (Finset.range n) (fun j _ =>
      (clamp_continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const))

private theorem telescopes (f : ℕ→ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range i, (f (j+1)-f j)) = f i-f 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem coord_segment (n i : ℕ) (f : ℕ→ℝ) (t : ℝ) (hin : i<n)
    (hlo : (i:ℝ) ≤ (n:ℝ)*t) (hhi : (n:ℝ)*t ≤ i+1) :
    coord n f t = (1-((n:ℝ)*t-i))*f i+((n:ℝ)*t-i)*f (i+1) := by
  let g (j : ℕ) : ℝ := clamp ((n:ℝ)*t-j)*(f (j+1)-f j)
  have he : (∑ j ∈ Finset.range n, g j) = ∑ j ∈ Finset.range (i+1), g j := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hin)
    intro j hj hn
    have hh : i+1 ≤ j := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    have hh' : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
    simp [g,clamp_of_le ((n:ℝ)*t-j) (by linarith only [hhi,hh'])]
  have he' : (∑ j ∈ Finset.range i,g j) = ∑ j ∈ Finset.range i,(f (j+1)-f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hJ : j+1 ≤ i := Finset.mem_range.mp hj
    have hJ' : (j:ℝ)+1 ≤ i := by exact_mod_cast hJ
    simp [g,clamp_of_ge ((n:ℝ)*t-j) (by linarith only [hJ',hlo])]
  change f 0+(∑ j ∈ Finset.range n,g j)=_
  rw [he,Finset.sum_range_succ,he',telescopes]
  dsimp only [g]
  rw [clamp_id ((n:ℝ)*t-i) (by linarith only [hlo]) (by linarith only [hhi])]
  ring

def point (n : ℕ) (f : ℕ→Plane) (t : UnitInterval) : Plane :=
  (coord n (fun j => (f j).1) t,coord n (fun j => (f j).2) t)

theorem point_continuous (n : ℕ) (f : ℕ→Plane) : Continuous (point n f) :=
  ((coord_continuous n (fun j => (f j).1)).comp continuous_subtype_val).prodMk
    ((coord_continuous n (fun j => (f j).2)).comp continuous_subtype_val)

theorem point_segment (n i : ℕ) (f : ℕ→Plane) (t : UnitInterval) (hin : i<n)
    (hlo : (i:ℝ) ≤ (n:ℝ)*(t:ℝ)) (hhi : (n:ℝ)*(t:ℝ) ≤ i+1) :
    point n f t=affine ((n:ℝ)*(t:ℝ)-i) (f i) (f (i+1)) :=
  Prod.ext (coord_segment n i _ t hin hlo hhi) (coord_segment n i _ t hin hlo hhi)

private theorem cover (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) (hx' : x ≤ n) :
    ∃ i : Fin n, (i.val:ℝ) ≤ x ∧ x ≤ i.val+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨0,hx,by simpa using hx'⟩
    · by_cases h : x ≤ n
      · obtain ⟨i,hi,hi'⟩ := ih (Nat.pos_of_ne_zero hz) h
        exact ⟨i.castSucc,hi,hi'⟩
      · exact ⟨Fin.last n,le_of_not_ge h,by simpa using hx'⟩

theorem exists_segment {n : ℕ} (hn : 0<n) (t : UnitInterval) :
    ∃ i : Fin n, (i.val:ℝ) ≤ (n:ℝ)*(t:ℝ) ∧ (n:ℝ)*(t:ℝ) ≤ i.val+1 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  exact cover _ (mul_nonneg hnR.le t.property.1) n hn
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hnR.le)

def knot (n : ℕ) (hn : 0<n) (i : Fin (n+1)) : UnitInterval :=
  ⟨(i.val:ℝ)/n,by
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨div_nonneg (by positivity) hp.le,(div_le_one hp).mpr hi⟩⟩

theorem knot_scale (n : ℕ) (hn : 0<n) (i : Fin (n+1)) : (n:ℝ)*(knot n hn i:ℝ)=i.val := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  change (n:ℝ)*((i.val:ℝ)/n)=i.val
  field_simp [hnR]

theorem knot_first (n : ℕ) (hn : 0<n) : knot n hn 0=zeroT := by
  apply Subtype.ext
  change (0:ℝ)/n=0
  exact zero_div _

theorem knot_last (n : ℕ) (hn : 0<n) : knot n hn (Fin.last n)=oneT := by
  apply Subtype.ext
  change (n:ℝ)/n=1
  exact div_self (by exact_mod_cast Nat.ne_of_gt hn)

theorem point_first {n : ℕ} (hn : 0<n) (f : ℕ→Plane) : point n f zeroT=f 0 := by
  have h := point_segment n 0 f zeroT hn (by norm_num [zeroT]) (by norm_num [zeroT])
  simpa [zeroT,affine] using h

theorem point_last {n : ℕ} (hn : 0<n) (f : ℕ→Plane) : point n f oneT=f n := by
  have hh : n-1+1=n := by omega
  have h0 : ((n-1:ℕ):ℝ)  ≤  n := by exact_mod_cast Nat.sub_le n 1
  have h1 : ((n-1:ℕ):ℝ)+1=n := by exact_mod_cast hh
  have h2 : (n:ℝ)-((n-1:ℕ):ℝ)=1 := by linarith only [h1]
  have h := point_segment n (n-1) f oneT (by omega)
    (by change ((n-1:ℕ):ℝ) ≤ (n:ℝ)*1; simpa only [mul_one] using h0) (by simp [oneT,h1])
  simpa [oneT,affine,hh,h2] using h

/-- Turns finite polygon data into the concrete drawing arc, provided
its only coincident points are the permitted two endpoints. -/
def arc {n : ℕ} (hn : 0<n) (f : ℕ→Plane)
    (simple : ∀ a b, point n f a=point n f b →
      a=b ∨ (a=zeroT ∧ b=oneT) ∨ (a=oneT ∧ b=zeroT)) : Arc where
  pieces := n
  positive := hn
  knot := knot n hn
  ordered := by
    intro i j hij
    change (i.val:ℝ)/n < (j.val:ℝ)/n
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hn)
  first := knot_first n hn
  last := knot_last n hn
  point := point n f
  continuous := point_continuous n f
  segment_affine := by
    intro i t h0 h1
    change (knot n hn i.castSucc:ℝ) ≤ (t:ℝ) at h0
    change (t:ℝ) ≤ (knot n hn i.succ:ℝ) at h1
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have lo := knot_scale n hn i.castSucc
    have hi := knot_scale n hn i.succ
    have H0 : (i.val:ℝ) ≤ (n:ℝ)*(t:ℝ) := lo ▸ mul_le_mul_of_nonneg_left h0 hnR.le
    have H1 : (n:ℝ)*(t:ℝ) ≤ i.val+1 := by
      have hh := mul_le_mul_of_nonneg_left h1 hnR.le
      rw [hi] at hh
      simpa only [Fin.val_succ,Nat.cast_succ] using hh
    have hE := point_segment n i.val f t i.isLt H0 H1
    have hfst := point_segment n i.val f (knot n hn i.castSucc) i.isLt
      (by rw [lo]; rfl) (by rw [lo]; simp)
    have hlst := point_segment n i.val f (knot n hn i.succ) i.isLt
      (by rw [hi]; simp) (by rw [hi]; simp)
    simp only [Fin.val_castSucc,Nat.cast_succ,Fin.val_succ,lo,hi] at hfst hlst
    have hEq : (((t:ℝ)-(knot n hn i.castSucc:ℝ))/
        ((knot n hn i.succ:ℝ)-(knot n hn i.castSucc:ℝ)))=(n:ℝ)*(t:ℝ)-i.val := by
      change (((t:ℝ)-(i.castSucc.val:ℝ)/n)/((i.succ.val:ℝ)/n-(i.castSucc.val:ℝ)/n))=_
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
      field_simp [ne_of_gt hnR]
      ring
    rw [hEq,hfst,hlst,hE]
    congr 1 <;> simp [affine]
  simple := simple

end
end Kuratowski.PL.Polygon

