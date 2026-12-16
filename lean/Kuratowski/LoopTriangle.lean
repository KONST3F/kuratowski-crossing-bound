import Kuratowski.LoopWedge

/-! A three-segment simple polygonal loop, contained in the prescribed
fresh wedge except at its two equal endpoints. -/
namespace Kuratowski.PL.Loop
open Classical
noncomputable section

def encode (c : Plane) (M r u v : ℝ) : Plane :=
  (c.1+u*r,c.2+(M*u+v)*r)

theorem encode_eq {c : Plane} {M r u v u' v' : ℝ} (hr : 0 < r)
    (h : encode c M r u v = encode c M r u' v') : u = u' ∧ v = v' := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  have he := mul_right_cancel₀ hr.ne' (add_left_cancel hx)
  subst u'
  exact ⟨rfl,add_left_cancel (mul_right_cancel₀ hr.ne' (add_left_cancel hy))⟩

theorem encode_in {c : Plane} {M r u v : ℝ} (hr : 0 < r)
    (h1 : 0 < u) (h2 : u ≤ 1) (h3 : 0 ≤ v) (h4 : v ≤ u) :
    Wedge c M r (encode c M r u v) := by
  simp only [Wedge,encode,add_sub_cancel_left]
  refine ⟨mul_pos h1 hr,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h2 hr.le).trans_eq (one_mul r)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h3) hr.le
  · rw [← mul_assoc,add_mul M 1 u,one_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add_right h4 _) hr.le

def node (c : Plane) (M r : ℝ) : ℕ → Plane
  | 1 => encode c M r 1 0
  | 2 => encode c M r 1 1
  | _ => c

def Zone (s u v : ℝ) : Prop :=
  (0 ≤ s ∧ s ≤ 1 ∧ u = s ∧ v = 0) ∨
  (1 ≤ s ∧ s ≤ 2 ∧ u = 1 ∧ v = s-1) ∨
  (2 ≤ s ∧ s ≤ 3 ∧ u = 3-s ∧ v = 3-s)

theorem triangle_coordinates (c : Plane) (M r : ℝ) (t : UnitInterval) :
    ∃ u v, Zone (3*(t:ℝ)) u v ∧ Polygon.point 3 (node c M r) t = encode c M r u v := by
  obtain ⟨i,hl,hu⟩ := Polygon.exists_segment (n:=3) (by decide) t
  rw [Polygon.point_segment _ _ _ _ i.isLt hl hu]
  fin_cases i <;> norm_num at hl hu ⊢
  · refine ⟨3*t.val,0,Or.inl ⟨by linarith,by linarith,rfl,rfl⟩,?_⟩
    apply Prod.ext <;> simp only [node,affine,encode] <;> ring
  · refine ⟨1,3*t.val-1,Or.inr (Or.inl ⟨by linarith,by linarith,rfl,rfl⟩),?_⟩
    apply Prod.ext <;> simp only [node,affine,encode] <;> ring
  · refine ⟨3-3*t.val,3-3*t.val,Or.inr (Or.inr ⟨by linarith,by linarith,rfl,rfl⟩),?_⟩
    apply Prod.ext <;> simp only [node,affine,encode] <;> ring

theorem zone_unique {a b u v : ℝ} (ha : Zone a u v) (hb : Zone b u v) :
    a = b ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  rcases ha with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    rcases hb with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩
  all_goals first | (left; linarith) | (right; left; constructor <;> linarith) |
    (right; right; constructor <;> linarith)

theorem triangle_simple (c : Plane) (M r : ℝ) (hr : 0 < r) (a b : UnitInterval)
    (h : Polygon.point 3 (node c M r) a = Polygon.point 3 (node c M r) b) :
    a = b ∨ (a = zeroT ∧ b = oneT) ∨ (a = oneT ∧ b = zeroT) := by
  obtain ⟨u,v,ha,hA⟩ := triangle_coordinates c M r a
  obtain ⟨u',v',hb,hB⟩ := triangle_coordinates c M r b
  rw [hA,hB] at h
  obtain ⟨rfl,rfl⟩ := encode_eq hr h
  rcases zone_unique ha hb with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl (Subtype.ext (by linarith))
  · right; left
    constructor <;> apply Subtype.ext <;> simp only [zeroT,oneT] <;> linarith
  · right; right
    constructor <;> apply Subtype.ext <;> simp only [zeroT,oneT] <;> linarith

def triangle (c : Plane) (M r : ℝ) (hr : 0 < r) : Arc :=
  Polygon.arc (n:=3) (by decide) (node c M r) (triangle_simple c M r hr)

theorem triangle_first (c : Plane) (M r : ℝ) (hr : 0 < r) :
    (triangle c M r hr).point zeroT = c :=
  Polygon.point_first (n:=3) (by decide) (node c M r)

theorem triangle_last (c : Plane) (M r : ℝ) (hr : 0 < r) :
    (triangle c M r hr).point oneT = c :=
  Polygon.point_last (n:=3) (by decide) (node c M r)

theorem triangle_in {c : Plane} {M r : ℝ} {hr : 0 < r} {p : Plane}
    (h : (triangle c M r hr).interiorContains p) : Wedge c M r p := by
  obtain ⟨t,hl,hu,rfl⟩ := h
  change 0 < t.val at hl
  change t.val < 1 at hu
  obtain ⟨u,v,hz,hp⟩ := triangle_coordinates c M r t
  change Wedge c M r (Polygon.point 3 (node c M r) t)
  rw [hp]
  apply encode_in hr <;> rcases hz with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> linarith

#print axioms triangle_in
end
end Kuratowski.PL.Loop
