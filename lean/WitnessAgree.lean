import WitnessRegular

/-! The order checker only needs agreement on repeated marked carriers.
In particular its three ranks do not require any absolute numbering of
the original graph's vertices. -/
namespace Kuratowski.OnePart.Pass
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind}

theorem cmp_rev {U : Type} [LinearOrder U] (a b : U) :
    compare b a = (compare a b).swap := by
  rcases lt_trichotomy a b with h|h|h
  · rw [compare_lt_iff_lt.mpr h,compare_gt_iff_gt.mpr h]; rfl
  · subst b; rw [compare_eq_iff_eq.mpr rfl]; rfl
  · rw [compare_gt_iff_gt.mpr h,compare_lt_iff_lt.mpr h]; rfl

theorem rev_eq [LinearOrder V] {i j : ℕ} {u v : V}
    (h : compare i j = compare u v) : compare j i = compare v u := by
  rw [cmp_rev i j,cmp_rev u v,h]

theorem same_eq [LinearOrder V] (i : ℕ) (u : V) :
    compare i i = compare u u := by
  rw [compare_eq_iff_eq.mpr rfl,compare_eq_iff_eq.mpr rfl]

theorem agree_six [LinearOrder V] (X : Subdivision k.graph G)
    (a b c d : On X) (p : Fin 4 → ℕ)
    (h01 : compare (p 0) (p 1) = compare a.val b.val)
    (h02 : compare (p 0) (p 2) = compare a.val c.val)
    (h03 : compare (p 0) (p 3) = compare a.val d.val)
    (h12 : site X b = site X c → compare (p 1) (p 2) = compare b.val c.val)
    (h13 : site X b = site X d → compare (p 1) (p 3) = compare b.val d.val)
    (h23 : compare (p 2) (p 3) = compare c.val d.val) :
    Agree X (four a b c d) (fun i j => compare (p i) (p j)) := by
  intro i j e hi hj
  have he := hi.trans hj.symm
  fin_cases i <;> fin_cases j
  · exact same_eq _ _
  · exact h01
  · exact h02
  · exact h03
  · exact rev_eq h01
  · exact same_eq _ _
  · exact h12 he
  · exact h13 he
  · exact rev_eq h02
  · exact rev_eq (h12 he.symm)
  · exact same_eq _ _
  · exact h23
  · exact rev_eq h03
  · exact rev_eq (h13 he.symm)
  · exact rev_eq h23
  · exact same_eq _ _

structure Forward [LinearOrder V] (X : Subdivision k.graph G) (a b c d : On X) : Prop where
  ab : a.val < b.val
  ac : a.val < c.val
  cd : c.val < d.val
  bc : b.val ≠ c.val
  bd : b.val ≠ d.val

variable [LinearOrder V] {X : Subdivision k.graph G} {a b c d : On X}
theorem Forward.agree_inc (h : Forward X a b c d)
    (bc : site X b = site X c → b.val < c.val)
    (bd : site X b = site X d → b.val < d.val) :
    Agree X (four a b c d) inc :=
  agree_six X a b c d (fun i => i.val)
    (compare_lt_iff_lt.mpr h.ab).symm (compare_lt_iff_lt.mpr h.ac).symm
    (compare_lt_iff_lt.mpr (lt_trans h.ac h.cd)).symm
    (fun e => (compare_lt_iff_lt.mpr (bc e)).symm)
    (fun e => (compare_lt_iff_lt.mpr (bd e)).symm)
    (compare_lt_iff_lt.mpr h.cd).symm

theorem Forward.agree_mid (h : Forward X a b c d)
    (bc : c.val < b.val) (bd : b.val < d.val) :
    Agree X (four a b c d) mid :=
  agree_six X a b c d (four 0 2 1 3)
    (compare_lt_iff_lt.mpr h.ab).symm (compare_lt_iff_lt.mpr h.ac).symm
    (compare_lt_iff_lt.mpr (lt_trans h.ac h.cd)).symm
    (fun _ => (compare_gt_iff_gt.mpr bc).symm)
    (fun _ => (compare_lt_iff_lt.mpr bd).symm)
    (compare_lt_iff_lt.mpr h.cd).symm

theorem Forward.agree_far (h : Forward X a b c d)
    (bd : d.val < b.val) : Agree X (four a b c d) far :=
  agree_six X a b c d (four 0 3 1 2)
    (compare_lt_iff_lt.mpr h.ab).symm (compare_lt_iff_lt.mpr h.ac).symm
    (compare_lt_iff_lt.mpr (lt_trans h.ac h.cd)).symm
    (fun _ => (compare_gt_iff_gt.mpr (lt_trans h.cd bd)).symm)
    (fun _ => (compare_gt_iff_gt.mpr bd).symm)
    (compare_lt_iff_lt.mpr h.cd).symm

def Match (X : Subdivision k.graph G) (a b c d : On X) : Prop :=
  ∃ cmp, eligible (site X a) (site X b) (site X c) (site X d) cmp = true ∧
    Agree X (four a b c d) cmp

theorem Forward.regular (h : Forward X a b c d) {e f : k.Edge}
    (ha : site X a = .inr e) (hc : site X c = .inr f)
    (good : Regular e (site X b) f (site X d)) (test : Check e f) :
    Match X a b c d := by
  obtain ⟨hl,hm,hr⟩ := test (site X b) (site X d) good
  rw [← ha,← hc] at hl hm hr
  rcases lt_or_gt_of_ne h.bc with bc|cb
  · exact ⟨inc,hl,h.agree_inc (fun _ => bc) (fun _ => lt_trans bc h.cd)⟩
  rcases lt_or_gt_of_ne h.bd with bd|db
  · by_cases eq : site X b = site X c
    · exact ⟨mid,hm eq,h.agree_mid cb bd⟩
    · exact ⟨inc,hl,h.agree_inc (fun e => (eq e).elim) (fun _ => bd)⟩
  by_cases eq : site X b = site X c ∨ site X b = site X d
  · exact ⟨far,hr eq,h.agree_far db⟩
  · exact ⟨inc,hl,h.agree_inc (fun e => (eq (.inl e)).elim) (fun e => (eq (.inr e)).elim)⟩

end
end Kuratowski.OnePart.Pass
