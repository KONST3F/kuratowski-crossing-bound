import Kuratowski.MarkedRanks
import Kuratowski.CommonContour

/-! Intervals in a marked contour. We explicitly split the root's
carrier at the root and put the lower half last. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def tier (i : k.Edge) (t x : On P.D) :=
  if site P.D x = .inr i ∧ x.val < t.val then 15 else P.M.radial i (site P.D x)
def score (i : k.Edge) (t x : On P.D) :=
  cat (P.tier i t x) (run (fun z : V => z) (P.M.azimuth i (site P.D x)) x.val)

variable {i : k.Edge} {t x y u v : On P.D}

theorem tier_of_upper (i : k.Edge) (hx : t.val < x.val) :
    P.tier i t x = P.M.radial i (site P.D x) := ite_eq_right (fun h => lt_asymm hx h.2)

theorem tier_bounds (i : k.Edge) (t x : On P.D) : P.tier i t x ≤ 15 := by
  rw [tier]
  split
  · exact le_rfl
  · exact (P.M.radial_data _ _).2.le

theorem tier_zero (i : k.Edge) (t x : On P.D) :
    P.tier i t x = 0 ↔ site P.D x = .inr i ∧ t.val ≤ x.val := by
  rw [tier]; split
  next h => simp [not_le_of_gt h.2]
  next h =>
    rw [(P.M.radial_data _ _).1]
    exact ⟨fun a => ⟨a,not_lt.mp fun b => h ⟨a,b⟩⟩,And.left⟩

theorem tier_fifteen (i : k.Edge) (t x : On P.D) :
    P.tier i t x = 15 ↔ site P.D x = .inr i ∧ x.val < t.val := by
  rw [tier]; split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (P.M.radial_data _ _).2.ne h

theorem tier_site (h : P.tier i t x = P.tier i t y) : site P.D x = site P.D y := by
  by_cases hx : P.tier i t x = 15
  · exact ((P.tier_fifteen _ _ _).mp hx).1.trans
      ((P.tier_fifteen _ _ _).mp (h.symm.trans hx)).1.symm
  have hn := mt (P.tier_fifteen _ _ _).mpr hx
  have hm := mt (P.tier_fifteen _ _ _).mpr (show P.tier i t y ≠ 15 from h ▸ hx)
  rw [tier,ite_eq_right hn,tier,ite_eq_right hm] at h
  exact P.M.radial_inj i h

theorem score_inj (i : k.Edge) (t : On P.D) : Function.Injective (P.score i t) := by
  intro x y he
  obtain ⟨h,hh⟩ := Seats.eq.mp he
  rw [P.tier_site h] at hh
  exact Subtype.ext ((rank_eq (fun z : V => z) _).mp hh)

theorem score_tiers (h : P.score i t x ≤ P.score i t y) : P.tier i t x ≤ P.tier i t y :=
  (noLater.mp h).elim le_of_lt (fun d => le_of_eq d.1)

theorem score_dir (h : P.score i t x < P.score i t y) (e : P.tier i t x = P.tier i t y) :
    if P.M.azimuth i (site P.D x) then x.val < y.val else y.val < x.val := by
  have he := ((before.mp h).resolve_left (not_lt.mpr e.ge)).2
  rw [← P.tier_site e] at he
  exact (Seats.compare (fun z : V => z) _).mp he

theorem score_dir_le (h : P.score i t x ≤ P.score i t y) (e : P.tier i t x = P.tier i t y) :
    if P.M.azimuth i (site P.D x) then x.val ≤ y.val else y.val ≤ x.val := by
  rcases h.eq_or_lt with he|hl
  · rw [P.score_inj i t he]; split <;> exact le_rfl
  · have hh := P.score_dir hl e
    split at hh
    · rename_i h; rw [ite_eq_left h]; exact hh.le
    · rename_i h; rw [ite_eq_right h]; exact hh.le

theorem not_skipped (ht : site P.D t = .inr i)
    (hx : t.val < x.val) (hu : t.val < u.val)
    (hxv : P.score i t x ≤ P.score i t v) (hvu : P.score i t v < P.score i t u) :
    Pass.NotSkipped P.D t x v u := by
  have a := P.score_tiers hxv
  have b := P.score_tiers hvu.le
  have init : site P.D t = site P.D v → P.tier i t v = 0 := by
    intro he
    have low := he.symm.trans ht
    have hn : ¬v.val < t.val := by
      intro h
      rw [(P.tier_fifteen _ _ _).mpr ⟨low,h⟩,P.tier_of_upper _ hu] at b
      exact not_lt.mpr b (P.M.radial_data _ _).2
    exact (P.tier_zero _ _ _).mpr ⟨low,not_lt.mp hn⟩
  have iv : P.tier i t v = 0 → site P.D x = site P.D t ∧ x.val ≤ v.val := by
    intro h
    have he : P.tier i t x = P.tier i t v := a.antisymm (h ▸ Nat.zero_le _)
    have hxr := ((P.tier_zero _ _ _).mp (he.trans h)).1
    refine ⟨hxr.trans ht.symm,?_⟩
    simpa [hxr,Mode.azimuth] using P.score_dir_le hxv he
  refine ⟨fun h => (hxv.trans_lt hvu).ne (by rw [h]),fun h => hvu.ne (by rw [h]),?_,?_,?_⟩
  · intro h
    have hi := iv (init h)
    exact ⟨hx.trans_le hi.2,hi⟩
  · intro h
    have e := (P.tier_zero i t u).mpr ⟨h.symm.trans ht,hu.le⟩
    have he : P.tier i t v = P.tier i t u := b.antisymm (e ▸ Nat.zero_le _)
    have hvr := ((P.tier_zero _ _ _).mp (he.trans e)).1
    refine ⟨hvr.trans ht.symm,?_⟩
    simpa [hvr,Mode.azimuth] using P.score_dir hvu he
  · intro j hx' hu'
    have hxu : P.tier i t x = P.tier i t u := by rw [P.tier_of_upper _ hx,P.tier_of_upper _ hu,hx',hu']
    have hvx := a.antisymm (b.trans hxu.ge)
    have hv := hvx.symm.trans hxu
    have hs := P.tier_site hvx
    have h1 := P.score_dir_le hxv hvx
    have h2 := P.score_dir hvu hv
    rw [← hs] at h2
    refine ⟨hs.symm,?_⟩
    split at h1
    · rename_i h; rw [ite_eq_left h] at h2; exact .inl ⟨h1,h2.le⟩
    · rename_i h; rw [ite_eq_right h] at h2; exact .inr ⟨h2.le,h1⟩

#print axioms not_skipped
end
end Kuratowski.OnePart.Plan
