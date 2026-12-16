import WitnessTie
import Kuratowski.MarkedInterval

/-! A strict marked-sector comparison implies even meeting parity.
The two arcs can return to the root carrier on opposite sides, or end
on two different marks of one foreign carrier. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable {t x y : On P.D} {i : k.Edge}


private theorem tie_absent (h : site P.D x ≠ site P.D y) : P.tie x y = false :=
  ite_eq_right h

private theorem tie_asc (hx : site P.D x = .inr i) (hy : site P.D y = .inr i)
    (h : x.val < y.val) : P.tie x y = P.M.readUp i := by
  cases hu : P.M.readUp i <;> simp [tie,lamp,hx,hy,hu,h,h.not_gt]

private theorem tie_des (hx : site P.D x = .inr i) (hy : site P.D y = .inr i)
    (h : y.val < x.val) : P.tie x y = !P.M.readUp i := by
  cases hu : P.M.readUp i <;> simp [tie,lamp,hx,hy,hu,h,h.not_gt]

private theorem foreign_band (t : On P.D) (h : site P.D x ≠ .inr i) :
    P.tier i t x = P.M.radial i (site P.D x) ∧ 0 < P.tier i t x ∧ P.tier i t x < 15 := by
  have htier : P.tier i t x = P.M.radial i (site P.D x) :=
    ite_eq_right (fun g => h g.1)
  exact ⟨htier,Nat.pos_of_ne_zero (fun g => h (((P.tier_zero _ _ _).mp g).1)),
    htier.symm ▸ (P.M.radial_data _ _).2⟩

private theorem home_tie (ht : site P.D t = .inr i)
    (hx : t ≠ x) (hy : t ≠ y) (hlt : P.score i t x < P.score i t y)
    (ex : site P.D x = .inr i) (ey : site P.D y = .inr i) :
    P.M.free i (site P.D x) (site P.D y) (P.tie t y) (P.tie x t) (P.tie x y) := by
  have h := P.score_tiers hlt.le
  have same (he : P.tier i t x = P.tier i t y) : x.val < y.val := by
    simpa [ex,Mode.azimuth] using P.score_dir hlt he
  rw [ex,ey]
  rcases lt_or_gt_of_ne (show t.val ≠ x.val from fun he => hx (Subtype.ext he)) with xt|xt <;>
    rcases lt_or_gt_of_ne (show t.val ≠ y.val from fun he => hy (Subtype.ext he)) with yt|yt
  · have hxy := same (((P.tier_zero _ _ _).mpr ⟨ex,xt.le⟩).trans
      ((P.tier_zero _ _ _).mpr ⟨ey,yt.le⟩).symm)
    rw [P.tie_asc ht ey yt,P.tie_des ex ht xt,P.tie_asc ex ey hxy]
    exact (P.M.local_order i).1
  · rw [P.tie_des ht ey yt,P.tie_des ex ht xt,P.tie_des ex ey (yt.trans xt)]
    exact (P.M.local_order i).2.1
  · rw [(P.tier_fifteen _ _ _).mpr ⟨ex,xt⟩,(P.tier_zero _ _ _).mpr ⟨ey,yt.le⟩] at h
    contradiction
  · have hxy := same (((P.tier_fifteen _ _ _).mpr ⟨ex,xt⟩).trans
      ((P.tier_fifteen _ _ _).mpr ⟨ey,yt⟩).symm)
    rw [P.tie_des ht ey yt,P.tie_asc ex ht xt,P.tie_asc ex ey hxy]
    exact (P.M.local_order i).2.2

private theorem foreign_equal (hlt : P.score i t x < P.score i t y)
    (ex : site P.D x ≠ .inr i) (ey : site P.D y ≠ .inr i)
    (e : site P.D x = site P.D y) :
    P.M.free i (site P.D x) (site P.D y) false false (P.tie x y) := by
  have hxy : P.tier i t x = P.tier i t y := by
    rw [(P.foreign_band t ex).1,(P.foreign_band t ey).1,e]
  have h := P.score_dir hlt hxy
  cases hs : site P.D x with
  | inl a =>
    have u := lives P.D x
    have v := lives P.D y
    rw [hs] at u
    rw [← e,hs] at v
    have he : x = y := Subtype.ext (Eq.trans (Eq.symm u) v)
    exact (hlt.ne (by rw [he])).elim
  | inr j =>
    have hy := e.symm.trans hs
    have hij : i ≠ j := fun d => ex (by rw [hs,d])
    have tieEq : P.tie x y = P.M.readUp i := by
      cases hi : P.M.readUp i <;> cases hj : P.M.readUp j <;>
        simp only [hs,Mode.azimuth,hi,hj] at h <;> simp at h <;>
        first | rw [P.tie_asc hs hy h,hj] | rw [P.tie_des hs hy h,hj]; rfl
    rw [hy,tieEq]
    exact P.M.foreign_tie i j hij

theorem score_free (ht : site P.D t = .inr i) (hx : t ≠ x) (hy : t ≠ y)
    (hlt : P.score i t x < P.score i t y) :
    P.M.free i (site P.D x) (site P.D y) (P.tie t y) (P.tie x t) (P.tie x y) := by
  have h := P.score_tiers hlt.le
  by_cases ex : site P.D x = .inr i
  · by_cases ey : site P.D y = .inr i
    · exact P.home_tie ht hx hy hlt ex ey
    have tx : t.val < x.val := by
      have hn : ¬x.val < t.val := by
        intro h'
        rw [(P.tier_fifteen _ _ _).mpr ⟨ex,h'⟩] at h
        exact not_lt_of_ge h (P.foreign_band t ey).2.2
      exact lt_of_le_of_ne (le_of_not_gt hn) (fun d => hx (Subtype.ext d))
    rw [P.tie_absent (fun d => ey (d.symm.trans ht)),P.tie_des ex ht tx,
      P.tie_absent (fun d => ey (d.symm.trans ex)),ex]
    exact P.M.after_start i _ ey
  have fy := P.foreign_band t ex
  rw [P.tie_absent (fun d => ex (d.trans ht))]
  by_cases ey : site P.D y = .inr i
  · have yt : y.val < t.val := by
      by_contra! h'
      rw [(P.tier_zero _ _ _).mpr ⟨ey,h'⟩] at h
      exact not_lt_of_ge h fy.2.1
    rw [P.tie_des ht ey yt,P.tie_absent (fun d => ex (d.trans ey)),ey]
    exact P.M.before_start i _ ex
  rw [P.tie_absent (fun d => ey (d.symm.trans ht))]
  by_cases e : site P.D x = site P.D y
  · exact P.foreign_equal hlt ex ey e
  rw [P.tie_absent e]
  have lt := lt_of_le_of_ne h (fun he => e (P.tier_site he))
  rw [fy.1,(P.foreign_band t ey).1] at lt
  exact P.M.foreign_order _ _ _ (fy.1 ▸ fy.2.1) lt

#print axioms score_free
end
end Kuratowski.OnePart.Plan

