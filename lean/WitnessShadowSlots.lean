import WitnessShadow

/-! Interpretation of the comparison checker inside an actual room. -/
namespace Kuratowski.OnePart
open Classical CoreBridges FiniteWitness Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Pass
theorem bits_refute (a b c d : ℕ) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (F : Bool → Bool → Bool)
    (ok : ∀ i j : Bool, F i j = true ↔ (if i then b else a) < (if j then d else c))
    (h : clearBits F = true) : ¬ alternate a b c d := by
  have hh (i j : Bool) : F i j = decide ((if i then b else a) < (if j then d else c)) :=
    Bool.eq_iff_iff.mpr ((ok i j).trans decide_eq_true_iff.symm)
  simp only [clearBits,hh,Bool.false_eq_true,ite_true,ite_false] at h
  unfold alternate inside
  by_cases a₁ : a < c <;> by_cases b₁ : b < c <;> by_cases a₂ : a < d <;>
    by_cases b₂ : b < d <;> simp [a₁,a₂,b₁,b₂] at h <;> omega
end Pass

namespace Plan
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
theorem fixed_lanes {r s : P.Thread} (ne : r ≠ s) (lane : Bool) :
    ∃ z : P.Lanes, ∀ i, P.line z i r < P.line z i s ↔ lane = true := by
  let e : P.Lanes := ⟨fun _ j => j, fun _ _ _ h => h⟩
  let o : P.Lanes := ⟨fun _ j => j.rev, fun _ _ _ h => Fin.rev_injective h⟩
  have he (i) : P.line e i r < P.line e i s ↔ P.threadEquiv r < P.threadEquiv s := Iff.rfl
  have ho (i) : P.line o i r < P.line o i s ↔ P.threadEquiv s < P.threadEquiv r :=
    Fin.rev_lt_rev
  rcases lt_or_gt_of_ne (P.threadEquiv.injective.ne ne) with h|h <;> cases lane
  · exact ⟨o,fun i => (ho i).trans (iff_of_false h.not_gt Bool.false_ne_true)⟩
  · exact ⟨e,fun i => (he i).trans (iff_of_true h rfl)⟩
  · exact ⟨e,fun i => (he i).trans (iff_of_false h.not_gt Bool.false_ne_true)⟩
  · exact ⟨o,fun i => (ho i).trans (iff_of_true h rfl)⟩

theorem terminal_spot {i : ℕ} {r : P.Thread} {b : Bool} {x : Site k}
    (h : P.spotAt i r b = .inl x) :
    neighbour (P.route r) i b = none ∧ site P.D (P.stump r b) = x := by
  unfold spotAt Mode.arrival at h
  cases e : neighbour (P.route r) i b with
  | none =>
    rw [e] at h
    exact ⟨rfl, by cases b <;> exact Sum.inl.inj h⟩
  | some _ => simp [e] at h

namespace Address.Sketch
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (sk : A.Sketch U) {z : P.Lanes} {i : ℕ} {r s : P.Thread} {b c : Bool}
include sk

theorem mark_lt (z : P.Lanes) {j : k.Edge} (hr : i ∈ P.route r) (hs : i ∈ P.route s)
    (hr' : P.spotAt i r b = .inl (.inr j)) (hs' : P.spotAt i s c = .inl (.inr j))
    (h : if P.M.readUp j then (P.stump r b).val < (P.stump s c).val
      else (P.stump s c).val < (P.stump r b).val) :
    A.slot z i r b < A.slot z i s c := by
  obtain ⟨nr,tr⟩ := terminal_spot hr'
  obtain ⟨ns,ts⟩ := terminal_spot hs'
  have h' := sk.marks i r b s c j (A.fixed r i b hr nr) (A.fixed s i c hs ns) tr ts h
  simp only [slot,key,nr,ns]
  exact h'

theorem shadow_iff {lane front : Bool}
    (hr : i ∈ P.route r) (hs : i ∈ P.route s)
    (d : r ≠ s) (hne : P.stump r b ≠ P.stump s c)
    (line : ∀ j, P.line z j r < P.line z j s ↔ lane = true)
    (hfront : (P.stump r b).val < (P.stump s c).val ↔ front = true) :
    P.M.shadow i (P.spotAt i r b) (P.spotAt i s c) lane front = true ↔
      A.slot z i r b < A.slot z i s c := by
  unfold Mode.shadow
  rcases lt_trichotomy (P.M.spot i (P.spotAt i r b)) (P.M.spot i (P.spotAt i s c))
    with h|h|h
  · rw [ite_eq_right h.ne,decide_eq_true_iff]
    exact iff_of_true h (sk.lt z hr hs h)
  · rw [ite_eq_left h]
    have eq := P.M.spot_inj (P.on_spot hr b) (P.on_spot hs c) h
    rcases hx : P.spotAt i r b with (x|j)|⟨j,a⟩
    · have h₁ := (terminal_spot hx).2
      have h₂ := (terminal_spot (eq.symm.trans hx)).2
      have l₁ := lives P.D (P.stump r b)
      have l₂ := lives P.D (P.stump s c)
      rw [h₁] at l₁
      rw [h₂] at l₂
      exact (hne (Subtype.ext (Eq.trans (Eq.symm l₁) l₂))).elim
    · have hy := eq.symm.trans hx
      have hne' : (P.stump r b).val ≠ (P.stump s c).val := fun e => hne (Subtype.ext e)
      have back : (P.stump s c).val < (P.stump r b).val ↔ front = false := by
        rw [← Bool.not_eq_true,hfront.symm,not_lt,le_iff_lt_or_eq]
        exact (or_iff_left hne'.symm).symm
      cases hu : P.M.readUp j <;> cases hf : front
      · exact iff_of_true (by simp [hu]) (sk.mark_lt z hr hs hx hy (by rw [hu]; exact back.mpr hf))
      · exact iff_of_false (by simp [hu])
          (sk.mark_lt z hs hr hy hx (by rw [hu]; exact hfront.mpr hf)).not_gt
      · exact iff_of_false (by simp [hu])
          (sk.mark_lt z hs hr hy hx (by rw [hu]; exact back.mpr hf)).not_gt
      · exact iff_of_true (by simp [hu]) (sk.mark_lt z hr hs hx hy (by rw [hu]; exact hfront.mpr hf))
    · have hy := eq.symm.trans hx
      have back : P.line z j s < P.line z j r ↔ lane = false := by
        rw [← Bool.not_eq_true,← line j,not_lt,le_iff_lt_or_eq]
        exact (or_iff_left (P.line_injective z j |>.ne d.symm)).symm
      cases a <;> cases hl : lane
      · exact iff_of_false (by simp)
          (sk.lane_lt z hs hr hy hx (back.mpr hl)).not_gt
      · exact iff_of_true (by simp) (sk.lane_lt z hr hs hx hy ((line j).mpr hl))
      · exact iff_of_true (by simp) (sk.lane_lt z hr hs hx hy (back.mpr hl))
      · exact iff_of_false (by simp)
          (sk.lane_lt z hs hr hy hx ((line j).mpr hl)).not_gt
  · rw [ite_eq_right h.ne.symm,decide_eq_true_iff]
    exact iff_of_false h.not_gt (sk.lt z hs hr h).not_gt

theorem shadow_refute {st : P.Lanes} (hg : A.Good st)
    (d : r ≠ s) (distinct : ∀ b c, P.stump r b ≠ P.stump s c)
    {bc bd lane : Bool}
    (order : ∀ b c : Bool, (P.stump r b).val < (P.stump s c).val ↔
      (if b then (if c then bd else bc) else true) = true)
    (h : P.M.still (P.fromSite r) (P.toSite r) (P.fromSite s) (P.toSite s) bc bd lane = true) :
    ∀ i, ¬ A.Alt st i r s := by
  obtain ⟨z,hz⟩ := fixed_lanes d lane
  apply sk.stacked.refute hg z d
  rintro i ⟨hr,hs,halt⟩
  have hh := List.all_eq_true.mp h i hr
  have hc : Pass.clearBits (P.M.sight (P.fromSite r) (P.toSite r) (P.fromSite s)
      (P.toSite s) bc bd lane i) = true := by
    change i ∈ P.M.route (P.fromSite s) (P.toSite s) at hs
    simpa only [List.contains_iff_mem.mpr hs,Bool.not_true,Bool.false_or] using hh
  have ne (b c : Bool) : A.slot z i r b ≠ A.slot z i s c :=
    fun e => d (A.slot_injective z hr hs e).1
  refine Pass.bits_refute _ _ _ _ (ne _ _) (ne _ _) (ne _ _) (ne _ _) _ ?_ hc halt
  intro u v
  have hh := sk.shadow_iff hr hs d (distinct u v) hz (order u v)
  cases u <;> cases v <;> exact hh

end Address.Sketch
end Plan
end
end Kuratowski.OnePart
