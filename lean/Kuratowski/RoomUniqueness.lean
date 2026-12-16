import Kuratowski.RoomTickets

namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V] [Fintype E]
variable {P : Plan G F k} (M : P.Mounted) (st : P.Lanes)

abbrev Crossing := Σ r : Fin M.B.fs.length, ↥(M.input st r).charges

def voucher (p : M.Crossing st) : Finset E :=
  {M.source st p.1 p.2.val.1,M.source st p.1 p.2.val.2}

omit [Fintype E] in
private theorem identify_pair {a b c d : E} (h : ({a,b} : Finset E) = {c,d}) (hne : a ≠ b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Finset E) := by rw [← h]; simp
  have hb : b ∈ ({c,d} : Finset E) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with h'|h'
  · exact (hne h'.symm).elim
  · exact Or.inl ⟨rfl,h'⟩
  · exact Or.inr ⟨rfl,h'⟩
  · exact (hne h'.symm).elim

theorem crossing_data {r : Fin M.B.fs.length} (p : ↥(M.input st r).charges) :
    p.val.1 < p.val.2 ∧ (M.input st r).alternates p.val.1 p.val.2 :=
  (Finset.mem_filter.mp p.property).2

/-- Injectivity across faces as well as within each face, at the
level of unordered *physical* edge pairs. -/
theorem voucher_inj (hg : M.address.Good st) : Function.Injective (M.voucher st) := by
  rintro ⟨r,p⟩ ⟨s,q⟩ h
  obtain ⟨hp,ha⟩ := M.crossing_data st p
  obtain ⟨hq,hb⟩ := M.crossing_data st q
  change ({M.source st r p.val.1,M.source st r p.val.2} : Finset E) =
    {M.source st s q.val.1,M.source st s q.val.2} at h
  rcases identify_pair h ((M.source_inj st r).ne hp.ne) with ⟨u,v⟩|⟨u,v⟩
  · have e := M.source_row st hg ha hb hp.ne u v
    subst s
    exact congrArg (Sigma.mk r)
      (Subtype.ext (Prod.ext (M.source_inj st r u) (M.source_inj st r v)))
  · have e := M.source_row st hg ha (M.flip_alt st s hb) hp.ne u v
    subst s
    rw [M.source_inj st r u,M.source_inj st r v] at hp
    exact (lt_asymm hp hq).elim

/-- Exact, not merely an inequality: turning a room bill into its
physical vouchers preserves all prices and multiplicities. -/
theorem sum_vouchers_eq (hW : M.W = P.windowPaint st) (w : E → ℕ) :
    ((List.finRange M.B.fs.length).map fun r =>
      (M.input st r).total (M.workrooms st hW).colour (PL.FragmentRecovery.Pieces.ticket F w)).sum =
    ∑ p : M.Crossing st, edgeMass w (M.voucher st p) := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), Fintype.sum_sigma]
  have uu : (List.finRange M.B.fs.length).toFinset = Finset.univ := by ext; simp
  rw [uu]
  refine Finset.sum_congr rfl ?_
  intro r _
  unfold Input.total
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl ?_
  intro p _
  change PL.FragmentRecovery.Pieces.ticket F w ((M.workrooms st hW).shade r p.val.1) *
    PL.FragmentRecovery.Pieces.ticket F w ((M.workrooms st hW).shade r p.val.2) =
    edgeMass w {M.source st r p.val.1,M.source st r p.val.2}
  rw [M.job_colour st hW,M.job_colour st hW,
    OnePartLedger.edgeMass_pair w ((M.source_inj st r).ne (M.crossing_data st p).1.ne)]
  rfl

#print axioms voucher_inj
#print axioms sum_vouchers_eq
end
end Kuratowski.OnePart.Plan.Mounted
