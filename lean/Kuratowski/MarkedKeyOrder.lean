import Kuratowski.MarkedReturns
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)

variable {P} {U : P.Seating} {r s : P.Thread} {b c : Bool} {i : k.Edge}

def Seating.bead (U : P.Seating) (r : P.Thread) (b : Bool) (s : P.Thread) (c : Bool) :=
  [P.person r b,P.person s c].Sublist U.order ∨
    (b=false ∧ c=false ∧ P.deck r=P.deck s ∧ P.portRank r<P.portRank s)

omit [Fintype E] in
theorem Seating.bead_total (U : P.Seating) (d : r ≠ s) (b c : Bool) :
    U.bead r b s c ∨ U.bead s c r b := by
  by_cases h : P.person r b=P.person s c
  · have eq : b=false ∧ c=false ∧ P.deck r=P.deck s := by
      cases b <;> cases c
      · exact ⟨rfl,rfl,h⟩
      · rcases r with ⟨C,l⟩|e <;> simp [person,deck] at h
      · rcases s with ⟨C,l⟩|e <;> simp [person,deck] at h
      · exact (d (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).elim
    rcases lt_or_gt_of_ne (show P.portRank r ≠ P.portRank s from
      fun t => d (P.portRank_injective eq.2.2 t)) with hl|hl
    · exact .inl (.inr ⟨eq.1,eq.2.1,eq.2.2,hl⟩)
    · exact .inr (.inr ⟨eq.2.1,eq.1,eq.2.2.symm,hl⟩)
  · exact (pair (U.full _) (U.full _) h).imp Or.inl Or.inl

omit [Fintype E] in
theorem Seating.bead.positions (h : U.bead r b s c) :
    [P.person r b,P.person s c].Sublist U.order ∨ P.person r b=P.person s c := by
  rcases h with h | ⟨rfl,rfl,h,_⟩
  · exact .inl h
  · exact .inr h

def Seating.through (U : P.Seating) (i : k.Edge) (r : P.Thread) (b : Bool) (s : P.Thread) (c : Bool) :=
  if P.M.readUp i then U.bead s c r b else U.bead r b s c

omit [Fintype E] in
theorem Seating.through_total (U : P.Seating) (i : k.Edge) (d : r≠s) (b c : Bool) :
    U.through i r b s c ∨ U.through i s c r b := by
  unfold through; split
  · exact U.bead_total d.symm c b
  · exact U.bead_total d b c

variable {α : Type} [DecidableEq α] {A : P.Address α}

omit [Fintype E] in
theorem Address.Sketch.bead_lt (sk : A.Sketch U)
    (e : P.stump r b=P.stump s c) (h : U.bead r b s c) (q : ℕ)
    (hr : A.tag (.inl (r,b))∈A.words q) (hs : A.tag (.inl (s,c))∈A.words q) :
    A.rank q (.inl (r,b)) < A.rank q (.inl (s,c)) := by
  rcases h with h|⟨rfl,rfl,h,d⟩
  · exact sk.mouth q _ _ _ _ hr hs e h
  · exact sk.inner q _ _ hr hs h d

omit [Fintype E] in
theorem Address.Sketch.through_slot (sk : A.Sketch U)
    (e : P.stump r b=P.stump s c) (h : U.through i r b s c) (q : ℕ)
    (hr : A.tag (.inl (r,b))∈A.words q) (hs : A.tag (.inl (s,c))∈A.words q) :
    (!P.M.readUp i) = true ↔ A.rank q (.inl (r,b)) < A.rank q (.inl (s,c)) := by
  unfold Seating.through at h
  cases hu : P.M.readUp i <;> rw [hu] at h
  · exact iff_of_true rfl (sk.bead_lt e h q hr hs)
  · exact iff_of_false Bool.false_ne_true (sk.bead_lt e.symm h q hs hr).not_gt

theorem through_score (e : P.stump r b=P.stump s c) (hm : site P.D (P.stump r b)=.inr i)
    (h : P.sorted.through i r b s c) :
    P.score i (P.stump r b) (P.aim r b) ≤ P.score i (P.stump r b) (P.aim s c) := by
  by_contra! hgt
  unfold Seating.through at h
  cases hu : P.M.readUp i <;> rw [hu] at h
  · have g := P.face_le (Seating.bead.positions (show P.sorted.bead r b s c from h))
    rw [← e,faceRank,faceRank] at g
    simp only [hm,hu,Bool.not_false] at g
    exact (not_lt_of_ge g) (before.mpr (.inl (run_lt hgt)))
  · have g := P.face_le (Seating.bead.positions (show P.sorted.bead s c r b from h))
    rw [← e,faceRank,faceRank] at g
    simp only [hm,hu,Bool.not_true] at g
    exact (not_lt_of_ge g) (before.mpr (.inl (run_lt hgt)))

theorem through_le (e : P.stump r b=P.stump s c) (hm : site P.D (P.stump r b)=.inr i)
    (h : P.sorted.through i r b s c) :
    P.score i (P.stump r b) (P.aim r b) ≤ P.score i (P.stump r b) (P.stump s (!c)) := by
  have hs := P.aim_le s c (e ▸ hm)
  rw [← e] at hs
  exact (through_score e hm h).trans hs

#print axioms through_le
end
end Kuratowski.OnePart.Plan
