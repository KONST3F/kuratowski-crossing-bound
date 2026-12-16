import Kuratowski.LaneRoutes

/-! Side-sector coordinates on an oriented prototype face.
Every elementary side has three successive regions. In the forward
direction they are marks, strip, corner. In the reverse direction
they are strip, marks, corner. The corner is always the terminal
vertex of the traversed side in the orientation of the face. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter FiniteRoutes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 10000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
variable (M : Mode k)

abbrev Landing := Site k ⊕ (M.Segment × Bool)

def spot (r : ℕ) : M.Landing → ℕ
  | .inl (.inl v) =>
    3 * (((M.chambers[r]?).getD []).rotate 1).idxOf (vertexCode k v) + 2
  | .inl (.inr i) =>
    3 * (M.here r).idxOf (M.half (.inl i) (M.markSide i)) + (M.markSide i).toNat
  | .inr (s,b) =>
    3 * (M.here r).idxOf (M.half s b) + (!b).toNat

def readUp (i : k.Edge) : Bool := M.markSide i == M.reversed i

def home (r : ℕ) : Site k → Prop
  | .inl v => vertexCode k v ∈ (M.chambers[r]?).getD []
  | .inr i => r = M.markFace i

def finish (s t : Site k) := (M.route s t).getLast?.getD 0

def reaches (s t : Site k) :=
  M.home (M.finish s t) t ∧ (M.route s t).head? = some (M.start s) ∧
  (M.route s t).getLast? = some (M.finish s t)

theorem at_start : ∀ s t, M.valid s t → M.home (M.start s) s := by
  rintro (a|a) (b|b) <;> revert a b <;> cases M <;>
    simp only [valid,home] <;> decide +kernel

theorem at_end : ∀ s t, M.valid s t → M.reaches s t := by
  rintro (a|a) (b|b) <;> revert a b <;> cases M <;>
    simp only [valid,reaches,home] <;> decide +kernel

theorem label_side : ∀ s : M.Segment, ∀ b,
    (M.here (M.roomId s b)).idxOf (M.half s b) < (M.here (M.roomId s b)).length := by
  intro s b
  exact List.idxOf_lt_length_iff.mpr (M.side_in s b)

def arrival (s t : Site k) (p : Route) (r : ℕ) (b : Bool) : M.Landing :=
  match Lanes.neighbour p r b with
  | none => .inl (if b then t else s)
  | some v => .inr (M.gate r v)

def habitat (r : ℕ) : M.Landing → Prop
  | .inl x => M.home r x
  | .inr (e,b) => M.roomId e b = r

theorem oriented : ∀ s t, M.valid s t →
    ∀ r ∈ M.route s t, ∀ b, Lanes.neighbour (M.route s t) r b = none →
      r = if b then M.finish s t else M.start s := by
  rintro (a|a) (b|b) <;> revert a b <;> cases M <;>
    simp only [valid] <;> decide +kernel

#print axioms at_end
#print axioms oriented
end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
def stump (r : P.Thread) (b : Bool) : On P.D := if b then P.target r else P.source r

def spotAt (i : ℕ) (r : P.Thread) (b : Bool) :=
  P.M.arrival (P.fromSite r) (P.toSite r) (P.route r) i b

theorem on_spot {i : ℕ} {r : P.Thread} (h : i ∈ P.route r) (b : Bool) :
    P.M.habitat i (P.spotAt i r b) := by
  rw [spotAt,Mode.arrival]
  cases he : Lanes.neighbour (P.route r) i b with
  | none =>
    have eq := P.M.oriented _ _ (P.valid r) i h b he
    rewrite [eq]
    cases b
    · exact P.M.at_start _ _ (P.valid r)
    · exact (P.M.at_end _ _ (P.valid r)).1
  | some _ =>
    exact (P.M.gate_ok (P.itinerary r h he).1).1

def chairs : P.MouthSlot → ℕ
  | .inl C => P.M.start (site P.D (P.a C).label)
  | .inr (.inl e) => P.M.start (site P.D (P.lo e))
  | .inr (.inr (.inl t)) => P.M.finish (P.fromSite t) (P.toSite t)
  | .inr (.inr (.inr ⟨C,_⟩)) => P.M.start (site P.D (P.a C).label)

theorem out_exists (C : P.Com) : Nonempty (P.Out C) := by
  have large := three_labels P.D F C P.conn
  have h : ∃ x ∈ footLabels P.D F C, x ≠ (P.a C).label.val := by
    by_contra! h
    have le : (footLabels P.D F C).card ≤ 1 := Finset.card_le_one.mpr
      (fun x hx y hy => (h x hx).trans (h y hy).symm)
    omega
  obtain ⟨x,hx,hn⟩ := h
  obtain ⟨f,rfl⟩ := (mem_footLabels P.D F C x).mp hx
  exact ⟨⟨⟨f,fun he => hn (by rw [he])⟩,hn⟩⟩

theorem home_depart (C : P.Com) :
    P.M.home (P.M.start (site P.D (P.a C).label)) (site P.D (P.a C).label) := by
  obtain ⟨l⟩ := P.out_exists C
  exact P.M.at_start _ _ (P.valid (.inl ⟨C,l⟩))

theorem seat_ok (s : P.MouthSlot) : P.legalSocket s (P.chairs s) := by
  change P.M.home (P.chairs s) (site P.D (P.atSite s))
  rcases s with C|e|t|⟨C,_⟩
  · exact P.home_depart C
  · exact P.M.at_start _ _ (P.valid (.inr e))
  · exact (P.M.at_end _ _ (P.valid t)).1
  · exact P.home_depart C

#print axioms seat_ok
end Plan
end
end Kuratowski.OnePart
