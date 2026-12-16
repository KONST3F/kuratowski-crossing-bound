import Kuratowski.LaneRoutes
import CorridorParity

/-! A padded strip has one potential track per thread. Unused tracks
remain blank. Terminal and track names are fixed in the face words;
a permutation changes only which thread reads which track. -/
namespace Kuratowski.OnePart.Plan
open Classical CorridorOrder RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev width := Nat.card P.Thread
abbrev strips := Nat.card P.M.Segment
abbrev Lanes := LaneState P.strips P.width
abbrev Tag := P.Thread × Bool ⊕ P.M.Segment × Bool × Fin P.width

def threadEquiv : P.Thread ≃ Fin P.width :=
  letI : Fintype P.Thread := Fintype.ofInjective
    (fun t => (⟨P.edge t, P.edge_active t⟩ : F)) (fun _ _ h => P.edge_inj (congrArg Subtype.val h))
  Finite.equivFin _

def segmentEquiv : P.M.Segment ≃ Fin P.strips := Finite.equivFin _

def line (st : P.Lanes) (i : P.M.Segment) (t : P.Thread) : Fin P.width :=
  st.lane (P.segmentEquiv i) (P.threadEquiv t)

theorem line_injective (st : P.Lanes) (i : P.M.Segment) : Function.Injective (P.line st i) := by
  intro t u h
  exact P.threadEquiv.injective (st.lane_injective _ _ _ h)

def key (st : P.Lanes) (r : ℕ) (t : P.Thread) (b : Bool) : P.Tag :=
  match neighbour (P.route t) r b with
  | none => .inl (t,b)
  | some s =>
    let g := P.M.gate r s
    .inr (g.1,g.2,P.line st g.1 t)

theorem key_injective (st : P.Lanes) {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : P.key st r t b = P.key st r u c) : t = u ∧ b = c := by
  unfold key at h
  cases et : neighbour (P.route t) r b <;> cases eu : neighbour (P.route u) r c <;>
    simp only [et,eu,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at h
  · exact h
  · rename_i s v
    have left := P.itinerary t ht et
    have right := P.itinerary u hu eu
    have he : s = v := by
      calc
        s = P.M.roomId (P.M.gate r s).1 (!(P.M.gate r s).2) := (P.M.gate_ok left.1).2.symm
        _ = P.M.roomId (P.M.gate r v).1 (!(P.M.gate r v).2) := by rw [h.1,h.2.1]
        _ = v := (P.M.gate_ok right.1).2
    subst v
    have htu := P.line_injective st _ h.2.2
    subst u
    exact ⟨rfl,by cases b <;> cases c <;> first | rfl | exact (left.2 eu).elim⟩

structure Address (α : Type) where
  words : ℕ → List α
  tag : P.Tag ↪ α
  nodup : ∀ r, (words r).Nodup
  fixed : ∀ t r b, r ∈ P.route t → neighbour (P.route t) r b = none →
    tag (.inl (t,b)) ∈ words r
  tracks : ∀ i b j, tag (.inr (i,b,j)) ∈ words (P.M.roomId i b)

namespace Address
variable {P} {α : Type} [DecidableEq α] (A : P.Address α)

def slot (st : P.Lanes) (r : ℕ) (t : P.Thread) (b : Bool) : ℕ :=
  (A.words r).idxOf (A.tag (P.key st r t b))

omit [DecidableEq α] in
theorem placed (st : P.Lanes) {r : ℕ} {t : P.Thread} (hr : r ∈ P.route t) (b : Bool) :
    A.tag (P.key st r t b) ∈ A.words r := by
  unfold key
  cases ht : neighbour (P.route t) r b with
  | none => exact A.fixed t r b hr ht
  | some s =>
    have h := (P.M.gate_ok (P.itinerary t hr ht).1).1
    have H := A.tracks (P.M.gate r s).1 (P.M.gate r s).2 (P.line st (P.M.gate r s).1 t)
    rw [h] at H
    exact H

theorem slot_lt (st : P.Lanes) {r : ℕ} {t : P.Thread} (hr : r ∈ P.route t) (b : Bool) :
    A.slot st r t b < (A.words r).length :=
  List.idxOf_lt_length_iff.mpr (A.placed st hr b)

theorem slot_injective (st : P.Lanes) {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : A.slot st r t b = A.slot st r u c) : t = u ∧ b = c := by
  apply P.key_injective st ht hu
  apply A.tag.injective
  exact (List.getElem_idxOf (A.slot_lt st ht b)).symm.trans
    ((congrArg (A.words r).get (Fin.ext h)).trans (List.getElem_idxOf (A.slot_lt st hu c)))

def Alt (st : P.Lanes) (r : ℕ) (t u : P.Thread) : Prop :=
  r ∈ P.route t ∧ r ∈ P.route u ∧
  alternate (A.slot st r t false) (A.slot st r t true)
    (A.slot st r u false) (A.slot st r u true)

def SplitClear : Prop :=
  ∀ (st : P.Lanes) (t u : P.Thread), t ≠ u →
    (splitU (P.route t) (P.route u) = true → ¬ A.Alt st 5 t u) ∧
    (splitV (P.route t) (P.route u) = true → ¬ A.Alt st 7 t u)

def Good (st : P.Lanes) : Prop :=
  ∀ (t u : P.Thread), t ≠ u → ∀ r s, A.Alt st r t u → A.Alt st s t u → r = s

#print axioms placed
#print axioms slot_injective
end Address
end
end Kuratowski.OnePart.Plan
