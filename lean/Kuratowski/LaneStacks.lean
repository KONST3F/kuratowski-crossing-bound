import Kuratowski.LaneMinimum

/-! The two conditions for parity are purely local statements about
boundary positions. Opposite mouths read the tracks in reverse order,
and no external port lies in the interior of a track interval. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : Kind}

namespace Lanes

def consistent (p : FiniteRoutes.Route) : Bool :=
  p.all fun r => [false,true].all fun b =>
    match neighbour p r b with
    | none => true
    | some s => p.contains s && neighbour p s (!b) == some r

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem consistent_all (M : Mode k) : M.catalogue.all consistent = true := by
  cases M <;> decide +kernel

end Lanes

namespace Plan
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem return_neighbour (t : P.Thread) {r s : ℕ} {b : Bool} (hr : r ∈ P.route t)
    (hs : neighbour (P.route t) r b = some s) :
    s ∈ P.route t ∧ neighbour (P.route t) s (!b) = some r := by
  have H := List.all_eq_true.mp (consistent_all P.M) (P.route t) (P.M.in_catalogue _ _)
  have H' := List.all_eq_true.mp (List.all_eq_true.mp H _ hr) b (by cases b <;> simp)
  simpa only [hs,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] using H'

def classOf : P.Tag → Option (P.M.Segment × Bool)
  | .inl _ => none
  | .inr (i,b,_) => some (i,b)

theorem class_ne (st : P.Lanes) {r s : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : neighbour (P.route t) r b = some s)
    (h' : neighbour (P.route u) r c ≠ some s) :
    P.classOf (P.key st r u c) ≠ some (P.M.gate r s) := by
  intro he
  unfold key at he
  cases hn : neighbour (P.route u) r c with
  | none => simp [hn,classOf] at he
  | some v =>
    have hv := (P.M.gate_ok (P.itinerary u hu hn).1).2
    have hs := (P.M.gate_ok (P.itinerary t ht h).1).2
    have eq : P.M.gate r v = P.M.gate r s := by
      simp only [hn,classOf,Option.some.injEq,Prod.mk.eta] at he
      exact he
    rw [eq,hs] at hv
    exact h' (hn.trans (congrArg some hv.symm))

namespace Address
variable {P} {α : Type} [DecidableEq α] (A : P.Address α)

def rank (r : ℕ) (x : P.Tag) : ℕ := (A.words r).idxOf (A.tag x)

def trackIdx (i : P.M.Segment) (b : Bool) (j : Fin P.width) : ℕ :=
  A.rank (P.M.roomId i b) (.inr (i,b,j))

structure Stacked : Prop where
  opposite : ∀ i j k, j ≠ k →
    (A.trackIdx i false j < A.trackIdx i false k ↔ A.trackIdx i true k < A.trackIdx i true j)
  separate : ∀ i b j j' x, P.classOf x ≠ some (i,b) → A.tag x ∈ A.words (P.M.roomId i b) →
    (A.trackIdx i b j < A.rank (P.M.roomId i b) x ↔
      A.trackIdx i b j' < A.rank (P.M.roomId i b) x)

theorem slot_track (st : P.Lanes) {r s : ℕ} {t : P.Thread} {b : Bool} (ht : r ∈ P.route t)
    (h : neighbour (P.route t) r b = some s) :
    A.slot st r t b = A.trackIdx (P.M.gate r s).1 (P.M.gate r s).2
      (P.line st (P.M.gate r s).1 t) := by
  simp only [slot,key,h,trackIdx,rank,(P.M.gate_ok (P.itinerary t ht h).1).1]

theorem unequal_tracks {i : P.M.Segment} {b : Bool} {j k : Fin P.width} (h : j ≠ k) :
    A.trackIdx i b j ≠ A.trackIdx i b k := by
  intro e
  have eq := A.tag.injective ((List.idxOf_inj (A.tracks i b j)).mp e)
  exact h (congrArg Prod.snd (congrArg Prod.snd (Sum.inr.inj eq)))

theorem unequal_slots (st st' : P.Lanes) {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : ∀ s, neighbour (P.route t) r b = some s → neighbour (P.route u) r c ≠ some s)
    (htu : t ≠ u) : A.slot st r t b ≠ A.slot st' r u c := by
  intro he
  have eq := A.tag.injective ((List.idxOf_inj (A.placed st ht b)).mp he)
  cases en : neighbour (P.route t) r b with
  | none =>
    unfold key at eq
    cases em : neighbour (P.route u) r c <;> simp [en,em,htu] at eq
  | some s =>
    apply P.class_ne st' ht hu en (h s en)
    rw [← eq]
    simp [key,en,classOf]

theorem Stacked.keep {A : P.Address α} (H : A.Stacked) (st st' z : P.Lanes)
    {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u)
    (h : ∀ s, neighbour (P.route t) r b = some s → neighbour (P.route u) r c ≠ some s) :
    (A.slot st r t b < A.slot z r u c ↔ A.slot st' r t b < A.slot z r u c) := by
  cases en : neighbour (P.route t) r b with
  | none => simp [slot,key,en]
  | some s =>
    let g := P.M.gate r s
    have he : P.M.roomId g.1 g.2 = r := (P.M.gate_ok (P.itinerary t ht en).1).1
    have mem : A.tag (P.key z r u c) ∈ A.words (P.M.roomId g.1 g.2) := by
      rw [he]; exact A.placed z hu c
    have hh := H.separate g.1 g.2 (P.line st g.1 t) (P.line st' g.1 t)
      (P.key z r u c) (P.class_ne z ht hu en (h s en)) mem
    rw [he] at hh
    rw [A.slot_track st ht en,A.slot_track st' ht en]
    exact hh

theorem Stacked.same {A : P.Address α} (H : A.Stacked) (st st' : P.Lanes)
    {r : ℕ} {t u : P.Thread} {b c : Bool}
    (ht : r ∈ P.route t) (hu : r ∈ P.route u) (htu : t ≠ u)
    (h : ∀ s, neighbour (P.route t) r b = some s → neighbour (P.route u) r c ≠ some s) :
    (A.slot st r t b < A.slot st r u c ↔ A.slot st' r t b < A.slot st' r u c) := by
  rw [H.keep st st' st ht hu h]
  have h' : ∀ s, neighbour (P.route u) r c = some s → neighbour (P.route t) r b ≠ some s :=
    fun s hu' ht' => h s ht' hu'
  have ne₁ := A.unequal_slots st' st ht hu h htu
  have ne₂ := A.unequal_slots st' st' ht hu h htu
  have hh := H.keep st st' st' hu ht h'
  omega

end Address
#print axioms Address.Stacked.same
#print axioms return_neighbour
end Plan
end
end Kuratowski.OnePart
