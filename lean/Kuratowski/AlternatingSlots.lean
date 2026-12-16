import Std

/-! Local combinatorics of a corridor strand transposition.
This module proves the no-increase estimate in one end room. It does not assert
that configurations of rooms have geometric realizations. -/
namespace Kuratowski.AlternatingSlots

/-- Transverse crossings with a fixed chord are counted by unequal arc bits. -/
def crossBit (a b : Bool) : Nat := if a = b then 0 else 1

/-- Opposite pairing of four slots in their cyclic order. -/
def oppositeCost (a b c d : Bool) : Nat := crossBit a c + crossBit b d

/-- The two adjacent pairings, formed by exchanging one endpoint of each chord. -/
def adjacentCost₁ (a b c d : Bool) : Nat := crossBit a b + crossBit c d
def adjacentCost₂ (a b c d : Bool) : Nat := crossBit a d + crossBit b c

def alternatingBits (a b c d : Bool) : Prop := a = c ∧ b = d ∧ a ≠ b

/-- If the visible bits are not alternating, neither adjacent pairing increases
the total crossing count of the two chords against the fixed third chord. -/
theorem adjacent_le_opposite (a b c d : Bool) :
    ¬ alternatingBits a b c d →
      adjacentCost₁ a b c d ≤ oppositeCost a b c d ∧
      adjacentCost₂ a b c d ≤ oppositeCost a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [alternatingBits, adjacentCost₁, adjacentCost₂, oppositeCost, crossBit]

/-- Strict oriented cyclic interval in a boundary list of distinct Nat slots.
If `l < r`, take the inner interval; otherwise take the wraparound interval. -/
def arc (l r x : Nat) : Prop :=
  if l ≤ r then l < x ∧ x < r else l < x ∨ x < r

instance (l r x : Nat) : Decidable (arc l r x) := inferInstanceAs
  (Decidable (if l ≤ r then l < x ∧ x < r else l < x ∨ x < r))

/-- The four indicators of one cyclic interval cannot alternate. -/
theorem no_alternating_arc (l r a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ alternatingBits (decide (arc l r a)) (decide (arc l r b))
      (decide (arc l r c)) (decide (arc l r d)) := by
  intro h
  obtain ⟨hac, hbd, hn⟩ := h
  have hac' : arc l r a ↔ arc l r c := by
    simpa [decide_eq_true_eq] using
      Iff.of_eq (congrArg (fun x : Bool => x = true) hac)
  have hbd' : arc l r b ↔ arc l r d := by
    simpa [decide_eq_true_eq] using
      Iff.of_eq (congrArg (fun x : Bool => x = true) hbd)
  have hn' : ¬ (arc l r a ↔ arc l r b) := by
    intro hiff
    exact hn (decide_eq_decide.mpr hiff)
  by_cases hle : l ≤ r
  · simp only [arc, ite_eq_left hle] at hac' hbd' hn'
    omega
  · simp only [arc, ite_eq_right hle] at hac' hbd' hn'
    omega

/-- Local switching inequality for arbitrary third-chord endpoints and the four
strictly ordered slots of an originally crossing pair. -/
theorem chord_switch_third_cost (l r a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let A := decide (arc l r a); let B := decide (arc l r b)
    let C := decide (arc l r c); let D := decide (arc l r d)
    adjacentCost₁ A B C D ≤ oppositeCost A B C D ∧
      adjacentCost₂ A B C D ≤ oppositeCost A B C D :=
  adjacent_le_opposite _ _ _ _ (no_alternating_arc l r a b c d hab hbc hcd)

/-- A chord only records its two distinct boundary slots. Distinctness is not
needed on third chords for the algebraic inequality. -/
abbrev Chord := Nat × Nat

def cross (u v : Chord) : Nat :=
  crossBit (decide (arc v.1 v.2 u.1)) (decide (arc v.1 v.2 u.2))

abbrev ChordPair := Chord × Chord

def opposite (a b c d : Nat) : ChordPair := ((a,c),(b,d))
def adjacent₁ (a b c d : Nat) : ChordPair := ((a,b),(c,d))
def adjacent₂ (a b c d : Nat) : ChordPair := ((a,d),(b,c))

def crossThird (pair : ChordPair) (third : Chord) : Nat :=
  cross pair.1 third + cross pair.2 third

theorem crossThird_adjacent_le (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (third : Chord) :
    crossThird (adjacent₁ a b c d) third ≤ crossThird (opposite a b c d) third ∧
    crossThird (adjacent₂ a b c d) third ≤ crossThird (opposite a b c d) third :=
  chord_switch_third_cost third.1 third.2 a b c d hab hbc hcd

/-- An opposite pair crosses once and the two adjacent re-pairings do not. -/
theorem crossing_resolved (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    cross (opposite a b c d).1 (opposite a b c d).2 = 1 ∧
    cross (adjacent₁ a b c d).1 (adjacent₁ a b c d).2 = 0 ∧
    cross (adjacent₂ a b c d).1 (adjacent₂ a b c d).2 = 0 := by
  have hb_d : b ≤ d := by omega
  have hc_d : c ≤ d := by omega
  have hb_c : b ≤ c := by omega
  have h₁ : ¬ arc b d a := by
    simp only [arc, ite_eq_left hb_d]
    omega
  have h₂ : arc b d c := by
    simp only [arc, ite_eq_left hb_d]
    omega
  have h₃ : ¬ arc c d a := by
    simp only [arc, ite_eq_left hc_d]
    omega
  have h₄ : ¬ arc c d b := by
    simp only [arc, ite_eq_left hc_d]
    omega
  have h₅ : ¬ arc b c a := by
    simp only [arc, ite_eq_left hb_c]
    omega
  have h₆ : ¬ arc b c d := by
    simp only [arc, ite_eq_left hb_c]
    omega
  simp [cross, opposite, adjacent₁, adjacent₂, crossBit, h₁, h₂, h₃, h₄, h₅, h₆]

def sumThird (pair : ChordPair) (others : List Chord) : Nat :=
  (others.map (crossThird pair)).sum

def changingRoomCost (pair : ChordPair) (others : List Chord) : Nat :=
  cross pair.1 pair.2 + sumThird pair others

theorem sumThird_adjacent_le (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (others : List Chord) :
    sumThird (adjacent₁ a b c d) others ≤ sumThird (opposite a b c d) others ∧
    sumThird (adjacent₂ a b c d) others ≤ sumThird (opposite a b c d) others := by
  induction others with
  | nil => simp [sumThird]
  | cons t ts ih =>
    obtain ⟨hl, hr⟩ := crossThird_adjacent_le a b c d hab hbc hcd t
    obtain ⟨hil, hir⟩ := ih
    simp only [sumThird, List.map_cons, List.sum_cons] at *
    omega

/-- Switching either way in a crossing end room loses at least one intersection.
Crossings of two unaffected third chords are outside this difference. -/
theorem room_switch_reduces (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (others : List Chord) :
    changingRoomCost (adjacent₁ a b c d) others + 1 ≤ changingRoomCost (opposite a b c d) others ∧
    changingRoomCost (adjacent₂ a b c d) others + 1 ≤ changingRoomCost (opposite a b c d) others := by
  obtain ⟨h₀,h₁,h₂⟩ := crossing_resolved a b c d hab hbc hcd
  obtain ⟨hl,hr⟩ := sumThird_adjacent_le a b c d hab hbc hcd others
  unfold changingRoomCost
  omega

/-- A literal physical edge is independent of the order/ownership of the tracks.
A track stores a slot number in each mouth of its corridor. -/
structure Track where
  label : Nat
  nearSlot : Nat
  farSlot : Nat
deriving DecidableEq

structure Corridor where
  physicalEdge : Nat
  tracks : List Track

def swapLabels (a b t : Nat) : Nat :=
  if t = a then b else if t = b then a else t

@[simp] theorem swapLabels_self (a b : Nat) : swapLabels a b a = b := by
  simp [swapLabels]

@[simp] theorem swapLabels_other (a b t : Nat) (ha : t ≠ a) (hb : t ≠ b) :
    swapLabels a b t = t := by
  simp [swapLabels, ha, hb]

@[simp] theorem swapLabels_involutive (a b t : Nat) :
    swapLabels a b (swapLabels a b t) = t := by
  by_cases hab : a = b
  · subst b
    by_cases h : t = a <;> simp [swapLabels, h]
  · by_cases ht : t = a
    · subst t
      simp [swapLabels, Ne.symm hab]
    · by_cases ht' : t = b
      · subst t
        simp [swapLabels, ht]
      · simp [swapLabels, ht, ht']

def Track.swap (a b : Nat) (t : Track) : Track :=
  {t with label := swapLabels a b t.label}

def Corridor.swap (a b : Nat) (q : Corridor) : Corridor :=
  {q with tracks := q.tracks.map (Track.swap a b)}

@[simp] theorem Corridor.swap_edge (a b : Nat) (q : Corridor) :
    (q.swap a b).physicalEdge = q.physicalEdge := rfl

@[simp] theorem Track.swap_slots (a b : Nat) (t : Track) :
    ((t.swap a b).nearSlot, (t.swap a b).farSlot) = (t.nearSlot, t.farSlot) := rfl

@[simp] theorem Track.swap_other (a b : Nat) (t : Track)
    (ha : t.label ≠ a) (hb : t.label ≠ b) : t.swap a b = t := by
  cases t
  simp [Track.swap, swapLabels, ha, hb]

@[simp] theorem Corridor.swap_all_slots (a b : Nat) (q : Corridor) :
    (q.swap a b).tracks.map (fun t => (t.nearSlot,t.farSlot)) =
      q.tracks.map (fun t => (t.nearSlot,t.farSlot)) := by
  simp [Corridor.swap, Track.swap, List.map_map]

/-- Every corridor track is retagged at both mouths or at neither; the operation
is involutive and does not create or erase any slots. -/
theorem Corridor.swap_twice (a b : Nat) (q : Corridor) :
    (q.swap a b).swap a b = q := by
  have ht (t : Track) : (t.swap a b).swap a b = t := by
    cases t
    simp [Track.swap]
  cases q with
  | mk edge tracks =>
    change Corridor.mk edge (List.map (Track.swap a b) (List.map (Track.swap a b) tracks)) =
      Corridor.mk edge tracks
    congr 1
    rw [List.map_map]
    calc
      _ = List.map id tracks := List.map_congr_left (fun t _ => ht t)
      _ = tracks := List.map_id tracks

/-- Turning around one chord's orientation leaves its cost against another fixed chord
unchanged.  Distinctness from the endpoints of the latter is required only for
the second symmetry. -/
theorem arc_reverse_iff (l r x : Nat) (hlr : l ≠ r) (hxl : x ≠ l) (hxr : x ≠ r) :
    arc r l x ↔ ¬ arc l r x := by
  by_cases hle : l ≤ r
  · have hnot : ¬ r ≤ l := by omega
    simp only [arc, ite_eq_left hle, ite_eq_right hnot]
    omega
  · have hrev : r ≤ l := by omega
    simp only [arc, ite_eq_left hrev, ite_eq_right hle]
    omega

theorem crossBit_neg (a b : Bool) :
    crossBit (!a) (!b) = crossBit a b := by
  cases a <;> cases b <;> rfl

/-- Two distinct endpoint slots per port block, with the two blocks disjoint.
At the first block read along the oriented boundary; at the second block read
against it. The crossing indicator is exactly the change of relative order. -/
theorem two_blocks_cross (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d)
    (had : a < d) (hbc : b < c) (hbd : b < d) :
    cross (a,c) (b,d) = crossBit (decide (a < b)) (decide (d < c)) := by
  have hb_d : b ≤ d := Nat.le_of_lt hbd
  have hl : arc b d a ↔ ¬ a < b := by
    simp only [arc, ite_eq_left hb_d]
    omega
  have hr : arc b d c ↔ ¬ d < c := by
    simp only [arc, ite_eq_left hb_d]
    omega
  change crossBit (decide (arc b d a)) (decide (arc b d c)) = _
  rw [show decide (arc b d a) = decide (¬ a < b) from decide_eq_decide.mpr hl,
      show decide (arc b d c) = decide (¬ d < c) from decide_eq_decide.mpr hr]
  simpa only [decide_not] using crossBit_neg (decide (a < b)) (decide (d < c))

/-- Read relative order consistently from left to right along a strip chain. -/
def chainLast (first : Bool) : List Bool → Bool
  | [] => first
  | next :: rest => chainLast next rest

def chainCount (first : Bool) : List Bool → Nat
  | [] => 0
  | next :: rest => crossBit first next + chainCount next rest

/-- Parity telescopes along the chain by distinct local port blocks. -/
theorem chain_parity (first : Bool) (later : List Bool) :
    chainCount first later % 2 = crossBit first (chainLast first later) := by
  induction later generalizing first with
  | nil => simp [chainCount, chainLast, crossBit]
  | cons next rest ih =>
    simp only [chainCount, chainLast]
    rw [Nat.add_mod, ih next]
    cases first <;> cases next <;> cases chainLast _ rest <;>
      simp [crossBit]

/-- At most one meeting and fixed order parity imply its exact number. -/
theorem chain_count_of_le_one (first : Bool) (later : List Bool)
    (h : chainCount first later ≤ 1) :
    chainCount first later = crossBit first (chainLast first later) := by
  have h' := chain_parity first later
  omega

def Corridor.carries (q : Corridor) (label : Nat) : Prop :=
  label ∈ q.tracks.map Track.label

instance (q : Corridor) (label : Nat) : Decidable (q.carries label) := inferInstanceAs
  (Decidable (label ∈ q.tracks.map Track.label))

theorem Corridor.swap_carries_iff (q : Corridor) (a b label : Nat) :
    (q.swap a b).carries label ↔ q.carries (swapLabels a b label) := by
  simp only [Corridor.carries, Corridor.swap, List.map_map, List.mem_map, Function.comp_apply,
    Track.swap]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [← h, swapLabels_involutive]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [h, swapLabels_involutive]⟩

theorem swapLabels_eq_right (a b : Nat) : swapLabels a b b = a := by
  by_cases h : a = b
  · subst b
    simp
  · simp [swapLabels, Ne.symm h]

theorem Corridor.swap_carries_of_both (q : Corridor) (a b label : Nat)
    (ha : q.carries a) (hb : q.carries b) :
    (q.swap a b).carries label ↔ q.carries label := by
  rw [Corridor.swap_carries_iff]
  by_cases hla : label = a
  · subst label
    rw [swapLabels_self]
    exact ⟨fun _ => ha, fun _ => hb⟩
  · by_cases hlb : label = b
    · subst label
      rw [swapLabels_eq_right]
      exact ⟨fun _ => hb, fun _ => ha⟩
    · rw [swapLabels_other _ _ _ hla hlb]

/-- Exact edge sequence of a strand through an ordered list of corridors. -/
def physicalWord (label : Nat) : List Corridor → List Nat
  | [] => []
  | q :: rest =>
    if q.carries label then q.physicalEdge :: physicalWord label rest
    else physicalWord label rest

/-- Retag any selected subchain. Its bands all carry both strands to be swapped. -/
def swapSubchain (a b : Nat) (select : Corridor → Bool) (bands : List Corridor) :
    List Corridor :=
  bands.map fun q => if select q then q.swap a b else q

/-- Retagging that subchain preserves, for every strand (including A and B), the
entire sequence of literal original physical edges crossed. -/
theorem physicalWord_swapSubchain (a b label : Nat) (select : Corridor → Bool)
    (bands : List Corridor)
    (hs : ∀ q ∈ bands, select q = true → q.carries a ∧ q.carries b) :
    physicalWord label (swapSubchain a b select bands) = physicalWord label bands := by
  induction bands with
  | nil => rfl
  | cons q rest ih =>
    have hrest := ih (fun q' hq' => hs q' (List.mem_cons_of_mem q hq'))
    cases hq : select q
    · simp [swapSubchain, hq, physicalWord] at hrest ⊢
      rw [hrest]
    · have hboth := hs q (List.mem_cons_self) hq
      have hs' := Corridor.swap_carries_of_both q a b label hboth.1 hboth.2
      simp only [swapSubchain, List.map_cons, hq, ite_true, physicalWord,
        Corridor.swap_edge, hs']
      change (if q.carries label then q.physicalEdge :: physicalWord label
          (swapSubchain a b select rest)
        else physicalWord label (swapSubchain a b select rest)) = _
      rw [hrest]

end Kuratowski.AlternatingSlots

#print axioms Kuratowski.AlternatingSlots.adjacent_le_opposite
#print axioms Kuratowski.AlternatingSlots.no_alternating_arc
#print axioms Kuratowski.AlternatingSlots.chord_switch_third_cost

#print axioms Kuratowski.AlternatingSlots.room_switch_reduces
#print axioms Kuratowski.AlternatingSlots.Corridor.swap_twice

#print axioms Kuratowski.AlternatingSlots.two_blocks_cross
#print axioms Kuratowski.AlternatingSlots.chain_count_of_le_one
#print axioms Kuratowski.AlternatingSlots.physicalWord_swapSubchain
