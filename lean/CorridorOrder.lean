import AlternatingSlots

/-! Finite room energy is independent of enumeration of the chord list.
The endpoint switch decreases this actual energy, not just its A/B summands. -/
namespace Kuratowski.CorridorOrder

open Kuratowski.AlternatingSlots

def directAlt (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

instance (a b c d : Nat) : Decidable (directAlt a b c d) :=
  inferInstanceAs (Decidable ((a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b)))

def orderedChord (e : Chord) : Chord := (min e.1 e.2,max e.1 e.2)

def crossingCost (e f : Chord) : Nat :=
  let u := orderedChord e
  let v := orderedChord f
  if directAlt u.1 u.2 v.1 v.2 then 1 else 0

theorem crossingCost_symm (e f : Chord) : crossingCost e f = crossingCost f e := by
  simp only [crossingCost]
  have H (a b c d : Nat) : directAlt a b c d ↔ directAlt c d a b := by
    exact Or.comm
  by_cases h : directAlt (orderedChord e).1 (orderedChord e).2
      (orderedChord f).1 (orderedChord f).2
  · simp [h, (H _ _ _ _).mp h]
  · simp [h, (not_congr (H _ _ _ _)).mp h]

theorem orderedChord_of_lt {a b : Nat} (h : a < b) : orderedChord (a,b) = (a,b) := by
  simp [orderedChord,Nat.min_eq_left (Nat.le_of_lt h),Nat.max_eq_right (Nat.le_of_lt h)]

theorem orderedChord_flip (x y : Nat) : orderedChord (x,y) = orderedChord (y,x) := by
  simp [orderedChord,Nat.min_comm,Nat.max_comm]

theorem crossingCost_flip_left (a b : Nat) (f : Chord) :
    crossingCost (a,b) f = crossingCost (b,a) f := by
  unfold crossingCost
  rw [orderedChord_flip]

theorem crossingCost_flip_right (a b : Nat) (f : Chord) :
    crossingCost f (a,b) = crossingCost f (b,a) := by
  rw [crossingCost_symm f (a,b), crossingCost_symm f (b,a), crossingCost_flip_left]

theorem crossingCost_eq_arc {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    crossingCost (a,b) (c,d) = cross (a,b) (c,d) := by
  have hc_d := Nat.le_of_lt hcd
  have h₁ : arc c d a ↔ c<a ∧ a<d := by simp [arc,ite_eq_left hc_d]
  have h₂ : arc c d b ↔ c<b ∧ b<d := by simp [arc,ite_eq_left hc_d]
  unfold crossingCost
  rw [orderedChord_of_lt hab,orderedChord_of_lt hcd]
  change (if directAlt a b c d then 1 else 0) = crossBit (decide (arc c d a)) (decide (arc c d b))
  rw [show decide (arc c d a) = decide (c<a ∧ a<d) from decide_eq_decide.mpr h₁,
    show decide (arc c d b) = decide (c<b ∧ b<d) from decide_eq_decide.mpr h₂]
  by_cases hA : c<a ∧ a<d <;> by_cases hB : c<b ∧ b<d
  · have H : ¬ directAlt a b c d := by unfold directAlt; omega
    simp [H, hA, hB, crossBit]
  · have H : directAlt a b c d := by unfold directAlt; omega
    simp [H, hA, hB, crossBit]
  · have H : directAlt a b c d := by unfold directAlt; omega
    simp [H, hA, hB, crossBit]
  · have H : ¬ directAlt a b c d := by unfold directAlt; omega
    simp [H, hA, hB, crossBit]

def Against (e : Chord) (others : List Chord) : Nat :=
  (others.map (crossingCost e)).sum

def Energy : List Chord → Nat
  | [] => 0
  | e :: others => Against e others + Energy others

theorem Against_perm (e : Chord) {l r : List Chord} (h : l.Perm r) :
    Against e l = Against e r := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [Against, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap x y rest =>
    simp only [Against, List.map_cons, List.sum_cons]
    omega
  | trans p q hp hq => exact hp.trans hq

theorem Energy_perm {l r : List Chord} (h : l.Perm r) : Energy l = Energy r := by
  induction h with
  | nil => rfl
  | cons p hp ih =>
    simp only [Energy, Against_perm p hp, ih]
  | swap e f others =>
    simp only [Energy, Against, List.map_cons, List.sum_cons]
    rw [crossingCost_symm e f]
    omega
  | trans p q hp hq => exact hp.trans hq

theorem pair_contribution (e f : Chord) (others : List Chord) :
    Energy (e :: f :: others) = crossingCost e f +
      (others.map fun x => crossingCost e x + crossingCost f x).sum + Energy others := by
  have hSum :
    (others.map fun x => crossingCost e x + crossingCost f x).sum =
      Against e others + Against f others := by
    induction others with
    | nil => rfl
    | cons x xs ih =>
      simp only [Against,List.map_cons,List.sum_cons] at ih ⊢
      omega
  rw [hSum]
  simp only [Energy,Against,List.map_cons,List.sum_cons]
  omega

def thirdSeparated (a b c d : Nat) (others : List Chord) : Prop :=
  ∀ x ∈ others, x.1 < x.2 ∧ ∀ i ∈ [a,b,c,d], i ≠ x.1 ∧ i ≠ x.2

theorem third_cost_eq_arc {a b c d v w : Nat} {others : List Chord}
    (h : thirdSeparated a b c d others) (hv : v ∈ [a,b,c,d]) (hw : w ∈ [a,b,c,d]) (hvw : v<w)
    {t : Chord} (ht : t ∈ others) :
    crossingCost (v,w) t = cross (v,w) t := by
  obtain ⟨hl,hh⟩ := h t ht
  exact crossingCost_eq_arc hvw hl (hh v hv).1 (hh v hv).2 (hh w hw).1 (hh w hw).2

/-- The two local endpoint repairs decrease the full room energy by at least
one; unrelated chord pairs are included on both sides. -/
theorem endpoint_energy_decreases (a b c d : Nat) (others : List Chord)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsep : thirdSeparated a b c d others) :
    Energy ((a,b) :: (c,d) :: others) + 1 ≤ Energy ((a,c) :: (b,d) :: others) ∧
    Energy ((a,d) :: (b,c) :: others) + 1 ≤ Energy ((a,c) :: (b,d) :: others) := by
  have hac : a < c := by omega
  have had : a < d := by omega
  have hbd : b < d := by omega
  have H := room_switch_reduces a b c d hab hbc hcd others
  have sameEnergy (v₁ v₂ v₃ v₄ : Nat)
      (h₁ : v₁ ∈ [a,b,c,d]) (h₂ : v₂ ∈ [a,b,c,d])
      (h₃ : v₃ ∈ [a,b,c,d]) (h₄ : v₄ ∈ [a,b,c,d])
      (hl : v₁ < v₂) (hr : v₃ < v₄)
      (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) :
      Energy ((v₁,v₂) :: (v₃,v₄) :: others) =
        changingRoomCost ((v₁,v₂),(v₃,v₄)) others + Energy others := by
    rw [pair_contribution,crossingCost_eq_arc hl hr h13 h14 h23 h24]
    have hm : (others.map fun t => crossingCost (v₁,v₂) t + crossingCost (v₃,v₄) t) =
       others.map (crossThird ((v₁,v₂),(v₃,v₄))) := by
      apply List.map_congr_left
      intro t ht
      rw [third_cost_eq_arc hsep h₁ h₂ hl ht, third_cost_eq_arc hsep h₃ h₄ hr ht]
      rfl
    rw [hm,changingRoomCost,sumThird]
  have H1 := sameEnergy a b c d (by simp) (by simp) (by simp) (by simp)
    hab hcd (by omega) (by omega) (by omega) (by omega)
  have H2 := sameEnergy a d b c (by simp) (by simp) (by simp) (by simp)
    had hbc (by omega) (by omega) (by omega) (by omega)
  have H0 := sameEnergy a c b d (by simp) (by simp) (by simp) (by simp)
    hac hbd (by omega) (by omega) (by omega) (by omega)
  rw [H1,H2,H0]
  change changingRoomCost ((a,b),(c,d)) others + 1 ≤ changingRoomCost ((a,c),(b,d)) others ∧
      changingRoomCost ((a,d),(b,c)) others + 1 ≤ changingRoomCost ((a,c),(b,d)) others at H
  omega

/-- Corridor assignments have one finite lane per strand; slots that are not
used by the actual itinerary may be skipped. Injectivity makes every lane
reassignment a permutation of this finite array. -/
structure LaneState (C T : Nat) where
  lane : Fin C → Fin T → Fin T
  lane_injective : ∀ c u v, lane c u = lane c v → u = v

def LaneState.identity (C T : Nat) : LaneState C T where
  lane := fun _ t => t
  lane_injective := fun _ _ _ h => h

def retag {T : Nat} (a b t : Fin T) : Fin T :=
  if t = a then b else if t = b then a else t

@[simp] theorem retag_left {T : Nat} (a b : Fin T) : retag a b a = b := by simp [retag]
@[simp] theorem retag_right {T : Nat} (a b : Fin T) : retag a b b = a := by
  by_cases h : a = b
  · subst b
    simp
  · simp [retag, Ne.symm h]

@[simp] theorem retag_other {T : Nat} (a b t : Fin T) (ha : t ≠ a) (hb : t ≠ b) :
    retag a b t = t := by simp [retag,ha,hb]

@[simp] theorem retag_twice {T : Nat} (a b t : Fin T) :
    retag a b (retag a b t) = t := by
  by_cases ha : t = a
  · subst t
    simp
  · by_cases hb : t = b
    · subst t
      simp
    · simp [retag,ha,hb]

def LaneState.swap {C T : Nat} (s : LaneState C T) (choose : Fin C → Bool)
    (a b : Fin T) : LaneState C T where
  lane := fun c t => if choose c then s.lane c (retag a b t) else s.lane c t
  lane_injective := by
    intro c u v h
    cases hc : choose c
    · exact s.lane_injective c u v (by simpa [hc] using h)
    · have h' := s.lane_injective c _ _ (by simpa [hc] using h)
      simpa only [retag_twice] using congrArg (retag a b) h'

/-- The port positions of terminal ends are fixed. Positions of strip mouths
are looked up by the same lane index on both mouths. -/
inductive Port (C : Nat) where
  | terminal (slot : Nat)
  | mouth (strip : Fin C) (side : Bool)

def Port.resolve {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (thread : Fin T) : Port C → Nat
  | .terminal p => p
  | .mouth c side => mouth c side (state.lane c thread)

/-- Exact terminal-order invariance: no position (not just no label) moves. -/
@[simp] theorem terminal_slot_fixed {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (choose : Fin C → Bool) (a b t : Fin T) (p : Nat) :
    Port.resolve mouth (state.swap choose a b) t (.terminal p) =
      Port.resolve mouth state t (.terminal p) := rfl

theorem unselected_slot_fixed {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (choose : Fin C → Bool) (a b t : Fin T) (c : Fin C)
    (side : Bool) (h : choose c = false) :
    Port.resolve mouth (state.swap choose a b) t (.mouth c side) =
      Port.resolve mouth state t (.mouth c side) := by
  simp [Port.resolve,LaneState.swap,h]

theorem third_slot_fixed {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (choose : Fin C → Bool) (a b t : Fin T) (P : Port C)
    (ha : t ≠ a) (hb : t ≠ b) :
    Port.resolve mouth (state.swap choose a b) t P = Port.resolve mouth state t P := by
  cases P <;> simp [Port.resolve,LaneState.swap,ha,hb]

theorem chosen_mouths_swapped {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (c : Fin C)
    (side : Bool) (h : choose c = true) :
    Port.resolve mouth (state.swap choose a b) a (.mouth c side) =
      Port.resolve mouth state b (.mouth c side) ∧
    Port.resolve mouth (state.swap choose a b) b (.mouth c side) =
      Port.resolve mouth state a (.mouth c side) := by
  simp [Port.resolve,LaneState.swap,h]

/-- At most one chord of a thread is given in each room by a simple itinerary.
This data is independent of lane assignment. -/
structure Piece (C T : Nat) where
  thread : Fin T
  fromPort : Port C
  toPort : Port C

def Piece.draw {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (segment : Piece C T) : Chord :=
  (Port.resolve mouth state segment.thread segment.fromPort,
   Port.resolve mouth state segment.thread segment.toPort)

def Room {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (pieces : List (Piece C T)) : List Chord :=
  pieces.map (Piece.draw mouth state)

def GlobalEnergy (rooms : List (List Chord)) : Nat := (rooms.map Energy).sum

def Rooms {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (itineraries : List (List (Piece C T))) : List (List Chord) :=
  itineraries.map (Room mouth state)

/-- A finite patch specifies which rooms are unchanged up to energy
or are re-paired end rooms; extra intermediate rooms contribute zero.
A count records the number of crossing end rooms removed. -/
inductive EnergyPatch : List (List Chord) → List (List Chord) → Nat → Prop
  | nil : EnergyPatch [] [] 0
  | unchanged {a b : List Chord} {xs ys : List (List Chord)} {n : Nat} :
      Energy a = Energy b → EnergyPatch xs ys n → EnergyPatch (a::xs) (b::ys) n
  | endpoint {a b : List Chord} {xs ys : List (List Chord)} {n : Nat} :
      Energy b + 1 ≤ Energy a → EnergyPatch xs ys n → EnergyPatch (a::xs) (b::ys) (n+1)

theorem EnergyPatch.total_decrease {before after : List (List Chord)} {n : Nat}
    (h : EnergyPatch before after n) : GlobalEnergy after + n ≤ GlobalEnergy before := by
  induction h with
  | nil => exact Nat.le_refl _
  | unchanged hp _ ih =>
    simp only [GlobalEnergy,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | endpoint hp _ ih =>
    simp only [GlobalEnergy,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- All assignments are finite tables. The minimum argument only uses their
inhabitedness and natural-valued energy, so needs no enumeration of the tables. -/
theorem exists_minimizing_state {S : Type} (f : S → Nat) (seed : S) :
    ∃ s, ∀ t, f s ≤ f t := by
  suffices H : ∀ n : Nat, ∀ s, f s = n → ∃ q, ∀ t, f q ≤ f t from H (f seed) seed rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs
    by_cases h : ∀ t, f s ≤ f t
    · exact ⟨s,h⟩
    · by_cases he : ∃ t, f t < f s
      · obtain ⟨t,ht⟩ := he
        exact ih (f t) (by omega) t rfl
      · exact (h (fun t => Nat.le_of_not_gt (fun ht => he ⟨t,ht⟩))).elim

def ArrangementEnergy {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (itineraries : List (List (Piece C T))) (state : LaneState C T) : Nat :=
  GlobalEnergy (Rooms mouth state itineraries)

theorem lane_minimizer {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (itineraries : List (List (Piece C T))) :
    ∃ state : LaneState C T, ∀ other : LaneState C T,
      ArrangementEnergy mouth itineraries state ≤ ArrangementEnergy mouth itineraries other :=
  exists_minimizing_state _ (LaneState.identity C T)

/-- A common-chain swap with at least two certified end-room savings is
impossible at a minimum. This conclusion refers to one global lane
assignment, with terminals fixed under the actual retagging. -/
theorem min_no_two_endpoints {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (pieces : List (List (Piece C T))) (state : LaneState C T)
    (hMin : ∀ other : LaneState C T,
      ArrangementEnergy mouth pieces state ≤ ArrangementEnergy mouth pieces other)
    (choose : Fin C → Bool) (a b : Fin T)
    (hPatch : EnergyPatch (Rooms mouth state pieces)
      (Rooms mouth (state.swap choose a b) pieces) 2) : False := by
  have H := hPatch.total_decrease
  have K := hMin (state.swap choose a b)
  unfold ArrangementEnergy at K
  omega

theorem orderedChord_idem (e : Chord) : orderedChord (orderedChord e) = orderedChord e := by
  rcases e with ⟨a,b⟩
  rcases Nat.le_total a b with h | h
  · simp [orderedChord,Nat.min_eq_left h,Nat.max_eq_right h]
  · simp [orderedChord,Nat.min_eq_right h,Nat.max_eq_left h,Nat.min_eq_left h,Nat.max_eq_right h]

theorem crossingCost_ordered (e f : Chord) :
    crossingCost (orderedChord e) (orderedChord f) = crossingCost e f := by
  simp [crossingCost, orderedChord_idem]

theorem Energy_ordered (l : List Chord) : Energy (l.map orderedChord) = Energy l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,Energy,Against,List.map_map,ih]
    have H : l.map (crossingCost (orderedChord e) ∘ orderedChord) = l.map (crossingCost e) :=
      List.map_congr_left (fun o _ => crossingCost_ordered e o)
    rw [H]

theorem Energy_perm_ordered {l r : List Chord} (h : (l.map orderedChord).Perm (r.map orderedChord)) :
    Energy l = Energy r :=
  (Energy_ordered l).symm.trans ((Energy_perm h).trans (Energy_ordered r))

/-- The order on the two ends of a chord is arbitrary. -/
theorem Energy_flip_front (a b : Nat) (others : List Chord) :
    Energy ((a,b)::others) = Energy ((b,a)::others) := by
  apply Energy_perm_ordered
  rw [List.map_cons,List.map_cons,orderedChord_flip]

def rawThirdSeparated (slots : List Nat) (others : List Chord) : Prop :=
  ∀ x ∈ others, x.1 ≠ x.2 ∧ ∀ i ∈ slots, i ≠ x.1 ∧ i ≠ x.2

theorem ordered_third_sep (slots : List Nat) (a b c d : Nat) (others : List Chord)
    (h : rawThirdSeparated slots others)
    (hSlots : ∀ i ∈ [a,b,c,d], i ∈ slots) :
    thirdSeparated a b c d (others.map orderedChord) := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hn,hs⟩ := h q hq
  rcases q with ⟨u,v⟩
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · rw [orderedChord_of_lt h]
    exact ⟨h,fun i hi => hs i (hSlots i hi)⟩
  · rw [orderedChord_flip u v,orderedChord_of_lt h]
    exact ⟨h,fun i hi => (hs i (hSlots i hi)).symm⟩

theorem crossingCost_one_oriented {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (h : crossingCost (a,b) (c,d) = 1) : directAlt a b c d := by
  by_cases hn : directAlt a b c d
  · exact hn
  · simp [crossingCost,orderedChord,Nat.min_eq_left hab,Nat.max_eq_right hab,
      Nat.min_eq_left hcd,Nat.max_eq_right hcd,hn] at h

theorem orderedChord_of_gt {a b : Nat} (h : b < a) : orderedChord (a,b) = (b,a) :=
  (orderedChord_flip a b).trans (orderedChord_of_lt h)

theorem orderedChord_of_le {a b : Nat} (h : a ≤ b) : orderedChord (a,b) = (a,b) := by
  simp [orderedChord,Nat.min_eq_left h,Nat.max_eq_right h]

/-- Classify an actual switch of just the first endpoints of two crossing
chords: after forgetting orientations, the new pairing is one of the two
adjacent pairings in the common cyclic order. -/
theorem classify_endpoint_switch (x u y v : Nat)
    (h : crossingCost (x,u) (y,v) = 1) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧
      (∀ i ∈ [a,b,c,d], i ∈ [x,u,y,v]) ∧
      ([orderedChord (x,u),orderedChord (y,v)] : List Chord).Perm [(a,c),(b,d)] ∧
      ((([orderedChord (y,u),orderedChord (x,v)] : List Chord).Perm [(a,b),(c,d)]) ∨
       (([orderedChord (y,u),orderedChord (x,v)] : List Chord).Perm [(a,d),(b,c)])) := by
  by_cases hx : x ≤ u <;> by_cases hy : y ≤ v
  · rcases crossingCost_one_oriented hx hy h with (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · refine ⟨x,y,u,v,h1,h2,h3,?_,?_,Or.inr ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · simp [orderedChord_of_le hx,orderedChord_of_le hy]
      · rw [orderedChord_of_lt h2,orderedChord_of_lt (by omega : x < v)]
        exact List.Perm.swap _ _ _
    · refine ⟨y,x,v,u,h1,h2,h3,?_,?_,Or.inr ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · rw [orderedChord_of_le hx,orderedChord_of_le hy]
        exact List.Perm.swap _ _ _
      · simp [orderedChord_of_lt (by omega : y < u),orderedChord_of_lt h2]
  · have hy' : v < y := by omega
    rw [crossingCost_flip_right y v (x,u)] at h
    rcases crossingCost_one_oriented hx (Nat.le_of_lt hy') h with (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · refine ⟨x,v,u,y,h1,h2,h3,?_,?_,Or.inl ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · simp [orderedChord_of_le hx,orderedChord_of_gt hy']
      · rw [orderedChord_of_gt h3,orderedChord_of_lt h1]
        exact List.Perm.swap _ _ _
    · refine ⟨v,x,y,u,h1,h2,h3,?_,?_,Or.inl ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · rw [orderedChord_of_le hx,orderedChord_of_gt hy']
        exact List.Perm.swap _ _ _
      · rw [orderedChord_of_lt h3,orderedChord_of_gt h1]
        exact List.Perm.swap _ _ _
  · have hx' : u < x := by omega
    rw [crossingCost_flip_left x u (y,v)] at h
    rcases crossingCost_one_oriented (Nat.le_of_lt hx') hy h with (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · refine ⟨u,y,x,v,h1,h2,h3,?_,?_,Or.inl ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · simp [orderedChord_of_gt hx',orderedChord_of_le hy]
      · simp [orderedChord_of_gt h1,orderedChord_of_lt h3]
    · refine ⟨y,u,v,x,h1,h2,h3,?_,?_,Or.inl ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · rw [orderedChord_of_gt hx',orderedChord_of_le hy]
        exact List.Perm.swap _ _ _
      · simp [orderedChord_of_lt h1,orderedChord_of_gt h3]
  · have hx' : u < x := by omega
    have hy' : v < y := by omega
    rw [crossingCost_flip_left x u (y,v),crossingCost_flip_right y v (u,x)] at h
    rcases crossingCost_one_oriented (Nat.le_of_lt hx') (Nat.le_of_lt hy') h with
      (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · refine ⟨u,v,x,y,h1,h2,h3,?_,?_,Or.inr ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · simp [orderedChord_of_gt hx',orderedChord_of_gt hy']
      · simp [orderedChord_of_gt (by omega : u < y),orderedChord_of_gt h2]
    · refine ⟨v,u,y,x,h1,h2,h3,?_,?_,Or.inr ?_⟩
      · simp only [List.mem_cons,List.not_mem_nil]
        grind
      · rw [orderedChord_of_gt hx',orderedChord_of_gt hy']
        exact List.Perm.swap _ _ _
      · rw [orderedChord_of_gt h2,orderedChord_of_gt (by omega : v < x)]
        exact List.Perm.swap _ _ _

/-- Decrease for the actual four slots, regardless of segment orientations
or order of the two crossing chords. -/
theorem actual_endpoint_decreases (x u y v : Nat) (others : List Chord)
    (hCross : crossingCost (x,u) (y,v) = 1)
    (hsep : rawThirdSeparated [x,u,y,v] others) :
    Energy ((y,u) :: (x,v) :: others) + 1 ≤ Energy ((x,u) :: (y,v) :: others) := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hSlots,hOld,hNew⟩ := classify_endpoint_switch x u y v hCross
  let others' := others.map orderedChord
  have H := endpoint_energy_decreases a b c d others' hab hbc hcd
    (ordered_third_sep [x,u,y,v] a b c d others hsep hSlots)
  have oldEq : Energy ((x,u) :: (y,v) :: others) =
      Energy ((a,c) :: (b,d) :: others') := by
    rw [← Energy_ordered ((x,u) :: (y,v) :: others)]
    exact Energy_perm (hOld.append_right _)
  rw [oldEq]
  rw [← Energy_ordered ((y,u) :: (x,v) :: others)]
  change Energy ([orderedChord (y,u),orderedChord (x,v)] ++ others') + 1 ≤ _
  rcases hNew with (hN | hN)
  · rw [Energy_perm (hN.append_right others')]
    exact H.1
  · rw [Energy_perm (hN.append_right others')]
    exact H.2

def Port.inert {C : Nat} (choose : Fin C → Bool) : Port C → Prop
  | .terminal _ => True
  | .mouth c _ => choose c = false

theorem inert_slot_fixed {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b t : Fin T) (p : Port C)
    (h : Port.inert choose p) :
    Port.resolve mouth (s.swap choose a b) t p = Port.resolve mouth s t p := by
  cases p with
  | terminal p => rfl
  | mouth c side => exact unselected_slot_fixed mouth s choose a b t c side h

def Piece.orient {C T : Nat} (forward : Bool) (q : Piece C T) : Piece C T :=
  if forward then q else ⟨q.thread,q.toPort,q.fromPort⟩

theorem Piece.draw_orient_ordered {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (forward : Bool) (q : Piece C T) :
    orderedChord ((q.orient forward).draw mouth s) = orderedChord (q.draw mouth s) := by
  cases forward
  · exact orderedChord_flip _ _
  · rfl

theorem Piece.third_unchanged {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (q : Piece C T)
    (ha : q.thread ≠ a) (hb : q.thread ≠ b) :
    q.draw mouth (s.swap choose a b) = q.draw mouth s := by
  unfold Piece.draw
  rw [third_slot_fixed mouth s choose a b q.thread q.fromPort ha hb,
      third_slot_fixed mouth s choose a b q.thread q.toPort ha hb]

theorem Piece.inert_unchanged {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (q : Piece C T)
    (hf : Port.inert choose q.fromPort) (ht : Port.inert choose q.toPort) :
    q.draw mouth (s.swap choose a b) = q.draw mouth s := by
  unfold Piece.draw
  rw [inert_slot_fixed mouth s choose a b q.thread q.fromPort hf,
      inert_slot_fixed mouth s choose a b q.thread q.toPort ht]

theorem Room.third_unchanged {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (ps : List (Piece C T))
    (h : ∀ q ∈ ps, q.thread ≠ a ∧ q.thread ≠ b) :
    Room mouth (s.swap choose a b) ps = Room mouth s ps :=
  List.map_congr_left fun q hq => Piece.third_unchanged mouth s choose a b q (h q hq).1 (h q hq).2

theorem Room.shaped {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (ps others : List (Piece C T))
    (A B : Piece C T) (fa fb : Bool)
    (h : ps.Perm (A.orient fa :: B.orient fb :: others)) :
    Energy (Room mouth s ps) =
      Energy (A.draw mouth s :: B.draw mouth s :: Room mouth s others) := by
  have H := h.map (Piece.draw mouth s)
  apply (Energy_perm H).trans
  apply Energy_perm_ordered
  simp only [Room, List.map_cons, Piece.draw_orient_ordered]
  exact List.Perm.refl _

/-- An explicit room's role in one selected shared subchain. An untouched room
does not touch either active piece; a middle room exchanges both endpoints of
the two active pieces via the two common corridor mouths; an endpoint room
exchanges one endpoint of an actually crossing pair, and both other slots are
fixed (or on unselected corridors). Orientation of either piece and room-list
order are immaterial. The third-slot hypothesis states physical slot
distinctness, rather than an assumed local energy inequality. -/
inductive RoomRole {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) :
    List (Piece C T) → Nat → Prop
  | untouched (ps : List (Piece C T))
      (h : ∀ q ∈ ps, (q.thread ≠ a ∧ q.thread ≠ b) ∨
        (Port.inert choose q.fromPort ∧ Port.inert choose q.toPort)) :
      RoomRole mouth s choose a b ps 0
  | middle {ps others : List (Piece C T)}
      (c d : Fin C) (sc sd fa fb : Bool)
      (hc : choose c = true) (hd : choose d = true)
      (shape : ps.Perm (Piece.orient fa ⟨a,.mouth c sc,.mouth d sd⟩ ::
                        Piece.orient fb ⟨b,.mouth c sc,.mouth d sd⟩ :: others))
      (hothers : ∀ q ∈ others, q.thread ≠ a ∧ q.thread ≠ b) :
      RoomRole mouth s choose a b ps 0
  | endpoint {ps others : List (Piece C T)}
      (c : Fin C) (sc fa fb : Bool) (u v : Port C)
      (hc : choose c = true) (hu : Port.inert choose u) (hv : Port.inert choose v)
      (shape : ps.Perm (Piece.orient fa ⟨a,.mouth c sc,u⟩ ::
                        Piece.orient fb ⟨b,.mouth c sc,v⟩ :: others))
      (hothers : ∀ q ∈ others, q.thread ≠ a ∧ q.thread ≠ b)
      (hCross : crossingCost
        (Port.resolve mouth s a (.mouth c sc),Port.resolve mouth s a u)
        (Port.resolve mouth s b (.mouth c sc),Port.resolve mouth s b v) = 1)
      (hsep : rawThirdSeparated
        [Port.resolve mouth s a (.mouth c sc), Port.resolve mouth s a u,
         Port.resolve mouth s b (.mouth c sc), Port.resolve mouth s b v]
        (Room mouth s others)) :
      RoomRole mouth s choose a b ps 1

theorem RoomRole.decrease {C T : Nat} {mouth : Fin C → Bool → Fin T → Nat}
    {s : LaneState C T} {choose : Fin C → Bool} {a b : Fin T}
    {ps : List (Piece C T)} {n : Nat} (h : RoomRole mouth s choose a b ps n) :
    Energy (Room mouth (s.swap choose a b) ps) + n ≤ Energy (Room mouth s ps) := by
  cases h with
  | untouched hs =>
    have H : Room mouth (s.swap choose a b) ps = Room mouth s ps := by
      apply List.map_congr_left
      intro q hq
      rcases hs q hq with (⟨ha,hb⟩ | ⟨hf,ht⟩)
      · exact Piece.third_unchanged mouth s choose a b q ha hb
      · exact Piece.inert_unchanged mouth s choose a b q hf ht
    simp [H]
  | middle c d sc sd fa fb hc hd hS hOthers =>
    rw [Room.shaped mouth s _ _ _ _ fa fb hS,
      Room.shaped mouth (s.swap choose a b) _ _ _ _ fa fb hS,
      Room.third_unchanged mouth s choose a b _ hOthers]
    obtain ⟨hca,hcb⟩ := chosen_mouths_swapped mouth s choose a b c sc hc
    obtain ⟨hda,hdb⟩ := chosen_mouths_swapped mouth s choose a b d sd hd
    simp only [Piece.draw,hca,hcb,hda,hdb,Nat.add_zero]
    exact Nat.le_of_eq (Energy_perm (List.Perm.swap _ _ _))
  | endpoint c sc fa fb u v hc hu hv hS hOthers hX hSep =>
    rw [Room.shaped mouth s _ _ _ _ fa fb hS,
      Room.shaped mouth (s.swap choose a b) _ _ _ _ fa fb hS,
      Room.third_unchanged mouth s choose a b _ hOthers]
    obtain ⟨hcA,hcB⟩ := chosen_mouths_swapped mouth s choose a b c sc hc
    simp only [Piece.draw,hcA,hcB,
      inert_slot_fixed mouth s choose a b a u hu,
      inert_slot_fixed mouth s choose a b b v hv]
    exact actual_endpoint_decreases _ _ _ _ _ hX hSep

/-- The selected shared subchain has two endpoint rooms; all other rooms are
explicitly marked untouched or middle. This certificate contains local itinerary
incidence data, not a local crossing count estimate. -/
inductive SubchainRole {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) :
    List (List (Piece C T)) → Nat → Prop
  | nil : SubchainRole mouth s choose a b [] 0
  | cons {r : List (Piece C T)} {rs : List (List (Piece C T))} {m n : Nat} :
      RoomRole mouth s choose a b r m → SubchainRole mouth s choose a b rs n →
      SubchainRole mouth s choose a b (r :: rs) (m+n)

theorem SubchainRole.global_decrease {C T : Nat} {mouth : Fin C → Bool → Fin T → Nat}
    {s : LaneState C T} {choose : Fin C → Bool} {a b : Fin T}
    {ps : List (List (Piece C T))} {n : Nat} (h : SubchainRole mouth s choose a b ps n) :
    ArrangementEnergy mouth ps (s.swap choose a b) + n ≤ ArrangementEnergy mouth ps s := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hFirst _ ih =>
    have H := hFirst.decrease
    simp only [ArrangementEnergy,GlobalEnergy,Rooms,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Simultaneous global minimization theorem at the room/corridor level:
actual lane retagging along a certificate of a common-chain patch cannot have
two crossing endpoint rooms. In particular no terminal labels or slots move. -/
theorem lane_minimizer_no_certified_crossing_chain {C T : Nat}
    (mouth : Fin C → Bool → Fin T → Nat) (pieces : List (List (Piece C T))) :
    ∃ s : LaneState C T,
      (∀ s', ArrangementEnergy mouth pieces s ≤ ArrangementEnergy mouth pieces s') ∧
      ∀ choose : Fin C → Bool, ∀ a b : Fin T, ¬ SubchainRole mouth s choose a b pieces 2 := by
  obtain ⟨s,hMin⟩ := lane_minimizer mouth pieces
  refine ⟨s,hMin,?_⟩
  intro choose a b h
  have H := h.global_decrease
  have hm := hMin (s.swap choose a b)
  omega

def chordSlots (cs : List Chord) : List Nat := cs.flatMap (fun p => [p.1,p.2])

theorem rawThirdSeparated_of_disjoint_slots (x u y v : Nat) (others : List Chord)
    (hN : ([x,u,y,v] ++ chordSlots others).Nodup) :
    rawThirdSeparated [x,u,y,v] others := by
  obtain ⟨_,hRs,hD⟩ := List.nodup_append.mp hN
  intro o ho
  have hoff : [o.1,o.2].Sublist (chordSlots others) := by
    obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp ho
    rw [chordSlots,he,List.flatMap_append,List.flatMap_cons]
    exact List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_right _ _)
  have hPair := hoff.nodup hRs
  have hOne := (List.nodup_cons.mp hPair).1
  refine ⟨fun h => hOne (List.mem_singleton.mpr h),?_⟩
  intro i hi
  exact ⟨hD i hi o.1 (List.mem_flatMap.mpr ⟨o,ho,List.mem_cons_self⟩),
    hD i hi o.2 (List.mem_flatMap.mpr ⟨o,ho,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

theorem Piece.orient_thread {C T : Nat} (q : Piece C T) (sign : Bool) :
    (q.orient sign).thread = q.thread := by
  cases sign <;> rfl

theorem Piece.orient_slots {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (q : Piece C T) (sign : Bool) :
    ([(q.orient sign |>.draw mouth s).1,(q.orient sign |>.draw mouth s).2] : List Nat).Perm
      [(q.draw mouth s).1,(q.draw mouth s).2] := by
  cases sign
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

theorem Room.shaped_slots {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (ps others : List (Piece C T))
    (A B : Piece C T) (fa fb : Bool)
    (h : ps.Perm (A.orient fa :: B.orient fb :: others)) :
    (chordSlots (Room mouth s ps)).Perm
      ([(A.draw mouth s).1,(A.draw mouth s).2,(B.draw mouth s).1,(B.draw mouth s).2] ++
        chordSlots (Room mouth s others)) := by
  have hh := (h.map (Piece.draw mouth s)).flatMap_right (fun p => [p.1,p.2])
  have ha := A.orient_slots mouth s fa
  have hb := B.orient_slots mouth s fb
  have ht := (ha.append hb).append_right (chordSlots (Room mouth s others))
  exact hh.trans (by
    simpa only [Room,chordSlots,List.map_cons,List.flatMap_cons,List.cons_append,
      List.nil_append] using ht)

theorem extraction_third_threads {C T : Nat} (ps others : List (Piece C T))
    (A B : Piece C T) (fa fb : Bool)
    (h : ps.Perm (A.orient fa :: B.orient fb :: others))
    (hThreads : (ps.map Piece.thread).Nodup) :
    ∀ q ∈ others, q.thread ≠ A.thread ∧ q.thread ≠ B.thread := by
  have H := (h.map Piece.thread).nodup_iff.mp hThreads
  simp only [List.map_cons,Piece.orient_thread] at H
  obtain ⟨hA,H⟩ := List.nodup_cons.mp H
  obtain ⟨hB,_⟩ := List.nodup_cons.mp H
  intro q hq
  have hq' : q.thread ∈ others.map Piece.thread := List.mem_map.mpr ⟨q,hq,rfl⟩
  exact ⟨fun e => hA (List.mem_cons_of_mem _ (e ▸ hq')),
    fun e => hB (e ▸ hq')⟩

/-- Slot and thread disjointness of a room suffice for building endpoint
certificates; the checking caller need not supply pairwise third-arc
conditions separately. -/
theorem endpoint_role_of_shapes {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (ps others : List (Piece C T))
    (c : Fin C) (sc fa fb : Bool) (u v : Port C)
    (hc : choose c = true) (hu : Port.inert choose u) (hv : Port.inert choose v)
    (hThreads : (ps.map Piece.thread).Nodup) (hSlots : (chordSlots (Room mouth s ps)).Nodup)
    (shape : ps.Perm (Piece.orient fa ⟨a,.mouth c sc,u⟩ ::
                        Piece.orient fb ⟨b,.mouth c sc,v⟩ :: others))
    (hX : crossingCost
        (Port.resolve mouth s a (.mouth c sc),Port.resolve mouth s a u)
        (Port.resolve mouth s b (.mouth c sc),Port.resolve mouth s b v) = 1) :
    RoomRole mouth s choose a b ps 1 := by
  refine .endpoint c sc fa fb u v hc hu hv shape
    (extraction_third_threads ps others _ _ _ _ shape hThreads) hX ?_
  apply rawThirdSeparated_of_disjoint_slots
  apply (Room.shaped_slots mouth s ps others _ _ _ _ shape).nodup_iff.mp hSlots

theorem middle_role_of_shapes {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (choose : Fin C → Bool) (a b : Fin T) (ps others : List (Piece C T))
    (c d : Fin C) (sc sd fa fb : Bool)
    (hc : choose c = true) (hd : choose d = true)
    (hThreads : (ps.map Piece.thread).Nodup)
    (shape : ps.Perm (Piece.orient fa ⟨a,.mouth c sc,.mouth d sd⟩ ::
                        Piece.orient fb ⟨b,.mouth c sc,.mouth d sd⟩ :: others)) :
    RoomRole mouth s choose a b ps 0 :=
  .middle c d sc sd fa fb hc hd shape (extraction_third_threads ps others _ _ _ _ shape hThreads)

def lookupPiece {C T : Nat} (t : Fin T) (pieces : List (Piece C T)) : Option (Piece C T) :=
  pieces.find? fun p => p.thread == t

def roomPairMeet {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat) (s : LaneState C T)
    (a b : Fin T) (pieces : List (Piece C T)) : Nat :=
  match lookupPiece a pieces, lookupPiece b pieces with
  | some A, some B => crossingCost (A.draw mouth s) (B.draw mouth s)
  | _, _ => 0

def pairMeetings {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat) (s : LaneState C T)
    (a b : Fin T) (pieces : List (List (Piece C T))) : Nat :=
  (pieces.map (roomPairMeet mouth s a b)).sum

/-- Actual crossing count conclusion when the route table provides a common
chain subpatch for every doubled pair. The premise concerns just slot
incidence; no number of intersections after rerouting is assumed. -/
theorem simultaneous_pair_bound {C T : Nat}
    (mouth : Fin C → Bool → Fin T → Nat) (pieces : List (List (Piece C T)))
    (routePatch : ∀ (s : LaneState C T) (a b : Fin T), a ≠ b →
      2 ≤ pairMeetings mouth s a b pieces →
      ∃ choose, SubchainRole mouth s choose a b pieces 2) :
    ∃ s : LaneState C T,
      (∀ s', ArrangementEnergy mouth pieces s ≤ ArrangementEnergy mouth pieces s') ∧
      ∀ a b : Fin T, a ≠ b → pairMeetings mouth s a b pieces ≤ 1 := by
  obtain ⟨s,hMin,hNo⟩ := lane_minimizer_no_certified_crossing_chain mouth pieces
  refine ⟨s,hMin,?_⟩
  intro a b hab
  by_cases h : 2 ≤ pairMeetings mouth s a b pieces
  · obtain ⟨choose,hh⟩ := routePatch s a b hab h
    exact (hNo choose a b hh).elim
  · omega

end Kuratowski.CorridorOrder

#print axioms Kuratowski.CorridorOrder.endpoint_energy_decreases

#print axioms Kuratowski.CorridorOrder.EnergyPatch.total_decrease
#print axioms Kuratowski.CorridorOrder.min_no_two_endpoints

#print axioms Kuratowski.CorridorOrder.actual_endpoint_decreases

#print axioms Kuratowski.CorridorOrder.RoomRole.decrease
#print axioms Kuratowski.CorridorOrder.lane_minimizer_no_certified_crossing_chain

#print axioms Kuratowski.CorridorOrder.endpoint_role_of_shapes
#print axioms Kuratowski.CorridorOrder.simultaneous_pair_bound
