import CorridorChain

/-! Consequences of the global lane minimum and mathematical boundary order.
No geometric no-meeting conclusion is used to prove an energy or parity claim. -/
namespace Kuratowski.CorridorOrder

open Kuratowski.AlternatingSlots

def StripChain.slice {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (start len : Nat)
    (h : start+(len+1)<n+2) : StripChain C R roomOf len where
  room i := chain.room ⟨start+i.val,by have := i.isLt; omega⟩
  strip j := chain.strip ⟨start+j.val,by have := j.isLt; omega⟩
  side j := chain.side ⟨start+j.val,by have := j.isLt; omega⟩
  roomInjective := by
    intro i j hh
    apply Fin.ext
    have H := congrArg Fin.val (chain.roomInjective _ _ hh)
    exact Nat.add_left_cancel H
  stripInjective := by
    intro i j hh
    apply Fin.ext
    have H := congrArg Fin.val (chain.stripInjective _ _ hh)
    exact Nat.add_left_cancel H
  left_room := by
    intro i
    exact chain.left_room ⟨start+i.val,by have := i.isLt; omega⟩
  right_room := by
    intro i
    exact chain.right_room ⟨start+i.val,by have := i.isLt; omega⟩

theorem StripChain.slice_bothTraverse {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (a b : Fin T) (hBoth : chain.bothTraverse board a b) (start len : Nat)
    (h : start+(len+1)<n+2) :
    (chain.slice start len h).bothTraverse board a b := by
  intro i t ht
  exact hBoth ⟨start+i.val,by have := i.isLt; omega⟩ t ht

/-- Two distinct crossing rooms anywhere along the shared path would give a
shorter shared subchain having those exact endpoints. -/
theorem StripChain.no_two_crossing_rooms {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (a b : Fin T), a ≠ b →
      sub.bothTraverse board a b →
      roomPairMeet mouth state a b (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state a b (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (a b : Fin T) (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (i j : Fin (n+2)) (hij : i ≠ j)
    (hi : roomPairMeet mouth state a b (board.room (chain.room i)) = 1)
    (hj : roomPairMeet mouth state a b (board.room (chain.room j)) = 1) : False := by
  have H (u v : Fin (n+2)) (hUV : u < v)
      (hu : roomPairMeet mouth state a b (board.room (chain.room u)) = 1)
      (hv : roomPairMeet mouth state a b (board.room (chain.room v)) = 1) : False := by
    let len := v.val-u.val-1
    have hEnd : u.val+(len+1)=v.val := by dsimp [len]; omega
    let sub := chain.slice u.val len (hEnd.symm ▸ v.isLt)
    have h0 : sub.room 0 = chain.room u := by
      change chain.room ⟨u.val+(0 : Fin (len+2)).val,_⟩ = _
      apply congrArg chain.room
      apply Fin.ext
      simp
    have hL : sub.room (Fin.last (len+1)) = chain.room v := by
      change chain.room ⟨u.val+(Fin.last (len+1)).val,_⟩ = _
      apply congrArg chain.room
      apply Fin.ext
      simpa only [Fin.val_last] using hEnd
    exact hNo len sub a b hab (chain.slice_bothTraverse board a b hBoth _ _ _)
      (h0.symm ▸ hu) (hL.symm ▸ hv)
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with h | h
  · exact H i j h hi hj
  · exact H j i h hj hi

theorem roomPairMeet_bounded {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (a b : Fin T) (ps : List (Piece C T)) :
    roomPairMeet mouth state a b ps ≤ 1 := by
  unfold roomPairMeet
  split
  · dsimp [crossingCost]
    split <;> omega
  · omega

theorem sum_binary_atMostOne {β : Type} (f : β → Nat) (xs : List β)
    (hN : xs.Nodup) (hSmall : ∀ x ∈ xs, f x ≤ 1)
    (hPair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → f u = 1 → f v = 1 → False) :
    (xs.map f).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    obtain ⟨hx,hys⟩ := List.nodup_cons.mp hN
    have HA := hSmall x List.mem_cons_self
    have HB := ih hys (fun y hy => hSmall y (List.mem_cons_of_mem _ hy))
      (fun u hu v hv => hPair u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    by_cases h0 : f x = 0
    · simpa [h0] using HB
    · have h1 : f x = 1 := by omega
      have hz : (ys.map f).sum = 0 := by
        have zeroSum (l : List β) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
          induction l with
          | nil => rfl
          | cons a rs hi => simp [hi]
        have htz (v : β) (hv : v ∈ ys) : f v = 0 := by
          have H1 := hSmall v (List.mem_cons_of_mem _ hv)
          have H2 : f v ≠ 1 := fun H => hPair x List.mem_cons_self v
            (List.mem_cons_of_mem _ hv) (fun h => hx (h.symm ▸ hv)) h1 H
          omega
        rw [List.map_congr_left htz]
        exact zeroSum ys
      simp [h1,hz]

def StripChain.meetings {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T) (a b : Fin T) : Nat :=
  ((List.finRange (n+2)).map
    (fun i => roomPairMeet mouth state a b (board.room (chain.room i)))).sum

theorem StripChain.meetings_atMostOne {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (a b : Fin T), a ≠ b →
      sub.bothTraverse board a b →
      roomPairMeet mouth state a b (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state a b (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (a b : Fin T) (hab : a ≠ b) (hBoth : chain.bothTraverse board a b) :
    chain.meetings board mouth state a b ≤ 1 := by
  apply sum_binary_atMostOne _ _ (List.nodup_finRange _)
  · exact fun i _ => roomPairMeet_bounded mouth state a b _
  · intro i _ j _ hij hi hj
    exact chain.no_two_crossing_rooms board mouth state hNo a b hab hBoth i j hij hi hj

/-- Change which unoccupied cut begins the enumeration of a circular room. -/
def cutShift (size cut slot : Nat) : Nat :=
  if cut ≤ slot then slot-cut else size+slot-cut

theorem cutShift_injective_on (size cut x y : Nat)
    (hx : x < size) (hy : y < size) (hc : cut ≤ size)
    (h : cutShift size cut x = cutShift size cut y) : x = y := by
  by_cases h₁ : cut ≤ x <;> by_cases h₂ : cut ≤ y <;>
    simp [cutShift,h₁,h₂] at h <;> omega

def circularBetween (l r x : Nat) : Prop :=
  (l < x ∧ x < r) ∨ (r < l ∧ (l < x ∨ x < r))

theorem arc_circularBetween (l r x : Nat) : arc l r x ↔ circularBetween l r x := by
  by_cases h : l ≤ r <;> simp [arc,circularBetween,h] <;> omega

/-- Which side of an ordered chord another port lies on is invariant under
rotating the cut, including degenerate equalities at the three ports. -/
theorem cutShift_arc (size cut l r x : Nat)
    (hl : l < size) (hr : r < size) (hx : x < size) (hcut : cut ≤ size) :
    arc (cutShift size cut l) (cutShift size cut r) (cutShift size cut x) ↔ arc l r x := by
  rw [arc_circularBetween, arc_circularBetween]
  by_cases h₁ : cut ≤ l <;> by_cases h₂ : cut ≤ r <;> by_cases h₃ : cut ≤ x <;>
    simp [circularBetween,cutShift,h₁,h₂,h₃] <;> omega

theorem crossBit_comm (a b : Bool) : crossBit a b = crossBit b a := by
  cases a <;> cases b <;> rfl

theorem cross_flip_left (a b : Nat) (f : Chord) : cross (a,b) f = cross (b,a) f :=
  crossBit_comm _ _

theorem cross_flip_right (a b c d : Nat) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cross (a,b) (c,d) = cross (a,b) (d,c) := by
  have H1 : decide (arc d c a) = decide (¬ arc c d a) :=
    decide_eq_decide.mpr (arc_reverse_iff c d a hcd hac had)
  have H2 : decide (arc d c b) = decide (¬ arc c d b) :=
    decide_eq_decide.mpr (arc_reverse_iff c d b hcd hbc hbd)
  change crossBit (decide (arc c d a)) (decide (arc c d b)) =
    crossBit (decide (arc d c a)) (decide (arc d c b))
  rw [H1,H2]
  simpa only [decide_not] using (crossBit_neg (decide (arc c d a)) (decide (arc c d b))).symm

theorem crossingCost_eq_arc_any (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    crossingCost (a,b) (c,d) = cross (a,b) (c,d) := by
  rcases Nat.lt_or_gt_of_ne hab with hab' | hab'
  · rcases Nat.lt_or_gt_of_ne hcd with hcd' | hcd'
    · exact crossingCost_eq_arc hab' hcd' hac had hbc hbd
    · rw [crossingCost_flip_right c d (a,b), cross_flip_right a b c d hcd hac had hbc hbd]
      exact crossingCost_eq_arc hab' hcd' had hac hbd hbc
  · rcases Nat.lt_or_gt_of_ne hcd with hcd' | hcd'
    · rw [crossingCost_flip_left a b (c,d), cross_flip_left a b (c,d)]
      exact crossingCost_eq_arc hab' hcd' hbc hbd hac had
    · rw [crossingCost_flip_left a b (c,d), cross_flip_left a b (c,d),
        crossingCost_flip_right c d (b,a), cross_flip_right b a c d hcd hbc hbd hac had]
      exact crossingCost_eq_arc hab' hcd' hbd hbc had hac

def separateFour (a b c d : Nat) : Prop :=
  a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- Numeric alternating-endpoint count does not depend on which boundary cut
was used to read the four slots. -/
theorem crossingCost_cutShift (size cut a b c d : Nat)
    (ha : a < size) (hb : b < size) (hc : c < size) (hd : d < size)
    (hcut : cut ≤ size) (hSep : separateFour a b c d) :
    crossingCost (cutShift size cut a,cutShift size cut b)
      (cutShift size cut c,cutShift size cut d) = crossingCost (a,b) (c,d) := by
  obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := hSep
  have H {u v : Nat} (hu : u<size) (hv : v<size) (h : u≠v) :
      cutShift size cut u ≠ cutShift size cut v :=
    fun e => h (cutShift_injective_on size cut u v hu hv hcut e)
  rw [crossingCost_eq_arc_any _ _ _ _ (H ha hb hab) (H hc hd hcd)
      (H ha hc hac) (H ha hd had) (H hb hc hbc) (H hb hd hbd),
      crossingCost_eq_arc_any _ _ _ _ hab hcd hac had hbc hbd]
  change crossBit (decide (arc _ _ _)) (decide (arc _ _ _)) =
      crossBit (decide (arc c d a)) (decide (arc c d b))
  rw [show decide (arc (cutShift size cut c) (cutShift size cut d) (cutShift size cut a)) =
      decide (arc c d a) from decide_eq_decide.mpr (cutShift_arc size cut c d a hc hd ha hcut),
    show decide (arc (cutShift size cut c) (cutShift size cut d) (cutShift size cut b)) =
      decide (arc c d b) from decide_eq_decide.mpr (cutShift_arc size cut c d b hc hd hb hcut)]

/-- A room cut separating its two port blocks. Read the first block along
the oriented boundary and the second in reverse. The room crossing is the
change of the relative order bit. -/
structure PairBlock where
  size : Nat
  cut : Nat
  entryA : Nat
  entryB : Nat
  exitA : Nat
  exitB : Nat
  boundedA : entryA < size
  boundedB : entryB < size
  boundedC : exitA < size
  boundedD : exitB < size
  cutBound : cut ≤ size
  separated : separateFour entryA exitA entryB exitB
  nearA_farB : cutShift size cut entryA < cutShift size cut exitB
  nearB_farA : cutShift size cut entryB < cutShift size cut exitA
  nearB_farB : cutShift size cut entryB < cutShift size cut exitB

def PairBlock.entryOrder (r : PairBlock) : Bool :=
  decide (cutShift r.size r.cut r.entryA < cutShift r.size r.cut r.entryB)

def PairBlock.exitOrder (r : PairBlock) : Bool :=
  decide (cutShift r.size r.cut r.exitB < cutShift r.size r.cut r.exitA)

def PairBlock.roomCount (r : PairBlock) : Nat :=
  crossingCost (r.entryA,r.exitA) (r.entryB,r.exitB)

theorem PairBlock.count_eq_order_change (r : PairBlock) :
    r.roomCount = crossBit r.entryOrder r.exitOrder := by
  let a := cutShift r.size r.cut r.entryA
  let b := cutShift r.size r.cut r.entryB
  let c := cutShift r.size r.cut r.exitA
  let d := cutShift r.size r.cut r.exitB
  obtain ⟨hac,hbd,hab,had,hcb,hcd⟩ := r.separated
  have H {u v : Nat} (hu : u<r.size) (hv : v<r.size) (h : u≠v) :
      cutShift r.size r.cut u ≠ cutShift r.size r.cut v :=
    fun e => h (cutShift_injective_on r.size r.cut u v hu hv r.cutBound e)
  have heq : r.roomCount = crossingCost (a,c) (b,d) :=
    (crossingCost_cutShift _ _ _ _ _ _ r.boundedA r.boundedC r.boundedB r.boundedD
      r.cutBound r.separated).symm
  rw [heq, crossingCost_eq_arc_any a c b d (H r.boundedA r.boundedC hac)
      (H r.boundedB r.boundedD hbd) (H r.boundedA r.boundedB hab)
      (H r.boundedA r.boundedD had) (H r.boundedC r.boundedB hcb)
      (H r.boundedC r.boundedD hcd)]
  exact two_blocks_cross a b c d (H r.boundedA r.boundedB hab)
    (H r.boundedC r.boundedD hcd) r.nearA_farB r.nearB_farA r.nearB_farB

/-- Orientation of the same two track ranks at opposite strip mouths.
The maps are the actual room boundary coordinates after the local cut. -/
def Increasing (f : Nat → Nat) : Prop := ∀ i j, i < j → f i < f j
def Decreasing (f : Nat → Nat) : Prop := ∀ i j, i < j → f j < f i

theorem facing_mouth_order (left right : Nat → Nat) (a b : Nat)
    (hab : a ≠ b)
    (h : (Increasing left ∧ Decreasing right) ∨ (Decreasing left ∧ Increasing right)) :
    decide (left b < left a) = decide (right a < right b) := by
  apply decide_eq_decide.mpr
  rcases Nat.lt_or_gt_of_ne hab with (hord | hord) <;> rcases h with (⟨hl,hr⟩ | ⟨hl,hr⟩)
  · have H := hl a b hord
    have H' := hr a b hord
    omega
  · have H := hl a b hord
    have H' := hr a b hord
    omega
  · have H := hl b a hord
    have H' := hr b a hord
    omega
  · have H := hl b a hord
    have H' := hr b a hord
    omega

/-- Two consecutive room blocks are glued along two ordered mouths of a
literal strip. The ranks are the same at both mouths and their oriented
boundary coordinates face each other. -/
structure Facing (l r : PairBlock) : Prop where
  ranks_and_mouths :
    ∃ (a b : Nat) (left right : Nat → Nat), a ≠ b ∧
      cutShift l.size l.cut l.exitA = left a ∧ cutShift l.size l.cut l.exitB = left b ∧
      cutShift r.size r.cut r.entryA = right a ∧ cutShift r.size r.cut r.entryB = right b ∧
      ((Increasing left ∧ Decreasing right) ∨ (Decreasing left ∧ Increasing right))

theorem Facing.order_matches {l r : PairBlock} (h : Facing l r) :
    l.exitOrder = r.entryOrder := by
  obtain ⟨a,b,left,right,hne,heA,heB,hiA,hiB,hFacing⟩ := h.ranks_and_mouths
  unfold PairBlock.exitOrder PairBlock.entryOrder
  rw [heA,heB,hiA,hiB]
  exact facing_mouth_order left right a b hne hFacing

inductive PairBlockChain : Bool → List PairBlock → Bool → Prop
  | nil (s : Bool) : PairBlockChain s [] s
  | cons (block : PairBlock) {rest : List PairBlock} {finish : Bool} :
      PairBlockChain block.exitOrder rest finish →
      PairBlockChain block.entryOrder (block :: rest) finish

theorem crossBit_add_mod (a b c : Bool) :
    (crossBit a b + crossBit b c) % 2 = crossBit a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem PairBlockChain.parity {s f : Bool} {rs : List PairBlock}
    (chain : PairBlockChain s rs f) : ((rs.map PairBlock.roomCount).sum) % 2 = crossBit s f := by
  induction chain with
  | nil s => simp [crossBit]
  | cons block h ih =>
    simp only [List.map_cons, List.sum_cons, PairBlock.count_eq_order_change]
    rw [Nat.add_mod, ih]
    simpa [Nat.add_mod] using crossBit_add_mod block.entryOrder block.exitOrder _

theorem indexed_chain_of_matches (n : Nat) (blocks : Fin (n+1) → PairBlock)
    (h : ∀ i : Fin n, (blocks i.castSucc).exitOrder = (blocks i.succ).entryOrder) :
    PairBlockChain (blocks 0).entryOrder ((List.finRange (n+1)).map blocks)
      (blocks (Fin.last n)).exitOrder := by
  induction n with
  | zero =>
    exact .cons _ (.nil _)
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map]
    apply PairBlockChain.cons
    have h0 := h 0
    rw [Fin.castSucc_zero] at h0
    rw [h0]
    have hn (i : Fin n) : (blocks i.castSucc.succ).exitOrder = (blocks i.succ.succ).entryOrder := by
      exact h i.succ
    exact ih (fun i => blocks i.succ) hn

def SameChord (u v : Chord) : Prop := u = v ∨ u = (v.2,v.1)

theorem crossingCost_same_chord {u u' v v' : Chord}
    (hu : SameChord u u') (hv : SameChord v v') :
    crossingCost u v = crossingCost u' v' := by
  cases hu with
  | inl he =>
    subst u
    cases hv with
    | inl he => subst v; rfl
    | inr he => subst v; exact crossingCost_flip_right _ _ _
  | inr he =>
    subst u
    cases hv with
    | inl he => subst v; exact crossingCost_flip_left _ _ _
    | inr he =>
      subst v
      rw [crossingCost_flip_left u'.2 u'.1 (v'.2,v'.1)]
      exact crossingCost_flip_right _ _ _

/-- Each ordered block is backed by the actual two room chords obtained from
the finite lane state, up to reading a chord in either direction. -/
structure RoomReading {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (a b : Fin T) (ps : List (Piece C T)) where
  block : PairBlock
  first : Piece C T
  second : Piece C T
  firstFound : lookupPiece a ps = some first
  secondFound : lookupPiece b ps = some second
  firstSlots : SameChord (first.draw mouth state) (block.entryA,block.exitA)
  secondSlots : SameChord (second.draw mouth state) (block.entryB,block.exitB)

theorem RoomReading.actual_count {C T : Nat} {mouth : Fin C → Bool → Fin T → Nat}
    {state : LaneState C T} {a b : Fin T} {ps : List (Piece C T)}
    (r : RoomReading mouth state a b ps) :
    roomPairMeet mouth state a b ps = r.block.roomCount := by
  simp only [roomPairMeet,r.firstFound,r.secondFound,PairBlock.roomCount]
  exact crossingCost_same_chord r.firstSlots r.secondSlots

structure StripChain.Readings {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T) (a b : Fin T) where
  ordered : ∀ i : Fin (n+2), RoomReading mouth state a b (board.room (chain.room i))
  facing : ∀ i : Fin (n+1), Facing (ordered i.castSucc).block (ordered i.succ).block

def StripChain.Readings.firstBit {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b) : Bool := (read.ordered 0).block.entryOrder

def StripChain.Readings.lastBit {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b) : Bool :=
  (read.ordered (Fin.last (n+1))).block.exitOrder

theorem StripChain.Readings.parity {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b) :
    chain.meetings board mouth state a b % 2 = crossBit read.firstBit read.lastBit := by
  let bs := fun i : Fin (n+2) => (read.ordered i).block
  have H := indexed_chain_of_matches (n+1) bs (fun i => (read.facing i).order_matches)
  exact by
    have H' := H.parity
    simp only [List.map_map] at H'
    have hMap : ((List.finRange (n+2)).map (fun i => roomPairMeet mouth state a b
        (board.room (chain.room i)))) = (List.finRange (n+2)).map (PairBlock.roomCount ∘ bs) :=
      List.map_congr_left (fun i _ => (read.ordered i).actual_count)
    unfold StripChain.meetings StripChain.Readings.firstBit StripChain.Readings.lastBit
    rw [hMap]
    exact H'

/-- The order parity gives the exact number of crossings in the selected
single global minimizer, not merely a local drawing prescribed independently. -/
theorem StripChain.Readings.meetings_eq_order_change
    {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (p q : Fin T), p ≠ q →
      sub.bothTraverse board p q →
      roomPairMeet mouth state p q (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state p q (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (hab : a ≠ b) (hBoth : chain.bothTraverse board a b) :
    chain.meetings board mouth state a b = crossBit read.firstBit read.lastBit := by
  have H1 := chain.meetings_atMostOne board mouth state hNo a b hab hBoth
  have H2 := read.parity
  omega

/-- A strictly nested local pair has no meeting, directly from boundary
alternation, independently of any lane assignment. -/
theorem nested_local_arcs_no_meeting (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    crossingCost (a,d) (b,c) = 0 := by
  have had : a < d := by omega
  have H : ¬ directAlt a d b c := by unfold directAlt; omega
  simp [crossingCost,orderedChord_of_lt had,orderedChord_of_lt hbc,H]

theorem disjoint_intervals_no_meeting (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    crossingCost (a,b) (c,d) = 0 := by
  have H : ¬ directAlt a b c d := by unfold directAlt; omega
  simp [crossingCost,orderedChord_of_lt hab,orderedChord_of_lt hcd,H]

/-- Rotating a cut does not change the strictly nested case. -/
theorem nested_after_cut_no_meeting (size cut a b c d : Nat)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d<size) (hcut : cut ≤ size) :
    crossingCost (cutShift size cut a,cutShift size cut d)
      (cutShift size cut b,cutShift size cut c) = 0 := by
  have hSep : separateFour a d b c := by unfold separateFour; omega
  rw [crossingCost_cutShift _ _ _ _ _ _ (by omega) hd (by omega) (by omega) hcut hSep]
  exact nested_local_arcs_no_meeting a b c d hab hbc hcd

/-- Absence of a common room is sufficient for a forbidden pair, as for
the disjoint routes in K3,3 mode I and one far endpoint case in mode II. -/
theorem pairMeetings_zero_of_no_common_room {C T : Nat}
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (a b : Fin T) (ps : List (List (Piece C T)))
    (h : ∀ r ∈ ps, lookupPiece a r = none ∨ lookupPiece b r = none) :
    pairMeetings mouth state a b ps = 0 := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    have H := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h0 : roomPairMeet mouth state a b r = 0 := by
      rcases h r List.mem_cons_self with (hA | hB)
      · simp [roomPairMeet,hA]
      · simp only [roomPairMeet,hB]
        split <;> first | contradiction | rfl
    simp only [pairMeetings,List.map_cons,List.sum_cons,h0,Nat.zero_add]
    exact H

/-- Matched source-contour and target port orders force no meetings of the
arrivals. The order hypothesis concerns slots, not geometrical intersections.
This also covers the identically directed, equal-terminals case. -/
theorem StripChain.Readings.ordered_arrivals_no_meeting
    {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (p q : Fin T), p ≠ q →
      sub.bothTraverse board p q →
      roomPairMeet mouth state p q (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state p q (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (sourceA sourceB targetA targetB : Nat)
    (hStart : read.firstBit = decide (sourceA < sourceB))
    (hEnd : read.lastBit = decide (targetA < targetB))
    (hOrdered : sourceA < sourceB ↔ targetA < targetB) :
    chain.meetings board mouth state a b = 0 := by
  have HBit : decide (sourceA < sourceB) = decide (targetA < targetB) :=
    decide_eq_decide.mpr hOrdered
  rw [read.meetings_eq_order_change hNo hab hBoth,hStart,hEnd,HBit]
  simp [crossBit]

/-- The order on the four slots on the actual disk glued along a chain suffices:
the count in the minimizing drawing is equal to the crossing count of the
single two chords representing these glued boundary endpoints. -/
theorem StripChain.Readings.glued_boundary_count
    {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (p q : Fin T), p ≠ q →
      sub.bothTraverse board p q →
      roomPairMeet mouth state p q (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state p q (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (glued : PairBlock) (hStart : read.firstBit = glued.entryOrder)
    (hEnd : read.lastBit = glued.exitOrder) :
    chain.meetings board mouth state a b = glued.roomCount := by
  rw [read.meetings_eq_order_change hNo hab hBoth,hStart,hEnd,glued.count_eq_order_change]

/-- Canonical encoding of the nonalternating boundary order A,A,B,B, with
entries A,B at the first and fourth slots, and exits A,B at the second and
third slots. Cut at the fourth slot so the entries are one block. -/
def adjacentBoundary (size x y z t : Nat) (hxy : x<y) (hyz : y<z) (hzt : z<t) (ht : t<size) :
    PairBlock where
  size := size
  cut := t
  entryA := x
  entryB := t
  exitA := y
  exitB := z
  boundedA := by omega
  boundedB := ht
  boundedC := by omega
  boundedD := by omega
  cutBound := by omega
  separated := by unfold separateFour; omega
  nearA_farB := by
    have h₁ : ¬ t ≤ x := by omega
    have h₂ : ¬ t ≤ z := by omega
    simp [cutShift,h₁,h₂]
    omega
  nearB_farA := by
    have h : ¬ t ≤ y := by omega
    simp [cutShift,h]
    omega
  nearB_farB := by
    have h : ¬ t ≤ z := by omega
    simp [cutShift,h]
    omega

/-- Actual forbidden common-disk order used in mode-II E2 and F2:
for E2 read (0,p,3,q), with A endpoints (0,p); for F2 read
(0,3_{mathrm{out}},3_{mathrm{in}},q), with A endpoints
(0,3_{mathrm{out}}). Any outward/arrival ordering that supplies these
four glued slots with the displayed order bits forces no intersection. -/
theorem StripChain.Readings.e2_f2_adjacent_boundary_zero
    {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    {chain : StripChain C R roomOf n} {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T} {a b : Fin T}
    (read : chain.Readings board mouth state a b)
    (hNo : ∀ (k : Nat) (sub : StripChain C R roomOf k) (p q : Fin T), p ≠ q →
      sub.bothTraverse board p q →
      roomPairMeet mouth state p q (board.room (sub.room 0)) = 1 →
      roomPairMeet mouth state p q (board.room (sub.room (Fin.last (k+1)))) = 1 → False)
    (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (size x y z t : Nat) (hxy : x<y) (hyz : y<z) (hzt : z<t) (ht : t<size)
    (hStart : read.firstBit = (adjacentBoundary size x y z t hxy hyz hzt ht).entryOrder)
    (hEnd : read.lastBit = (adjacentBoundary size x y z t hxy hyz hzt ht).exitOrder) :
    chain.meetings board mouth state a b = 0 := by
  rw [read.glued_boundary_count hNo hab hBoth _ hStart hEnd]
  change crossingCost (x,y) (t,z) = 0
  rw [crossingCost_flip_right t z (x,y)]
  exact disjoint_intervals_no_meeting x y z t hxy hyz hzt

end Kuratowski.CorridorOrder

#print axioms Kuratowski.CorridorOrder.StripChain.meetings_atMostOne

#print axioms Kuratowski.CorridorOrder.crossingCost_cutShift
#print axioms Kuratowski.CorridorOrder.PairBlock.count_eq_order_change

#print axioms Kuratowski.CorridorOrder.StripChain.Readings.parity

#print axioms Kuratowski.CorridorOrder.StripChain.Readings.ordered_arrivals_no_meeting
#print axioms Kuratowski.CorridorOrder.StripChain.Readings.e2_f2_adjacent_boundary_zero
