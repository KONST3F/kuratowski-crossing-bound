
import CorridorParity

/-! One lane assignment, simultaneous finite crossing budgets. A board
records actual room pieces and permanent slot ranks. The route and geometry
certificates input below specify support and relative boundary orders only;
their constructors never assert the desired number of meetings. -/
namespace Kuratowski.RoutingCertificate

open CorridorOrder AlternatingSlots

variable {C T R : Nat} {roomOf : Fin C → Bool → Fin R}

def rooms (board : RoutingBoard C T R roomOf) : List (List (Piece C T)) :=
  (List.finRange R).map board.room

def Covers (board : RoutingBoard C T R roomOf) (a b : Fin T) (u : List (Fin R)) : Prop :=
  ∀ r, r ∉ u → lookupPiece a (board.room r) = none ∨ lookupPiece b (board.room r) = none

def chainRooms {n : Nat} (chain : StripChain C R roomOf n) : List (Fin R) :=
  (List.finRange (n+2)).map chain.room

theorem chainRooms_nodup {n : Nat} (chain : StripChain C R roomOf n) :
    (chainRooms chain).Nodup := by
  rw [chainRooms,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_finRange _)
  intro x y h he
  exact h (chain.roomInjective x y he)

theorem sum_filter_support {β : Type} (f : β → Nat) (keep : β → Bool) (l : List β)
    (h : ∀ x ∈ l, keep x = false → f x = 0) :
    (l.map f).sum = ((l.filter keep).map f).sum := by
  induction l with
  | nil => rfl
  | cons a rs ih =>
    have H := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases e : keep a
    · simp [e,h a List.mem_cons_self e,H]
    · simp [e,H]

theorem pairMeetings_supported (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (a b : Fin T) (u : List (Fin R)) (hN : u.Nodup) (hCover : Covers board a b u) :
    pairMeetings mouth state a b (rooms board) =
      (u.map fun r => roomPairMeet mouth state a b (board.room r)).sum := by
  let f := fun r => roomPairMeet mouth state a b (board.room r)
  let all := List.finRange R
  let keep := fun r : Fin R => u.contains r
  have H (r : Fin R) (_ : r ∈ all) (hE : keep r = false) : f r = 0 := by
    have hr : r ∉ u := by
      intro h
      have hh := List.contains_iff_mem.mpr h
      exact Bool.noConfusion (hE.symm.trans hh)
    obtain (h | h) := hCover r hr
    · simp [f,roomPairMeet,h]
    · simp only [f,roomPairMeet,h]
      split <;> first | contradiction | rfl
  have hP : (all.filter keep).Perm u := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist (p:=keep)).nodup
      (List.nodup_finRange R)) hN).mpr
    intro x
    simp [keep,List.mem_filter]
  change ((all.map board.room).map (roomPairMeet mouth state a b)).sum =
    (u.map f).sum
  rw [List.map_map]
  exact (sum_filter_support f keep all H).trans (sum_map_perm _ hP)

def NoDoubledChain (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T) : Prop :=
  ∀ (k : Nat) (chain : StripChain C R roomOf k) (a b : Fin T), a ≠ b →
    chain.bothTraverse board a b →
    roomPairMeet mouth state a b (board.room (chain.room 0)) = 1 →
    roomPairMeet mouth state a b (board.room (chain.room (Fin.last (k+1)))) = 1 → False

def CanChooseRooms (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T) : Prop :=
  board.slotsInjective mouth state

theorem pairMeetings_chain {n : Nat} (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (a b : Fin T) (chain : StripChain C R roomOf n)
    (hCover : Covers board a b (chainRooms chain)) :
    pairMeetings mouth state a b (rooms board) =
      chain.meetings board mouth state a b := by
  have H := pairMeetings_supported board mouth state a b _ (chainRooms_nodup chain) hCover
  simpa only [chainRooms,StripChain.meetings,List.map_map,Function.comp_def] using H

/-- Two local chords are specified by their actual endpoint slots in the
current lane state, without choosing the direction in which each is read. -/
structure LocalSlots (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (a b : Fin T) (r : Fin R) where
  first : Piece C T
  second : Piece C T
  firstFound : lookupPiece a (board.room r) = some first
  secondFound : lookupPiece b (board.room r) = some second
  firstEnds : Chord
  secondEnds : Chord
  firstSlots : SameChord (first.draw mouth state) firstEnds
  secondSlots : SameChord (second.draw mouth state) secondEnds

theorem LocalSlots.count {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {state : LaneState C T}
    {a b : Fin T} {r : Fin R} (slot : LocalSlots board mouth state a b r) :
    roomPairMeet mouth state a b (board.room r) =
      crossingCost slot.firstEnds slot.secondEnds := by
  rw [roomPairMeet,slot.firstFound,slot.secondFound]
  exact crossingCost_same_chord slot.firstSlots slot.secondSlots

def OpenInterval (a b c : Nat) : Prop :=
  (a<c ∧ c<b) ∨ (b<c ∧ c<a)

theorem side_cluster_zero (lo hi a b c d : Nat)
    (hSep : separateFour a b c d)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hc : c < lo ∨ hi ≤ c) (hd : d < lo ∨ hi ≤ d) :
    crossingCost (a,b) (c,d)=0 := by
  unfold separateFour at hSep
  obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := hSep
  simp only [crossingCost,orderedChord,directAlt]
  by_cases h₁ : a ≤ b <;> by_cases h₂ : c ≤ d <;>
    simp [Nat.min_def,Nat.max_def,h₁,h₂] <;> omega

/-- Local boundary patterns of the actual room slots: ordinary protected
notches, nested intervals, or the exceptional K5 terminal side. -/
inductive LocalPattern : Chord → Chord → Prop
  | nested (x y z t : Nat) (h1 : x < y) (h2 : y < z) (h3 : z < t) :
      LocalPattern (x,t) (y,z)
  | disjoint (x y z t : Nat) (h1 : x < y) (h2 : y < z) (h3 : z < t) :
      LocalPattern (x,y) (z,t)
  | sideCluster (lo hi a b c d : Nat) (hSep : separateFour a b c d)
      (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
      (hc : c < lo ∨ hi ≤ c) (hd : d < lo ∨ hi ≤ d) :
      LocalPattern (a,b) (c,d)

theorem LocalPattern.zero {first second : Chord} (h : LocalPattern first second) :
    crossingCost first second = 0 := by
  cases h with
  | nested a b c d hab hbc hcd => exact nested_local_arcs_no_meeting a b c d hab hbc hcd
  | disjoint a b c d hab hbc hcd => exact disjoint_intervals_no_meeting a b c d hab hbc hcd
  | sideCluster lo hi a b c d hSep ha hb hc hd =>
    exact side_cluster_zero lo hi a b c d hSep ha hb hc hd

def PatternAt (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (a b : Fin T) (r : Fin R) : Prop :=
  ∀ state, ∃ slot : LocalSlots board mouth state a b r, LocalPattern slot.firstEnds slot.secondEnds

theorem PatternAt.zero {board : RoutingBoard C T R roomOf} {mouth : Fin C → Bool → Fin T → Nat}
    {a b : Fin T} {r : Fin R} (h : PatternAt board mouth a b r) (s : LaneState C T) :
    roomPairMeet mouth s a b (board.room r) = 0 := by
  obtain ⟨slot,ok⟩ := h s
  exact slot.count.trans ok.zero

/-- Each pair of actual itineraries has no common room, one room, one common
strip chain, or the two split-cube terminal rooms (with one local slot
exclusion). The catalogue is a certificate about physical route support. -/
inductive PairPlan (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (a b : Fin T) : Prop
  | empty (h : Covers board a b []) : PairPlan board mouth a b
  | one (r : Fin R) (h : Covers board a b [r]) : PairPlan board mouth a b
  | chain (n : Nat) (path : StripChain C R roomOf n)
      (hLive : path.bothTraverse board a b) (h : Covers board a b (chainRooms path)) :
      PairPlan board mouth a b
  | splitCube (r terminal : Fin R) (hr : r ≠ terminal)
      (h : Covers board a b [r,terminal]) (hPort : PatternAt board mouth a b terminal) :
      PairPlan board mouth a b

theorem PairPlan.bound {board : RoutingBoard C T R roomOf} {mouth : Fin C → Bool → Fin T → Nat}
    {a b : Fin T} (plan : PairPlan board mouth a b) (state : LaneState C T)
    (hab : a ≠ b) (hNo : NoDoubledChain board mouth state) :
    pairMeetings mouth state a b (rooms board) ≤ 1 := by
  cases plan with
  | empty h =>
    rw [pairMeetings_supported board mouth state a b [] List.Pairwise.nil h]
    exact Nat.zero_le _
  | one r h =>
    rw [pairMeetings_supported board mouth state a b _ (by simp) h]
    simpa using roomPairMeet_bounded mouth state a b (board.room r)
  | chain n path hLive h =>
    rw [pairMeetings_chain board mouth state a b path h]
    exact path.meetings_atMostOne board mouth state hNo a b hab hLive
  | splitCube r terminal hr h hPort =>
    rw [pairMeetings_supported board mouth state a b _ (by simp [hr]) h]
    simpa [hPort.zero state] using roomPairMeet_bounded mouth state a b (board.room r)

structure AlignedRead {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {n : Nat}
    (chain : StripChain C R roomOf n) (state : LaneState C T) (a b : Fin T) where
  read : chain.Readings board mouth state a b
  sourceA : Nat
  sourceB : Nat
  targetA : Nat
  targetB : Nat
  sourceActual : read.firstBit = decide (sourceA < sourceB)
  targetActual : read.lastBit = decide (targetA < targetB)
  order : sourceA < sourceB ↔ targetA < targetB

structure AdjacentRead {board : RoutingBoard C T R roomOf}
    {mouth : Fin C → Bool → Fin T → Nat} {n : Nat}
    (chain : StripChain C R roomOf n) (state : LaneState C T) (a b : Fin T) where
  read : chain.Readings board mouth state a b
  size : Nat
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  hxy : x < y
  hyz : y < z
  hzt : z < t
  ht : t < size
  sourceActual : read.firstBit = (adjacentBoundary size x y z t hxy hyz hzt ht).entryOrder
  targetActual : read.lastBit = (adjacentBoundary size x y z t hxy hyz hzt ht).exitOrder

/-- Every named no-meeting claim is realized by one of these exact slot
plans. Nested/local includes protected end groups, and adjacent includes
both orders (0,p,3,q) (E2) and (0,out,in,q) (F2), as well as reflections. -/
inductive NoMeetPlan (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (a b : Fin T) : Prop
  | none (h : Covers board a b []) : NoMeetPlan board mouth a b
  | singleRoom (r : Fin R) (h : Covers board a b [r]) (pattern : PatternAt board mouth a b r) :
      NoMeetPlan board mouth a b
  | arrivals (n : Nat) (path : StripChain C R roomOf n)
      (hLive : path.bothTraverse board a b) (h : Covers board a b (chainRooms path))
      (pattern : ∀ s, Nonempty (@AlignedRead C T R roomOf board mouth n path s a b)) :
      NoMeetPlan board mouth a b
  | adjacent (n : Nat) (path : StripChain C R roomOf n)
      (hLive : path.bothTraverse board a b) (h : Covers board a b (chainRooms path))
      (pattern : ∀ s, Nonempty (@AdjacentRead C T R roomOf board mouth n path s a b)) :
      NoMeetPlan board mouth a b

theorem NoMeetPlan.zero {board : RoutingBoard C T R roomOf} {mouth : Fin C → Bool → Fin T → Nat}
    {a b : Fin T} (plan : NoMeetPlan board mouth a b) (state : LaneState C T)
    (hab : a ≠ b) (hNo : NoDoubledChain board mouth state) :
    pairMeetings mouth state a b (rooms board) = 0 := by
  cases plan with
  | none h =>
    rw [pairMeetings_supported board mouth state a b [] List.Pairwise.nil h]
    rfl
  | singleRoom r h hp =>
    rw [pairMeetings_supported board mouth state a b _ (by simp) h]
    simpa using hp.zero state
  | arrivals n path hLive h hp =>
    rw [pairMeetings_chain board mouth state a b path h]
    obtain ⟨r⟩ := hp state
    exact r.read.ordered_arrivals_no_meeting hNo hab hLive
      r.sourceA r.sourceB r.targetA r.targetB r.sourceActual r.targetActual r.order
  | adjacent n path hLive h hp =>
    rw [pairMeetings_chain board mouth state a b path h]
    obtain ⟨r⟩ := hp state
    exact r.read.e2_f2_adjacent_boundary_zero hNo hab hLive
      r.size r.x r.y r.z r.t r.hxy r.hyz r.hzt r.ht r.sourceActual r.targetActual

/-- Choose one common lane minimizer. Actual support plans and independently
generated relative port orders are specified before the minimization, so no
selected weights or pair-specific reroutings enter this conclusion. A PL
embedding and a proof that a concrete input supplies these certificates are
separate. -/
theorem simultaneous_lane_certificate (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat)
    (hSlots : ∀ s : LaneState C T, board.slotsInjective mouth s)
    (hPlan : ∀ a b, a ≠ b → PairPlan board mouth a b) :
    ∃ state : LaneState C T,
      (∀ s', ArrangementEnergy mouth (rooms board) state ≤
        ArrangementEnergy mouth (rooms board) s') ∧
      (∀ a b, a ≠ b → pairMeetings mouth state a b (rooms board) ≤ 1) ∧
      (∀ a b, a ≠ b → NoMeetPlan board mouth a b →
        pairMeetings mouth state a b (rooms board) = 0) := by
  obtain ⟨state,hMin,hNo⟩ := board_minimizer_forbids_shared_chain board mouth hSlots
  exact ⟨state,hMin,
    (fun a b hn => (hPlan a b hn).bound state hn hNo),
    (fun _ _ hn h => h.zero state hn hNo)⟩

end Kuratowski.RoutingCertificate

#print axioms Kuratowski.RoutingCertificate.simultaneous_lane_certificate
