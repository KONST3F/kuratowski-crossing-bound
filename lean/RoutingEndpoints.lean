
import RoutingCertificate
import Kuratowski.EndpointSlots

/-! Compatibility constructors consume the outputs of the frozen endpoint
placement, not freely supplied target ranks. A physical boundary coordinate
map still has to identify the actual entrance/exit order bits. -/
namespace Kuratowski.RoutingEndpoints

open CorridorOrder RoutingCertificate EndpointSlots

variable {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
variable {board : RoutingBoard C T R roomOf} {mouth : Fin C → Bool → Fin T → Nat}
variable {n : Nat} {chain : StripChain C R roomOf n} {state : LaneState C T} {a b : Fin T}
variable {A : Type} [BEq A] [LawfulBEq A]

def sourceOrdinal (l : List A) (reverse : Bool) (x y : A) : Nat :=
  if reverse then rank l y else rank l x

/-- A same-source tie group is an exact filtered (possibly reflected)
source subsequence. Only the calibration of the true room readings to the
source/target slots is needed, not any assumption that they are aligned. -/
def aligned_of_source_ties
    (rd : chain.Readings board mouth state a b)
    (source : List A) (keep : A → Bool) (u v : A) (reflected : Bool)
    (hn : source.Nodup) (hu : u ∈ source) (hv : v ∈ source) (hnuv : u ≠ v)
    (hKU : keep u = true) (hKV : keep v = true)
    (hs : rd.firstBit = decide (sourceOrdinal source reflected u v <
      sourceOrdinal source reflected v u))
    (ht : rd.lastBit = decide (rank (tieOrder source keep reflected) u <
      rank (tieOrder source keep reflected) v)) :
    @AlignedRead C T R roomOf board mouth n chain state a b where
  read := rd
  sourceA := sourceOrdinal source reflected u v
  sourceB := sourceOrdinal source reflected v u
  targetA := rank (tieOrder source keep reflected) u
  targetB := rank (tieOrder source keep reflected) v
  sourceActual := hs
  targetActual := ht
  order := by
    have H := (tieOrder_exact source keep u v hn hu hv hnuv hKU hKV reflected).symm
    cases reflected
    · exact H
    · exact H

/-- The non-sector slots of the two-room F2 disk come before and after the
relevant node sector, in the chosen reading. These lists contain the actual
ports, not their ranks. -/
structure FarSector (A : Type) where
  before : List A
  center : SectorQueues A
  after : List A

def FarSector.placed (f : FarSector A) : List A :=
  f.before ++ f.center.placed ++ f.after

theorem FarSector.adjacent_positions (f : FarSector A) (hN : f.placed.Nodup)
    {start out arrive last : A}
    (hs : start ∈ f.before) (ho : out ∈ f.center.departing)
    (ha : arrive ∈ f.center.tailArrival) (ht : last ∈ f.after) :
    rank f.placed start < rank f.placed out ∧
    rank f.placed out < rank f.placed arrive ∧
    rank f.placed arrive < rank f.placed last ∧
    rank f.placed last < f.placed.length := by
  have H := List.nodup_append.mp hN
  have hC := (List.nodup_append.mp H.1).2.1
  have hO : out ∈ f.center.placed :=
    List.mem_append_left _ (List.mem_append_right _ ho)
  have hA : arrive ∈ f.center.placed := List.mem_append_right _ ha
  have ha₁ : rank f.placed out = f.before.length + rank f.center.placed out :=
    interval_rank f.before f.center.placed f.after out hN hO
  have ha₂ : rank f.placed arrive = f.before.length + rank f.center.placed arrive :=
    interval_rank f.before f.center.placed f.after arrive hN hA
  have hc : rank f.center.placed out < rank f.center.placed arrive :=
    rank_across_blocks _ _ out arrive hC (List.mem_append_right _ ho) ha
  refine ⟨?_,by omega,?_,List.idxOf_lt_length_iff.mpr (List.mem_append_right _ ht)⟩
  · have H' : (f.before ++ (f.center.placed ++ f.after)).Nodup := by
      simpa only [FarSector.placed,List.append_assoc] using hN
    simpa only [FarSector.placed,List.append_assoc] using
      rank_across_blocks _ _ start out H' hs (List.mem_append_left _ hO)
  · exact rank_across_blocks _ _ arrive last hN (List.mem_append_right _ hA) ht

def FarSector.adjacentBlock (f : FarSector A) (hN : f.placed.Nodup)
    {start out arrive last : A}
    (hs : start ∈ f.before) (ho : out ∈ f.center.departing)
    (ha : arrive ∈ f.center.tailArrival) (ht : last ∈ f.after) : PairBlock :=
  let order := f.adjacent_positions hN hs ho ha ht
  adjacentBoundary f.placed.length (rank f.placed start) (rank f.placed out)
    (rank f.placed arrive) (rank f.placed last) order.1 order.2.1 order.2.2.1 order.2.2.2

/-- E2/F2 use the same adjacent four-slot pattern. For F2 the target order
is *produced* by placing the departure block among the prescribed arrival
sectors; only identify its actual geometric cut with the produced list. -/
def adjacent_of_farSector
    (rd : chain.Readings board mouth state a b)
    (f : FarSector A) (hN : f.placed.Nodup) {start out arrive last : A}
    (hs : start ∈ f.before) (ho : out ∈ f.center.departing)
    (ha : arrive ∈ f.center.tailArrival) (ht : last ∈ f.after)
    (hFirst : rd.firstBit = (f.adjacentBlock hN hs ho ha ht).entryOrder)
    (hLast : rd.lastBit = (f.adjacentBlock hN hs ho ha ht).exitOrder) :
    @AdjacentRead C T R roomOf board mouth n chain state a b where
  read := rd
  size := f.placed.length
  x := rank f.placed start
  y := rank f.placed out
  z := rank f.placed arrive
  t := rank f.placed last
  hxy := (f.adjacent_positions hN hs ho ha ht).1
  hyz := (f.adjacent_positions hN hs ho ha ht).2.1
  hzt := (f.adjacent_positions hN hs ho ha ht).2.2.1
  ht := (f.adjacent_positions hN hs ho ha ht).2.2.2
  sourceActual := hFirst
  targetActual := hLast

end Kuratowski.RoutingEndpoints

#print axioms Kuratowski.RoutingEndpoints.aligned_of_source_ties
#print axioms Kuratowski.RoutingEndpoints.adjacent_of_farSector
