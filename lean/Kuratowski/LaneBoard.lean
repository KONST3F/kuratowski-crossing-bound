import Kuratowski.LaneAddress

/-! Literal construction of a routing board from the actual itineraries.
Idle rooms are allowed; all active words are read at their physical slots. -/
namespace Kuratowski.OnePart.Plan
open Classical CorridorOrder RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def chamber (c : Fin P.strips) (b : Bool) : Fin 9 :=
  ⟨P.M.roomId (P.segmentEquiv.symm c) b, P.M.roomId_lt _ _⟩

@[simp] theorem chamber_at (s : P.M.Segment) (b : Bool) :
    (P.chamber (P.segmentEquiv s) b).val = P.M.roomId s b := by
  simp [chamber]

def users (r : ℕ) : List P.Thread :=
  ((List.finRange P.width).map P.threadEquiv.symm).filter fun t => (P.route t).contains r

theorem users_nodup (r : ℕ) : (P.users r).Nodup :=
  (List.nodup_finRange _).map P.threadEquiv.symm.injective |>.filter _

@[simp] theorem mem_users {r : ℕ} {t : P.Thread} : t ∈ P.users r ↔ r ∈ P.route t := by
  simp only [users,List.mem_filter,List.contains_iff_mem,List.mem_map]
  exact ⟨And.right,fun h => ⟨⟨P.threadEquiv t,List.mem_finRange _,P.threadEquiv.symm_apply_apply _⟩,h⟩⟩

namespace Address
variable {P} {α : Type} [DecidableEq α] (A : P.Address α)

def port (r : ℕ) (t : P.Thread) (b : Bool) : Port P.strips :=
  match neighbour (P.route t) r b with
  | none => .terminal ((A.words r).idxOf (A.tag (.inl (t,b))))
  | some s =>
    let g := P.M.gate r s
    .mouth (P.segmentEquiv g.1) g.2

def mouth (c : Fin P.strips) (b : Bool) (j : Fin P.width) : ℕ :=
  (A.words (P.chamber c b).val).idxOf (A.tag (.inr (P.segmentEquiv.symm c,b,j)))

def piece (r : ℕ) (t : P.Thread) : Piece P.strips P.width :=
  ⟨P.threadEquiv t, A.port r t false, A.port r t true⟩

theorem mouth_chamber {r : Fin 9} {t : P.Thread} {b : Bool} (hr : r.val ∈ P.route t)
    {c : Fin P.strips} {a : Bool} (h : A.port r.val t b = .mouth c a) :
    P.chamber c a = r := by
  unfold port at h
  cases et : neighbour (P.route t) r.val b with
  | none => simp [et] at h
  | some s =>
    simp only [et,Port.mouth.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    apply Fin.ext
    rw [chamber_at]
    exact (P.M.gate_ok (P.itinerary t hr et).1).1

def board : RoutingBoard P.strips P.width 9 P.chamber where
  room r := (P.users r.val).map (A.piece r.val)
  threadUnique r := by
    rw [List.map_map]
    exact (P.users_nodup _).map P.threadEquiv.injective
  properMouth r q hq c a hm := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    rcases hm with h|h
    · exact A.mouth_chamber (P.mem_users.mp ht) (b := false) h
    · exact A.mouth_chamber (P.mem_users.mp ht) (b := true) h

theorem active (r : Fin 9) (t : P.Thread) (hr : r.val ∈ P.route t) :
    A.piece r.val t ∈ A.board.room r :=
  List.mem_map.mpr ⟨t,P.mem_users.mpr hr,rfl⟩

theorem lane_resolves (st : P.Lanes) {r : ℕ} {t : P.Thread} (hr : r ∈ P.route t) (b : Bool) :
    Port.resolve A.mouth st (P.threadEquiv t) (A.port r t b) = A.slot st r t b := by
  unfold port slot key
  cases et : neighbour (P.route t) r b with
  | none => rfl
  | some s =>
    simp only [Port.resolve,mouth,chamber_at,Equiv.symm_apply_apply,
      (P.M.gate_ok (P.itinerary t hr et).1).1]
    rfl

theorem drawn (st : P.Lanes) {r : ℕ} {t : P.Thread} (hr : r ∈ P.route t) :
    (A.piece r t).draw A.mouth st = (A.slot st r t false,A.slot st r t true) :=
  Prod.ext (A.lane_resolves st hr false) (A.lane_resolves st hr true)

def ends (st : P.Lanes) (r : ℕ) (t : P.Thread) : List ℕ :=
  [A.slot st r t false,A.slot st r t true]

theorem actual_slots (st : P.Lanes) (r : Fin 9) :
    chordSlots (Room A.mouth st (A.board.room r)) = (P.users r.val).flatMap (A.ends st r.val) := by
  change chordSlots (Room _ _ ((P.users r.val).map (A.piece r.val))) = _
  rw [chordSlots,Room,List.map_map,List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply,A.drawn st (P.mem_users.mp ht)]
  rfl

theorem injective (st : P.Lanes) : A.board.slotsInjective A.mouth st := by
  intro r
  rw [A.actual_slots,List.nodup_flatMap]
  constructor
  · intro t ht
    have H := P.mem_users.mp ht
    have ne : A.slot st r.val t false ≠ A.slot st r.val t true :=
      fun h => Bool.false_ne_true (A.slot_injective st H H h).2
    simp [ends,ne]
  · apply (List.nodup_iff_pairwise_ne.mp (P.users_nodup _)).imp_of_mem
    intro t u ht hu htu x hx hy
    have ne (b c : Bool) : A.slot st r.val t b ≠ A.slot st r.val u c :=
      fun h => htu (A.slot_injective st (P.mem_users.mp ht) (P.mem_users.mp hu) h).1
    simp only [ends,List.mem_cons,List.mem_nil_iff,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with he|he <;> exact ne _ _ he

#print axioms injective
end Address
end
end Kuratowski.OnePart.Plan
