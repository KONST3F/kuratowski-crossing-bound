
import RoutingCertificate
import RouteGeodesic

/-! Literal piece-board realization of finite route words. No support,
matching, or no-crossing assumptions on the board are used in the producer. -/
namespace Kuratowski.GeodesicBoard

open CorridorOrder RoutingCertificate
open RouteGeodesic (Word Traverses UniqueTo)

variable {C T R : Nat} {roomOf : Fin C → Bool → Fin R}

def emit (roomOf : Fin C → Bool → Fin R) (t : Fin T) (goalSlot : Nat)
    (room : Fin R) (entry : Port C) : Word (Fin C) → List (Fin R × Piece C T)
  | [] => [(room,⟨t,entry,.terminal goalSlot⟩)]
  | (c,b) :: ps => (room,⟨t,entry,.mouth c b⟩) ::
    emit roomOf t goalSlot (roomOf c (!b)) (.mouth c (!b)) ps

theorem emit_rooms (roomOf : Fin C → Bool → Fin R) (t : Fin T) (goalSlot : Nat)
    (room : Fin R) (entry : Port C) (ps : Word (Fin C)) :
    (emit roomOf t goalSlot room entry ps).map Prod.fst = RouteGeodesic.rooms roomOf room ps := by
  induction ps generalizing room entry with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c,b⟩ := p
    simp [emit,RouteGeodesic.rooms,ih]

theorem emit_thread (t : Fin T) (goalSlot : Nat) (room : Fin R) (entry : Port C)
    (ps : Word (Fin C)) {q : Fin R × Piece C T}
    (hq : q ∈ emit roomOf t goalSlot room entry ps) : q.2.thread = t := by
  induction ps generalizing room entry with
  | nil =>
    obtain rfl := List.mem_singleton.mp hq
    rfl
  | cons p ps ih =>
    obtain ⟨c,b⟩ := p
    obtain (rfl | hb) := List.mem_cons.mp hq
    · rfl
    · exact ih _ _ hb

def EntryAt (roomOf : Fin C → Bool → Fin R) (entry : Port C) (r : Fin R) : Prop :=
  ∀ c b, entry = .mouth c b → roomOf c b = r

theorem EntryAt.terminal (r : Fin R) (slot : Nat) :
    EntryAt roomOf (.terminal slot) r := by
  intro c b h
  contradiction

theorem EntryAt.mouth (c : Fin C) (b : Bool) :
    EntryAt roomOf (.mouth c b) (roomOf c b) := by
  intro c' b' h
  cases h
  rfl

theorem emit_proper {r z : Fin R} {ps : Word (Fin C)} (walk : Traverses roomOf r ps z)
    (t : Fin T) (goalSlot : Nat) (entry : Port C) (he : EntryAt roomOf entry r)
    {q : Fin R × Piece C T} (hq : q ∈ emit roomOf t goalSlot r entry ps)
    (c : Fin C) (b : Bool) (hc : q.2.mentions (.mouth c b)) :
    roomOf c b = q.1 := by
  induction walk generalizing entry with
  | nil r =>
    obtain rfl := List.mem_singleton.mp hq
    obtain (ha | ha) := hc
    · exact he _ _ ha
    · contradiction
  | cons c' b' h ih =>
    obtain (rfl | hd) := List.mem_cons.mp hq
    · obtain (ha | ha) := hc
      · exact he _ _ ha
      · cases ha
        rfl
    · exact ih _ (EntryAt.mouth c' (!b')) hd

theorem emit_entry (t : Fin T) (goalSlot : Nat) (r : Fin R) (entry : Port C)
    (ps : Word (Fin C)) :
    ∃ q, (r,q) ∈ emit roomOf t goalSlot r entry ps ∧ q.mentions entry := by
  cases ps with
  | nil => exact ⟨_,List.mem_cons_self,Or.inl rfl⟩
  | cons p ps =>
     obtain ⟨c,b⟩ := p
     exact ⟨_,List.mem_cons_self,Or.inl rfl⟩

theorem emit_dart {r z : Fin R} {ps : Word (Fin C)} (walk : Traverses roomOf r ps z)
    (t : Fin T) (goalSlot : Nat) (entry : Port C) (c : Fin C) (b : Bool)
    (hb : (c,b) ∈ ps) :
    (∃ q, (roomOf c b,q) ∈ emit roomOf t goalSlot r entry ps ∧ q.mentions (.mouth c b)) ∧
    (∃ q, (roomOf c (!b),q) ∈ emit roomOf t goalSlot r entry ps ∧ q.mentions (.mouth c (!b))) := by
  induction walk generalizing entry with
  | nil => cases hb
  | cons c' b' hw ih =>
    obtain (he | htail) := List.mem_cons.mp hb
    · cases he
      constructor
      · exact ⟨_,List.mem_cons_self,Or.inr rfl⟩
      · obtain ⟨q,hq,hl⟩ := emit_entry t goalSlot (roomOf c (!b)) (.mouth c (!b)) _
        exact ⟨q,List.mem_cons_of_mem _ hq,hl⟩
    · obtain ⟨⟨q,hq,h₁⟩,⟨p,hp,h₂⟩⟩ := ih (.mouth c' (!b')) htail
      exact ⟨⟨q,List.mem_cons_of_mem _ hq,h₁⟩,⟨p,List.mem_cons_of_mem _ hp,h₂⟩⟩

structure RouteData (C T R : Nat) (roomOf : Fin C → Bool → Fin R) where
  start : Fin T → Fin R
  finish : Fin T → Fin R
  word : Fin T → Word (Fin C)
  firstSlot : Fin T → Nat
  lastSlot : Fin T → Nat
  walk : ∀ t, Traverses roomOf (start t) (word t) (finish t)
  simple : ∀ t, RouteGeodesic.Simple roomOf (start t) (word t)

def RouteData.pieces (D : RouteData C T R roomOf) (t : Fin T) :
    List (Fin R × Piece C T) :=
  emit roomOf t (D.lastSlot t) (D.start t) (.terminal (D.firstSlot t)) (D.word t)

theorem RouteData.piece_rooms (D : RouteData C T R roomOf) (t : Fin T) :
    (D.pieces t).map Prod.fst = RouteGeodesic.rooms roomOf (D.start t) (D.word t) :=
  emit_rooms roomOf t (D.lastSlot t) (D.start t) (.terminal (D.firstSlot t)) (D.word t)

theorem RouteData.piece_unique (D : RouteData C T R roomOf) (t : Fin T)
    {r : Fin R} {p q : Piece C T} (hp : (r,p) ∈ D.pieces t) (hq : (r,q) ∈ D.pieces t) :
    p=q := by
  have hn : ((D.pieces t).map Prod.fst).Nodup := by
    rw [D.piece_rooms t]
    exact D.simple t
  have H := List.pairwise_map.mp hn
  have S : ∀ (l : List (Fin R × Piece C T)),
      l.Pairwise (fun i j => i.1 ≠ j.1) → (r,p) ∈ l → (r,q) ∈ l → p=q := by
    intro l Kl pl ql
    induction l with
    | nil => cases pl
    | cons h ts ih =>
      have ⟨KH,KT⟩ := List.pairwise_cons.mp Kl
      obtain (rp | rp) := List.mem_cons.mp pl <;> obtain (rq | rq) := List.mem_cons.mp ql
      · exact congrArg Prod.snd (rp.trans rq.symm)
      · have hh : h.1 = r := congrArg Prod.fst rp.symm
        exact (KH _ rq hh).elim
      · have hh : h.1 = r := congrArg Prod.fst rq.symm
        exact (KH _ rp hh).elim
      · exact ih KT rp rq
  exact S _ H hp hq

def RouteData.inRoom (D : RouteData C T R roomOf) (r : Fin R) (t : Fin T) :
    Option (Piece C T) :=
  ((D.pieces t).find? fun p => p.1 == r).map Prod.snd

theorem RouteData.inRoom_some_iff (D : RouteData C T R roomOf) (r : Fin R) (t : Fin T)
    (p : Piece C T) :
    D.inRoom r t = some p ↔ (r,p) ∈ D.pieces t := by
  unfold RouteData.inRoom
  cases h : (D.pieces t).find? (fun p => p.1 == r) with
  | none =>
    simp only [Option.map_none,reduceCtorEq,false_iff]
    intro hp
    exact (List.find?_eq_none.mp h (r,p) hp (by simp))
  | some q =>
    have H := List.find?_eq_some_iff_append.mp h
    obtain ⟨pref,suf,he,hn⟩ := H.2
    have Hq : q.1 = r := by simpa using H.1
    have Hmem : q ∈ D.pieces t := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
    have Kr : (r,q.2) ∈ D.pieces t := by
      simpa only [← Hq,Prod.eta] using Hmem
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun he => he ▸ Kr,fun hp => D.piece_unique t Kr hp⟩

theorem RouteData.inRoom_thread (D : RouteData C T R roomOf) (r : Fin R) (t : Fin T)
    (p : Piece C T) (h : D.inRoom r t = some p) : p.thread = t :=
  emit_thread t _ _ _ _ ((D.inRoom_some_iff r t p).mp h)

def RouteData.roomPieces (D : RouteData C T R roomOf) (r : Fin R) : List (Piece C T) :=
  (List.finRange T).filterMap (D.inRoom r)

theorem RouteData.roomPieces_threads (D : RouteData C T R roomOf) (r : Fin R) :
    (D.roomPieces r).map Piece.thread = (List.finRange T).filter (fun t => (D.inRoom r t).isSome) := by
  unfold RouteData.roomPieces
  generalize List.finRange T = ts
  induction ts with
  | nil => rfl
  | cons a rs ih =>
    cases h : D.inRoom r a with
    | none => simpa [List.filterMap_cons,List.filter_cons,h] using ih
    | some p =>
      have ht := D.inRoom_thread r a p h
      simpa [List.filterMap_cons,List.filter_cons,h,ht] using congrArg (List.cons a) ih

theorem RouteData.roomPieces_iff (D : RouteData C T R roomOf) (r : Fin R) (p : Piece C T) :
    p ∈ D.roomPieces r ↔ (r,p) ∈ D.pieces p.thread := by
  unfold RouteData.roomPieces
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := List.mem_filterMap.mp hp
    have H := D.inRoom_thread r t p hp
    exact H.symm ▸ (D.inRoom_some_iff r t p).mp hp
  · intro hp
    exact List.mem_filterMap.mpr ⟨p.thread,List.mem_finRange _,(D.inRoom_some_iff _ _ _).mpr hp⟩

def RouteData.board (D : RouteData C T R roomOf) : RoutingBoard C T R roomOf where
  room := D.roomPieces
  threadUnique := by
    intro r
    rw [D.roomPieces_threads]
    exact List.filter_sublist.nodup (List.nodup_finRange _)
  properMouth := by
    intro r p hp c b hc
    have H := (D.roomPieces_iff r p).mp hp
    exact emit_proper (D.walk p.thread) p.thread _ _ (EntryAt.terminal (D.start p.thread) (D.firstSlot p.thread)) H c b hc

theorem RouteData.lookup_none_iff (D : RouteData C T R roomOf) (r : Fin R) (t : Fin T) :
    lookupPiece t (D.board.room r) = none ↔ r ∉ RouteGeodesic.rooms roomOf (D.start t) (D.word t) := by
  rw [← D.piece_rooms t]
  unfold lookupPiece
  rw [List.find?_eq_none]
  constructor
  · intro H hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    have e : p = (r,p.2) := Prod.ext he rfl
    have hp' : (r,p.2) ∈ D.pieces t := e ▸ hp
    have hT := emit_thread t _ _ _ _ hp'
    have hMem : p.2 ∈ D.roomPieces r := (D.roomPieces_iff _ _).mpr (hT.symm ▸ hp')
    exact H p.2 hMem (by simpa only [beq_iff_eq] using hT)
  · intro H p hp hT
    have hT' : p.thread=t := by simpa using hT
    have hP := (D.roomPieces_iff r p).mp hp
    exact H (List.mem_map.mpr ⟨(r,p),hT' ▸ hP,rfl⟩)

theorem RouteData.live_dart (D : RouteData C T R roomOf) (t : Fin T) (c : Fin C) (b : Bool)
    (h : (c,b) ∈ D.word t) :
    D.board.live (roomOf c b) t (.mouth c b) ∧
    D.board.live (roomOf c (!b)) t (.mouth c (!b)) := by
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := emit_dart (D.walk t) t _ (.terminal _) c b h
  have hpT := emit_thread t _ _ _ _ hp
  have hqT := emit_thread t _ _ _ _ hq
  exact ⟨⟨p,(D.roomPieces_iff _ _).mpr (hpT.symm ▸ hp),hpT,hp'⟩,
    ⟨q,(D.roomPieces_iff _ _).mpr (hqT.symm ▸ hq),hqT,hq'⟩⟩


/-- The nonempty common physical word, with its exact strip, side, and
two adjacent room names at each position. -/
def wordChain {s z : Fin R} {ps : Word (Fin C)}
    (walk : Traverses roomOf s ps z) (simple : RouteGeodesic.Simple roomOf s ps)
    (hp : 0 < ps.length) : StripChain C R roomOf (ps.length-1) where
  room i := RouteGeodesic.indexedRoom roomOf s ps (⟨i.val,by omega⟩ : Fin (ps.length+1))
  strip i := RouteGeodesic.indexedStrip ps (⟨i.val,by omega⟩ : Fin ps.length)
  side i := RouteGeodesic.indexedSide ps (⟨i.val,by omega⟩ : Fin ps.length)
  roomInjective := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin (ps.length+1) => k.val) (RouteGeodesic.indexedRoom_inj simple h))
  stripInjective := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin ps.length => k.val) (walk.indexedStrip_inj simple h))
  left_room := by
    intro i
    exact (walk.indexed_mouths (⟨i.val,by omega⟩ : Fin ps.length)).1
  right_room := by
    intro i
    exact (walk.indexed_mouths (⟨i.val,by omega⟩ : Fin ps.length)).2

theorem mem_wordChain_rooms {s z : Fin R} {ps : Word (Fin C)}
    (walk : Traverses roomOf s ps z) (simple : RouteGeodesic.Simple roomOf s ps)
    (hp : 0 < ps.length) (r : Fin R) :
    r ∈ chainRooms (wordChain walk simple hp) ↔ r ∈ RouteGeodesic.rooms roomOf s ps := by
  constructor
  · intro hm
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
    subst r
    exact List.getElem_mem (l:=RouteGeodesic.rooms roomOf s ps) (n:=i.val) (by
      rw [RouteGeodesic.rooms_length]
      have hi' := i.isLt
      omega)
  · intro hm
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    have H : i < ps.length-1+2 := by
      rw [RouteGeodesic.rooms_length] at hi
      omega
    exact List.mem_map.mpr ⟨⟨i,H⟩,List.mem_finRange _,rfl⟩

theorem wordChain_dart_mem {s z : Fin R} {ps : Word (Fin C)}
    (walk : Traverses roomOf s ps z) (simple : RouteGeodesic.Simple roomOf s ps)
    (hp : 0 < ps.length) (i : Fin ((ps.length-1)+1)) :
    ((wordChain walk simple hp).strip i,(wordChain walk simple hp).side i) ∈ ps := by
  let j : Fin ps.length := ⟨i.val,by omega⟩
  have H := List.getElem_mem (l:=ps) j.2
  exact H

theorem RouteData.covers_of_intersection (D : RouteData C T R roomOf) (a b : Fin T)
    (rooms : List (Fin R))
    (h : ∀ r, r ∈ RouteGeodesic.rooms roomOf (D.start a) (D.word a) →
      r ∈ RouteGeodesic.rooms roomOf (D.start b) (D.word b) → r ∈ rooms) :
    Covers D.board a b rooms := by
  intro r hr
  by_cases ha : r ∈ RouteGeodesic.rooms roomOf (D.start a) (D.word a)
  · exact Or.inr ((D.lookup_none_iff r b).mpr (fun hb => hr (h r ha hb)))
  · exact Or.inl ((D.lookup_none_iff r a).mpr ha)

theorem RouteData.chain_live {s z : Fin R} {ps : Word (Fin C)}
    (walk : Traverses roomOf s ps z) (simple : RouteGeodesic.Simple roomOf s ps) (hp : 0 < ps.length)
    (D : RouteData C T R roomOf) (a b : Fin T)
    (hA : ∀ d ∈ ps, d ∈ D.word a)
    (hB : (∀ d ∈ ps, d ∈ D.word b) ∨ (∀ d ∈ RouteGeodesic.mirrored ps, d ∈ D.word b)) :
    (wordChain walk simple hp).bothTraverse D.board a b := by
  let chain := wordChain walk simple hp
  intro i t ht
  change D.board.live (chain.room i.castSucc) t (.mouth (chain.strip i) (chain.side i)) ∧
    D.board.live (chain.room i.succ) t (.mouth (chain.strip i) (!chain.side i))
  have hm := wordChain_dart_mem walk simple hp i
  rw [← chain.left_room i,← chain.right_room i]
  obtain (ha | hb) := ht
  · subst t
    exact D.live_dart a _ _ (hA _ hm)
  · subst t
    obtain (hb | hb) := hB
    · exact D.live_dart b _ _ (hb _ hm)
    · have hmem : (chain.strip i,!(chain.side i)) ∈ RouteGeodesic.mirrored ps :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)
      have H := D.live_dart b (chain.strip i) (!(chain.side i)) (hb _ hmem)
      simpa only [Bool.not_not] using H.symm

/-- The actual emitted lane board automatically has an ordinary PairPlan
for any two routes minimizing under the same positive metric. This invokes
the exact route-geodesic connected-intersection theorem, not an assumption
about list overlap. The cube split exceptions use the separate constructor. -/
theorem RouteData.geodesic_pair_plan (D : RouteData C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (a b : Fin T) (w : Fin C → Nat)
    (hPos : ∀ c, 0 < w c) (A B : Fin R → Prop)
    (ga : UniqueTo roomOf w A (D.start a) (D.word a) (D.finish a))
    (gb : UniqueTo roomOf w B (D.start b) (D.word b) (D.finish b)) :
    PairPlan D.board mouth a b := by
  classical
  by_cases hh : ∃ r ∈ RouteGeodesic.rooms roomOf (D.start a) (D.word a),
      r ∈ RouteGeodesic.rooms roomOf (D.start b) (D.word b)
  · obtain ⟨x,y,p,c,q,he,hp,hc,hq,bridge,hInt⟩ := ga.common_chain gb hh
    by_cases h0 : c = []
    · apply PairPlan.one x
      apply D.covers_of_intersection
      intro r ha hb
      simpa only [h0,RouteGeodesic.rooms,List.map_nil] using (hInt r).mp ⟨ha,hb⟩
    · have hPosLen : 0 < c.length := List.length_pos_iff.mpr h0
      have g : UniqueTo roomOf w A (D.start a) (p++c++q) (D.finish a) := he ▸ ga
      let S := g.simple_factor hPos hp hc hq
      let W := wordChain hc S hPosLen
      apply PairPlan.chain (c.length-1) W
      · apply D.chain_live hc S hPosLen a b
        · intro d hd
          rw [he]
          exact List.mem_append_left _ (List.mem_append_right _ hd)
        · obtain (⟨l,r,heB,_,_⟩ | ⟨l,r,heB,_,_⟩) := bridge
          · left
            intro d hd
            rw [heB]
            exact List.mem_append_left _ (List.mem_append_right _ hd)
          · right
            intro d hd
            rw [heB]
            exact List.mem_append_left _ (List.mem_append_right _ hd)
      · apply D.covers_of_intersection
        intro r ha hb
        exact (mem_wordChain_rooms hc S hPosLen r).mpr ((hInt r).mp ⟨ha,hb⟩)
  · exact PairPlan.empty (D.covers_of_intersection a b [] (fun r ha hb => (hh ⟨r,ha,hb⟩).elim))

/-- The purely finite global one-lane assignment for the positive-geodesic
branch, with actual pieces and without assuming a route-intersection
condition. Each remaining named endpoint-order certificate gives zero. -/
theorem RouteData.geodesic_lane_certificate (D : RouteData C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (w : Fin C → Nat) (hPos : ∀ c, 0 < w c)
    (goalSet : Fin T → Fin R → Prop)
    (optimal : ∀ t, UniqueTo roomOf w (goalSet t) (D.start t) (D.word t) (D.finish t))
    (hSlots : ∀ s : LaneState C T, D.board.slotsInjective mouth s) :
    ∃ state : LaneState C T,
      (∀ s', ArrangementEnergy mouth (rooms D.board) state ≤ ArrangementEnergy mouth (rooms D.board) s') ∧
      (∀ a b, a ≠ b → pairMeetings mouth state a b (rooms D.board) ≤ 1) ∧
      (∀ a b, a ≠ b → NoMeetPlan D.board mouth a b →
        pairMeetings mouth state a b (rooms D.board) = 0) :=
  simultaneous_lane_certificate D.board mouth hSlots (fun a b _ =>
    D.geodesic_pair_plan mouth a b w hPos (goalSet a) (goalSet b) (optimal a) (optimal b))

end Kuratowski.GeodesicBoard

#print axioms Kuratowski.GeodesicBoard.RouteData.lookup_none_iff
#print axioms Kuratowski.GeodesicBoard.RouteData.live_dart

#print axioms Kuratowski.GeodesicBoard.RouteData.geodesic_lane_certificate
