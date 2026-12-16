import CorridorOrder

/-! Producer for common-chain patches from a finite strip itinerary:
the intermediate-room roles follow from actual mouth incidences. -/
namespace Kuratowski.CorridorOrder

open Kuratowski.AlternatingSlots

def Piece.mentions {C T : Nat} (q : Piece C T) (p : Port C) : Prop :=
  q.fromPort = p ∨ q.toPort = p

theorem Piece.orient_first {C T : Nat} (q : Piece C T) (p : Port C)
    (h : q.mentions p) :
    ∃ (forward : Bool) (other : Port C),
      q = Piece.orient forward ⟨q.thread,p,other⟩ := by
  rcases q with ⟨t,f,g⟩
  rcases h with (rfl | rfl)
  · exact ⟨true,g,rfl⟩
  · exact ⟨false,f,rfl⟩

theorem Piece.orient_two {C T : Nat} (q : Piece C T) (p v : Port C)
    (h : q.mentions p) (h' : q.mentions v) (hne : p ≠ v) :
    ∃ forward : Bool, q = Piece.orient forward ⟨q.thread,p,v⟩ := by
  rcases q with ⟨t,f,g⟩
  rcases h with (hf | hg) <;> rcases h' with (hf' | hg')
  · exact (hne (hf.symm.trans hf')).elim
  · change f = p at hf
    change g = v at hg'
    subst f
    subst g
    exact ⟨true,rfl⟩
  · change g = p at hg
    change f = v at hf'
    subst g
    subst f
    exact ⟨false,rfl⟩
  · exact (hne (hg.symm.trans hg')).elim

theorem same_thread_unique_piece {C T : Nat} (ps : List (Piece C T))
    (hN : (ps.map Piece.thread).Nodup) {p q : Piece C T} (hp : p ∈ ps) (hq : q ∈ ps)
    (h : p.thread = q.thread) : p = q := by
  induction ps with
  | nil => cases hp
  | cons r rs ih =>
    obtain ⟨hNo,hTail⟩ := List.nodup_cons.mp hN
    rcases List.mem_cons.mp hp with (pr | hp') <;> rcases List.mem_cons.mp hq with (qr | hq')
    · exact pr.trans qr.symm
    · subst p
      exact (hNo (List.mem_map.mpr ⟨q,hq',h.symm⟩)).elim
    · subst q
      exact (hNo (List.mem_map.mpr ⟨p,hp',h⟩)).elim
    · exact ih hTail hp' hq'

theorem lookupPiece_unique {C T : Nat} (ps : List (Piece C T))
    (hN : (ps.map Piece.thread).Nodup) (p : Piece C T) (hp : p ∈ ps) :
    lookupPiece p.thread ps = some p := by
  unfold lookupPiece
  have H : (List.find? (fun q : Piece C T => q.thread == p.thread) ps).isSome = true :=
    List.find?_isSome.mpr ⟨p,hp,by simp⟩
  cases hq : List.find? (fun q : Piece C T => q.thread == p.thread) ps with
  | none => simp [hq] at H
  | some q =>
    have H := List.find?_eq_some_iff_append.mp hq
    have Hq : q ∈ ps := by
      obtain ⟨l,r,he,_⟩ := H.2
      exact he ▸ List.mem_append_right l List.mem_cons_self
    have Ht : q.thread = p.thread := beq_iff_eq.mp H.1
    rw [same_thread_unique_piece ps hN Hq hp Ht]

theorem extract_distinct_pieces {C T : Nat} (ps : List (Piece C T)) (A B : Piece C T)
    (ha : A ∈ ps) (hb : B ∈ ps) (hne : A ≠ B) :
    ∃ others, ps.Perm (A :: B :: others) := by
  obtain ⟨l,r,hp⟩ := List.mem_iff_append.mp ha
  have H : ps.Perm (A :: (l ++ r)) := hp ▸ List.perm_middle
  obtain (hB | hB) := List.mem_cons.mp (H.mem_iff.mp hb)
  · exact (hne hB.symm).elim
  obtain ⟨l',r',hp'⟩ := List.mem_iff_append.mp hB
  have H' : (l ++ r).Perm (B :: (l' ++ r')) := hp' ▸ List.perm_middle
  exact ⟨l' ++ r',H.trans (H'.cons A)⟩

structure StripChain (C R : Nat) (roomOf : Fin C → Bool → Fin R) (n : Nat) where
  room : Fin (n+2) → Fin R
  strip : Fin (n+1) → Fin C
  side : Fin (n+1) → Bool
  roomInjective : ∀ i j, room i = room j → i = j
  stripInjective : ∀ i j, strip i = strip j → i = j
  left_room : ∀ i, roomOf (strip i) (side i) = room i.castSucc
  right_room : ∀ i, roomOf (strip i) (!side i) = room i.succ

def StripChain.choose {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (c : Fin C) : Bool :=
  (List.ofFn chain.strip).contains c

theorem StripChain.chosen {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (c : Fin C) :
    chain.choose c = true ↔ ∃ i, chain.strip i = c :=
  List.contains_iff_mem.trans List.mem_ofFn

theorem StripChain.no_choice_outside {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (c : Fin C) (side : Bool)
    (h : ∀ i, chain.room i ≠ roomOf c side) : chain.choose c = false := by
  cases hc : chain.choose c
  · rfl
  · obtain ⟨i,rfl⟩ := (chain.chosen c).mp hc
    by_cases H : side = chain.side i
    · exact (h i.castSucc (H ▸ (chain.left_room i).symm)).elim
    · have H' := Bool.eq_not_of_ne H
      exact (h i.succ (H' ▸ (chain.right_room i).symm)).elim

theorem StripChain.first_only_mouth {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (c : Fin C) (side : Bool)
    (h : roomOf c side = chain.room 0) (hc : chain.choose c = true) :
    (Port.mouth c side : Port C) = .mouth (chain.strip 0) (chain.side 0) := by
  obtain ⟨i,rfl⟩ := (chain.chosen c).mp hc
  by_cases H : side = chain.side i
  · rw [H,chain.left_room] at h
    have hi0 := chain.roomInjective i.castSucc 0 h
    have hi : i = 0 := Fin.ext (by
      have hh := congrArg Fin.val hi0
      simp only [Fin.val_castSucc,Fin.val_zero] at hh ⊢
      omega)
    simp [hi,H]
  · have H' := Bool.eq_not_of_ne H
    rw [H',chain.right_room] at h
    have hi0 := chain.roomInjective i.succ 0 h
    have hh := congrArg Fin.val hi0
    simp only [Fin.val_succ,Fin.val_zero] at hh
    omega

theorem StripChain.last_only_mouth {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (c : Fin C) (side : Bool)
    (h : roomOf c side = chain.room (Fin.last (n+1))) (hc : chain.choose c = true) :
    (Port.mouth c side : Port C) = .mouth (chain.strip (Fin.last n)) (!chain.side (Fin.last n)) := by
  obtain ⟨i,rfl⟩ := (chain.chosen c).mp hc
  by_cases H : side = chain.side i
  · rw [H,chain.left_room] at h
    have hi0 := chain.roomInjective i.castSucc (Fin.last (n+1)) h
    have hh := congrArg Fin.val hi0
    simp only [Fin.val_castSucc,Fin.val_last] at hh
    omega
  · have H' := Bool.eq_not_of_ne H
    rw [H',chain.right_room] at h
    have hi0 := chain.roomInjective i.succ (Fin.last (n+1)) h
    have hi : i = Fin.last n := Fin.ext (by
      have hh := congrArg Fin.val hi0
      simp only [Fin.val_succ,Fin.val_last] at hh ⊢
      omega)
    simp [hi,H']
    
structure RoutingBoard (C T R : Nat) (roomOf : Fin C → Bool → Fin R) where
  room : Fin R → List (Piece C T)
  threadUnique : ∀ r, ((room r).map Piece.thread).Nodup
  properMouth : ∀ r q, q ∈ room r → ∀ c side,
    q.mentions (.mouth c side) → roomOf c side = r

def RoutingBoard.live {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (r : Fin R) (t : Fin T) (port : Port C) : Prop :=
  ∃ q ∈ board.room r, q.thread = t ∧ q.mentions port

def RoutingBoard.slotsInjective {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) : Prop :=
  ∀ r, (chordSlots (Room mouth s (board.room r))).Nodup

theorem Piece.ports_ne_of_slots {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (ps : List (Piece C T)) (h : (chordSlots (Room mouth s ps)).Nodup)
    (q : Piece C T) (hq : q ∈ ps) : q.fromPort ≠ q.toPort := by
  obtain ⟨l,r,hps⟩ := List.mem_iff_append.mp hq
  have H : ([(q.draw mouth s).1,(q.draw mouth s).2] : List Nat).Sublist
      (chordSlots (Room mouth s ps)) := by
    rw [chordSlots, Room, hps, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hn := (List.nodup_cons.mp (H.nodup h)).1
  intro he
  apply hn
  apply List.mem_singleton.mpr
  simp only [Piece.draw, he]

theorem Piece.orient_mentions_other {C T : Nat} (t : Fin T) (p other : Port C) (f : Bool) :
    (Piece.orient f ⟨t,p,other⟩).mentions other := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Piece.orient_ports_ne {C T : Nat} (t : Fin T) (p other : Port C) (f : Bool)
    (h : (Piece.orient f ⟨t,p,other⟩).fromPort ≠ (Piece.orient f ⟨t,p,other⟩).toPort) :
    p ≠ other := by
  cases f
  · exact h.symm
  · exact h

theorem crossingCost_orient_draw {C T : Nat} (mouth : Fin C → Bool → Fin T → Nat)
    (s : LaneState C T) (A B : Piece C T) (fa fb : Bool) :
    crossingCost ((A.orient fa).draw mouth s) ((B.orient fb).draw mouth s) =
      crossingCost (A.draw mouth s) (B.draw mouth s) := by
  unfold crossingCost
  rw [Piece.draw_orient_ordered,Piece.draw_orient_ordered]

theorem endpoint_role_from_common_mouth {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (state : LaneState C T)
    (mouth : Fin C → Bool → Fin T → Nat) (choose : Fin C → Bool)
    (hSlots : board.slotsInjective mouth state)
    (a b : Fin T) (hab : a ≠ b) (r : Fin R) (c : Fin C) (sc : Bool)
    (hc : choose c = true)
    (hA : board.live r a (.mouth c sc)) (hB : board.live r b (.mouth c sc))
    (hUnique : ∀ d sd, choose d = true → roomOf d sd = r →
      (Port.mouth d sd : Port C) = .mouth c sc)
    (hCross : roomPairMeet mouth state a b (board.room r) = 1) :
    RoomRole mouth state choose a b (board.room r) 1 := by
  obtain ⟨A,hAm,hAt,hAP⟩ := hA
  obtain ⟨B,hBm,hBt,hBP⟩ := hB
  have hAB : A ≠ B := by
    intro he
    exact hab (hAt.symm.trans ((congrArg Piece.thread he).trans hBt))
  obtain ⟨fa,u,hAO⟩ := A.orient_first _ hAP
  obtain ⟨fb,v,hBO⟩ := B.orient_first _ hBP
  rw [hAt] at hAO
  rw [hBt] at hBO
  obtain ⟨others,hShape⟩ := extract_distinct_pieces (board.room r) A B hAm hBm hAB
  have inertAux (q : Piece C T) (t : Fin T) (f : Bool) (tail : Port C)
      (hq : q ∈ board.room r) (ho : q = Piece.orient f ⟨t,.mouth c sc,tail⟩) :
      Port.inert choose tail := by
    cases tail with
    | terminal p => trivial
    | mouth d side =>
      cases hd : choose d
      · exact hd
      · have hoM : q.mentions (.mouth d side) := ho ▸ Piece.orient_mentions_other t _ _ f
        have hPhysical := board.properMouth r q hq d side hoM
        have H := hUnique d side hd hPhysical
        have Hd := Piece.ports_ne_of_slots mouth state (board.room r) (hSlots r) q hq
        rw [ho] at Hd
        exact (Piece.orient_ports_ne t _ _ f Hd H.symm).elim
  have lA : lookupPiece a (board.room r) = some A := hAt ▸
    lookupPiece_unique (board.room r) (board.threadUnique r) A hAm
  have lB : lookupPiece b (board.room r) = some B := hBt ▸
    lookupPiece_unique (board.room r) (board.threadUnique r) B hBm
  simp only [roomPairMeet,lA,lB,hAO,hBO] at hCross
  rw [crossingCost_orient_draw] at hCross
  apply endpoint_role_of_shapes mouth state choose a b (board.room r) others
    c sc fa fb u v hc (inertAux A a fa u hAm hAO) (inertAux B b fb v hBm hBO)
    (board.threadUnique r) (hSlots r)
  · simpa only [hAO,hBO] using hShape
  · exact hCross

theorem middle_role_from_two_mouths {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (state : LaneState C T)
    (mouth : Fin C → Bool → Fin T → Nat) (choose : Fin C → Bool)
    (a b : Fin T) (hab : a ≠ b) (r : Fin R) (c d : Fin C) (sc sd : Bool)
    (hcd : c ≠ d) (hc : choose c = true) (hd : choose d = true)
    (hA1 : board.live r a (.mouth c sc)) (hA2 : board.live r a (.mouth d sd))
    (hB1 : board.live r b (.mouth c sc)) (hB2 : board.live r b (.mouth d sd)) :
    RoomRole mouth state choose a b (board.room r) 0 := by
  obtain ⟨A,hAm,hAt,hA_c⟩ := hA1
  obtain ⟨A',hAm',hAt',hA_d⟩ := hA2
  obtain ⟨B,hBm,hBt,hB_c⟩ := hB1
  obtain ⟨B',hBm',hBt',hB_d⟩ := hB2
  have hAB : A ≠ B := by
    intro he
    exact hab (hAt.symm.trans ((congrArg Piece.thread he).trans hBt))
  have hAp := same_thread_unique_piece (board.room r) (board.threadUnique r) hAm hAm' (hAt.trans hAt'.symm)
  have hBp := same_thread_unique_piece (board.room r) (board.threadUnique r) hBm hBm' (hBt.trans hBt'.symm)
  have hports : (Port.mouth c sc : Port C) ≠ .mouth d sd := by
    intro h
    exact hcd ((Port.mouth.inj h).1)
  obtain ⟨fa,hAO⟩ := A.orient_two _ _ hA_c (hAp ▸ hA_d) hports
  obtain ⟨fb,hBO⟩ := B.orient_two _ _ hB_c (hBp ▸ hB_d) hports
  obtain ⟨others,hShape⟩ := extract_distinct_pieces (board.room r) A B hAm hBm hAB
  rw [hAt] at hAO
  rw [hBt] at hBO
  apply middle_role_of_shapes mouth state choose a b (board.room r) others
    c d sc sd fa fb hc hd (board.threadUnique r)
  simpa only [hAO,hBO] using hShape

/-- Both active threads have a room piece at both mouths of every selected
strip. This does not assume how those pieces interact or how a local swap
changes energy. -/
def StripChain.bothTraverse {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (a b : Fin T) : Prop :=
  ∀ i t, t = a ∨ t = b →
    board.live (chain.room i.castSucc) t (.mouth (chain.strip i) (chain.side i)) ∧
    board.live (chain.room i.succ) t (.mouth (chain.strip i) (!chain.side i))

def StripChain.endpointFlag {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (r : Fin R) : Nat :=
  if r = chain.room 0 ∨ r = chain.room (Fin.last (n+1)) then 1 else 0

theorem StripChain.ends_distinct {C R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) : chain.room 0 ≠ chain.room (Fin.last (n+1)) := by
  intro h
  have H := congrArg Fin.val (chain.roomInjective _ _ h)
  simp only [Fin.val_zero,Fin.val_last] at H
  omega

theorem StripChain.room_role {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (hSlots : board.slotsInjective mouth state)
    (a b : Fin T) (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (hHead : roomPairMeet mouth state a b (board.room (chain.room 0)) = 1)
    (hTail : roomPairMeet mouth state a b (board.room (chain.room (Fin.last (n+1)))) = 1)
    (r : Fin R) :
    RoomRole mouth state chain.choose a b (board.room r) (chain.endpointFlag r) := by
  by_cases hIn : ∃ i, r = chain.room i
  · obtain ⟨i,rfl⟩ := hIn
    by_cases h0 : i = 0
    · subst i
      simp only [StripChain.endpointFlag, true_or, ite_true]
      have hA := (hBoth 0 a (Or.inl rfl)).1
      have hB := (hBoth 0 b (Or.inr rfl)).1
      rw [Fin.castSucc_zero] at hA hB
      exact endpoint_role_from_common_mouth board state mouth chain.choose hSlots a b hab
        (chain.room 0) (chain.strip 0) (chain.side 0) ((chain.chosen _).mpr ⟨0,rfl⟩)
        hA hB (fun d s hd hh => chain.first_only_mouth d s hh hd) hHead
    · by_cases hL : i = Fin.last (n+1)
      · subst i
        simp only [StripChain.endpointFlag,or_true,ite_true]
        have hA := (hBoth (Fin.last n) a (Or.inl rfl)).2
        have hB := (hBoth (Fin.last n) b (Or.inr rfl)).2
        rw [Fin.succ_last] at hA hB
        exact endpoint_role_from_common_mouth board state mouth chain.choose hSlots a b hab
          (chain.room (Fin.last (n+1))) (chain.strip (Fin.last n)) (!chain.side (Fin.last n))
          ((chain.chosen _).mpr ⟨Fin.last n,rfl⟩) hA hB
          (fun d s hd hh => chain.last_only_mouth d s hh hd) hTail
      · let before : Fin (n+1) := i.pred h0
        have hV : i.val ≠ n+1 := fun hi => hL (Fin.ext hi)
        let after : Fin (n+1) := ⟨i.val,by have := i.isLt; omega⟩
        have hBefore : before.succ = i := Fin.succ_pred i h0
        have hAfter : after.castSucc = i := Fin.ext rfl
        have hIdx : before ≠ after := by
          intro h
          have hBv := congrArg Fin.val hBefore
          rw [h] at hBv
          simp only [Fin.val_succ,after] at hBv
          omega
        have hN0 : chain.room i ≠ chain.room 0 := fun h => h0 (chain.roomInjective i 0 h)
        have hNL : chain.room i ≠ chain.room (Fin.last (n+1)) :=
          fun h => hL (chain.roomInjective i _ h)
        simp only [StripChain.endpointFlag,hN0,hNL,or_self,ite_false]
        have hA1 := (hBoth before a (Or.inl rfl)).2
        have hA2 := (hBoth after a (Or.inl rfl)).1
        have hB1 := (hBoth before b (Or.inr rfl)).2
        have hB2 := (hBoth after b (Or.inr rfl)).1
        rw [hBefore] at hA1 hB1
        rw [hAfter] at hA2 hB2
        exact middle_role_from_two_mouths board state mouth chain.choose a b hab (chain.room i)
          (chain.strip before) (chain.strip after) (!chain.side before) (chain.side after)
          (fun h => hIdx (chain.stripInjective _ _ h))
          ((chain.chosen _).mpr ⟨before,rfl⟩) ((chain.chosen _).mpr ⟨after,rfl⟩)
          hA1 hA2 hB1 hB2
  · have hN0 : r ≠ chain.room 0 := fun h => hIn ⟨0,h⟩
    have hNL : r ≠ chain.room (Fin.last (n+1)) := fun h => hIn ⟨Fin.last (n+1),h⟩
    simp only [StripChain.endpointFlag,hN0,hNL,or_self,ite_false]
    apply RoomRole.untouched
    intro q hq
    have hAux (p : Port C) (hp : q.mentions p) : Port.inert chain.choose p := by
      cases p with
      | terminal t => trivial
      | mouth c side =>
        have H := board.properMouth r q hq c side hp
        exact chain.no_choice_outside c side (fun i h => hIn ⟨i,H.symm.trans h.symm⟩)
    exact Or.inr ⟨hAux _ (Or.inl rfl),hAux _ (Or.inr rfl)⟩

theorem sum_map_perm {β : Type} (f : β → Nat) {l r : List β} (h : l.Perm r) :
    (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap _ _ _ =>
    simp only [List.map_cons,List.sum_cons]
    omega
  | trans p q hp hq => exact hp.trans hq

theorem two_flags_sum {β : Type} [DecidableEq β] (l : List β) (p q : β)
    (hN : l.Nodup) (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) :
    (l.map fun r => if r = p ∨ r = q then 1 else 0).sum = 2 := by
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hp
  have hp' : l.Perm (p :: (pre ++ post)) := he ▸ List.perm_middle
  obtain (hq' | hq') := List.mem_cons.mp (hp'.mem_iff.mp hq)
  · exact (hne hq'.symm).elim
  obtain ⟨pre',post',he'⟩ := List.mem_iff_append.mp hq'
  let tail := pre' ++ post'
  have Htmp : (pre ++ post).Perm (q :: tail) := he' ▸ List.perm_middle
  have H : l.Perm (p :: q :: tail) := hp'.trans (Htmp.cons p)
  have ⟨hP,hQ⟩ := List.nodup_cons.mp (H.nodup_iff.mp hN)
  have hpT : p ∉ tail := fun h => hP (List.mem_cons_of_mem _ h)
  have hqT : q ∉ tail := (List.nodup_cons.mp hQ).1
  let f : β → Nat := fun r => if r = p ∨ r = q then 1 else 0
  have hZ : (tail.map f).sum = 0 := by
    have hz (x : β) (hx : x ∈ tail) : f x = 0 := by
      have hn₁ : x ≠ p := fun h => hpT (h ▸ hx)
      have hn₂ : x ≠ q := fun h => hqT (h ▸ hx)
      simp [f,hn₁,hn₂]
    rw [List.map_congr_left hz]
    induction tail with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have HW := sum_map_perm f H
  change (l.map f).sum = _
  rw [HW]
  simp [f, hZ]

theorem subchain_of_room_roles {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (state : LaneState C T) (choose : Fin C → Bool) (a b : Fin T)
    (rooms : List (Fin R)) (flag : Fin R → Nat)
    (roles : ∀ r ∈ rooms, RoomRole mouth state choose a b (board.room r) (flag r)) :
    SubchainRole mouth state choose a b (rooms.map board.room) (rooms.map flag).sum := by
  induction rooms with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact .cons (roles r List.mem_cons_self)
      (ih fun rr hrr => roles rr (List.mem_cons_of_mem _ hrr))

/-- The selected common chain now yields an actual global patch directly
from the structural strip and room predicates, not from any assumed room roles. -/
theorem StripChain.produces_patch {C T R n : Nat} {roomOf : Fin C → Bool → Fin R}
    (chain : StripChain C R roomOf n) (board : RoutingBoard C T R roomOf)
    (mouth : Fin C → Bool → Fin T → Nat) (state : LaneState C T)
    (hSlots : board.slotsInjective mouth state)
    (a b : Fin T) (hab : a ≠ b) (hBoth : chain.bothTraverse board a b)
    (hHead : roomPairMeet mouth state a b (board.room (chain.room 0)) = 1)
    (hTail : roomPairMeet mouth state a b (board.room (chain.room (Fin.last (n+1)))) = 1) :
    SubchainRole mouth state chain.choose a b ((List.finRange R).map board.room) 2 := by
  have hRole := subchain_of_room_roles board mouth state chain.choose a b (List.finRange R)
    chain.endpointFlag (fun r _ => chain.room_role board mouth state hSlots a b hab hBoth hHead hTail r)
  have hFlags := two_flags_sum (List.finRange R) (chain.room 0) (chain.room (Fin.last (n+1)))
    (List.nodup_finRange R) (List.mem_finRange _) (List.mem_finRange _) chain.ends_distinct
  change ((List.finRange R).map chain.endpointFlag).sum = 2 at hFlags
  rw [hFlags] at hRole
  exact hRole

/-- At one global minimizer there is no pair with two crossings at the ends
of a genuine simple shared strip chain used by both threads. This conclusion
assumes only route incidence, distinct slots, and actual crossings at the two
ends of the proposed shared chain. -/
theorem board_minimizer_forbids_shared_chain {C T R : Nat} {roomOf : Fin C → Bool → Fin R}
    (board : RoutingBoard C T R roomOf) (mouth : Fin C → Bool → Fin T → Nat)
    (hSlots : ∀ state : LaneState C T, board.slotsInjective mouth state) :
    ∃ state : LaneState C T,
      (∀ s', ArrangementEnergy mouth ((List.finRange R).map board.room) state ≤
        ArrangementEnergy mouth ((List.finRange R).map board.room) s') ∧
      ∀ n : Nat, ∀ chain : StripChain C R roomOf n, ∀ a b : Fin T, a ≠ b →
        chain.bothTraverse board a b →
        roomPairMeet mouth state a b (board.room (chain.room 0)) = 1 →
        roomPairMeet mouth state a b (board.room (chain.room (Fin.last (n+1)))) = 1 → False := by
  obtain ⟨s,hMin,hNo⟩ :=
    lane_minimizer_no_certified_crossing_chain mouth ((List.finRange R).map board.room)
  exact ⟨s,hMin,fun _ chain a b hab hBoth hHead hTail =>
    hNo chain.choose a b (chain.produces_patch board mouth s (hSlots s) a b hab hBoth hHead hTail)⟩

end Kuratowski.CorridorOrder

#print axioms Kuratowski.CorridorOrder.StripChain.produces_patch
#print axioms Kuratowski.CorridorOrder.board_minimizer_forbids_shared_chain
