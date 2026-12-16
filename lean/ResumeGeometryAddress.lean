import ResumeGeometryMounted

/-! The address of each exterior edge on the boundary of its chambers.
The geometry is fixed across all choices of track permutations. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open RoomSplice Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable {P : Plan G F k}

namespace Mounted
variable (M : P.Mounted)

theorem person_room (t : P.Thread) (b : Bool) :
    M.keyRoom (P.tagToSocket (.inl (t,b))) = M.U.seats (P.person t b) := by
  rw [keyRoom,P.person_gap,Seating.gapRoom]

def address : P.Address P.Script where
  words := M.words
  tag := P.tagToSocket.trans (M.Q.allSlots P)
  nodup := M.sheet_clean
  fixed := by
    intro t r b hr hn
    have H := M.appears (P.tagToSocket (.inl (t,b)))
    have he := P.M.oriented _ _ (P.valid t) r hr b hn
    rw [M.person_room,M.hs] at H
    rw [he]
    cases b <;> rcases t with ⟨C,l⟩|e <;> exact H
  tracks i b j := M.appears (P.tagToSocket (.inr (i,b,j)))

theorem private_in (p : P.PrivateJob) (b : Bool) :
    M.Q.allSlots P (P.tipSocket (.inr (p,b))) ∈ M.address.words (P.privateRoom p) := by
  have H := M.appears (P.tipSocket (.inr (p,b)))
  rw [keyRoom,P.private_room p b M.U M.hs] at H
  exact H

theorem tag_room {i : ℕ} {a : P.Tag} (h : M.address.tag a ∈ M.address.words i) :
    M.keyRoom (P.tagToSocket a) = i := M.only_here _ h

theorem seat_room {i : ℕ} {r : P.Thread} {b : Bool}
    (h : M.address.tag (.inl (r,b)) ∈ M.address.words i) :
    M.U.seats (P.person r b) = i := (M.person_room r b).symm.trans (M.tag_room h)

theorem valid {i : ℕ} {a : P.Tag} (h : M.address.tag a ∈ M.address.words i) :
    P.M.habitat i (P.primary a) := by
  rcases a with ⟨t,b⟩|⟨s,b,j⟩
  · rw [← M.seat_room h,primary,Mode.habitat,← P.person_pos t b]
    exact M.U.legal _
  · exact M.tag_room h

theorem typed_addr {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hn : l.Nodup) (h : [x,y].Sublist l) : l.idxOf x < l.idxOf y := addr_of_pair hn h

theorem earlier {i : ℕ} {x y : P.Tag}
    (h : [Sum.inr (P.footPrint (P.tagToSocket x)),Sum.inr (P.footPrint (P.tagToSocket y))].Sublist
      (M.U.boundary P.Widths i)) :
    M.address.rank i x < M.address.rank i y :=
  typed_addr (M.sheet_clean i) (M.strictly_before (x:=P.tagToSocket x) (y:=P.tagToSocket y) h)

theorem trend {i : ℕ} {x y : P.Tag} (hx : M.address.tag x ∈ M.address.words i)
    (hy : M.address.tag y ∈ M.address.words i)
    (h : P.M.spot i (P.primary x)<P.M.spot i (P.primary y)) :
    M.address.rank i x < M.address.rank i y := by
  apply M.earlier
  apply M.U.by_spot P.Widths (M.tag_room hx) (M.tag_room hy)
  rwa [P.primary_gap,P.primary_gap]

theorem marks {i : ℕ} {r s : P.Thread} {b c : Bool} {j : k.Edge}
    (hr : M.address.tag (.inl (r,b)) ∈ M.address.words i)
    (h₁ : site P.D (P.stump r b) = .inr j) (h₂ : site P.D (P.stump s c) = .inr j)
    (h : if P.M.readUp j then (P.stump r b).val < (P.stump s c).val
      else (P.stump s c).val < (P.stump r b).val) :
    M.address.rank i (.inl (r,b)) < M.address.rank i (.inl (s,c)) := by
  have hi := M.valid hr
  rw [primary,Mode.habitat,h₁,Mode.home] at hi
  apply M.earlier
  rw [P.person_gap,P.person_gap,hi]
  apply M.U.by_mark P.Widths <;> simp only [P.person_pos] <;> assumption

theorem tracks (s : P.M.Segment) (b : Bool) (j l : Fin P.width)
    (h : if b then l < j else j < l) :
    M.address.trackIdx s b j < M.address.trackIdx s b l := by
  unfold Address.trackIdx
  apply M.earlier
  exact M.U.track_pair P.Widths s b j l h

theorem mouth {i : ℕ} {r s : P.Thread} {b c : Bool}
    (hr : M.address.tag (.inl (r,b)) ∈ M.address.words i)
    (hs : M.address.tag (.inl (s,c)) ∈ M.address.words i)
    (he : P.stump r b=P.stump s c) (h : [P.person r b,P.person s c].Sublist M.U.order) :
    M.address.rank i (.inl (r,b)) < M.address.rank i (.inl (s,c)) := by
  apply M.earlier
  rw [P.person_gap,P.person_gap,← M.seat_room hr]
  exact M.U.at_tie P.Widths ((M.seat_room hr).trans (M.seat_room hs).symm)
    (by rwa [P.person_pos,P.person_pos]) h

theorem address_eq (N : P.Mounted) (hu : M.U = N.U) (hc : M.cs = N.cs) :
    M.address = N.address := by
  have hw : M.words = N.words := by
    funext i
    have ha : M.Q.attachment P = N.Q.attachment P := by
      funext C
      simp only [Ground.attachment,M.anchor,N.anchor]
    rw [M.words_eq,N.words_eq,flock,flock,hu,hc,ha]
  have ht : M.Q.allSlots P = N.Q.allSlots P := by
    ext x
    rcases x with s|⟨C,a⟩
    · change Sum.inl (M.Q.slot s) = Sum.inl (N.Q.slot s)
      rw [M.slot,N.slot]
    · rfl
  unfold address
  simp only [hw,ht]

end Mounted
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Mounted.address_eq
