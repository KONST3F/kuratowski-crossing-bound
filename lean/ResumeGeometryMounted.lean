import ResumeGeometrySequence
import GraftSocketKeys
import Kuratowski.MarkedSketch

/-! The slotted surface after all exterior trees are mounted.  Each tip
has an address inherited either from a core slot or from the single
grafted interval at the corresponding anchor. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open RoomSplice Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)

abbrev Paper := P.Letter P.Widths
abbrev Script := P.GraftDart P.Paper

def socketToGap (n : P.M.Segment → ℕ) : P.Sockets n → P.Gap n
  | .inl r => .inl (.inr r)
  | .inr w => .inr w

def footPrint : P.SocketKey → P.Gap P.Widths
  | .inl s => P.socketToGap P.Widths s
  | .inr ⟨C,_⟩ => .inl (.inl C)

structure Mounted where
  U : P.Seating
  Q : Ground P (P.Joint P.Widths) P.Paper (P.Sockets P.Widths)
  cs : List P.Com
  hc : cs.Nodup
  full : ∀ C, C ∈ cs
  B : Surface P.Script
  hf : B.fs = expandBook (blocks (cs.map (Q.attachment P))) (Q.liftSurface P).fs
  hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs)
  he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList)
  hs : U.seats=P.chairs
  pages : Q.fs=U.pages P.Widths
  anchor : ∀ C, Q.anchor C = .inr (.inl (.inl C))
  slot : ∀ s, Q.slot s = .inr (P.socketToGap P.Widths s)
  W : P.M.Window P.Widths → Option F
  rim_owner : ∀ r, Q.owner (Q.slot (.inl r)) = .inl (P.atSite (.inr r)).val
  rim_colour : ∀ r, Q.colour (Q.slot (.inl r)) = some (P.slotEdge (.inr r))
  track_owner : ∀ j b, Q.owner (Q.slot (.inr (j,b))) = .inr (.inr j)
  track_colour : ∀ j b, Q.colour (Q.slot (.inr (j,b))) = W j

theorem private_room (p : P.PrivateJob) (b : Bool) (U : P.Seating) (hs : U.seats=P.chairs) :
    U.gapRoom P.Widths (P.footPrint (P.tipSocket (.inr (p,b)))) = P.privateRoom p := by
  rcases p with ⟨C,e⟩|⟨C,l⟩ <;> cases b <;> rw [privateRoom] <;>
    simp only [tipSocket,footPrint,socketToGap,Seating.gapRoom,hs]; rfl

theorem person_gap (t : P.Thread) (b : Bool) :
    P.footPrint (P.tagToSocket (.inl (t,b))) = .inl (P.person t b) := by
  cases b <;> rcases t with ⟨C,l⟩|e <;> rfl

theorem primary_gap (a : P.Tag) :
    P.gapSite P.Widths (P.footPrint (P.tagToSocket a)) = P.primary a := by
  rcases a with ⟨t,b⟩|⟨i,b,j⟩
  · rw [person_gap,gapSite,person_pos,primary]
  · rfl

namespace Mounted
variable {P} (M : P.Mounted)

abbrev words (i : ℕ) := (M.B.fs[i]?).getD []
abbrev keyRoom (x : P.SocketKey) := M.U.gapRoom P.Widths (P.footPrint x)
abbrev tip (x : P.SocketKey) := M.Q.allSlots P x
abbrev flock := blocks (M.cs.map (M.Q.attachment P))

theorem words_eq (i : ℕ) :
    M.words i = expandWord M.flock ((M.U.boundary P.Widths i).map Sum.inl) := by
  unfold words
  rw [M.Q.post_words P M.cs M.B M.hf,M.pages,M.U.boundary_eq]

theorem words_clean : M.B.fs.flatten.Nodup := M.B.faceInventory.nodup M.B.clean

theorem sheet_clean (i : ℕ) : (M.words i).Nodup := by
  unfold words
  cases he : M.B.fs[i]? with
  | none => exact List.nodup_nil
  | some l => exact (List.nodup_flatten.mp M.words_clean).1 _ (List.mem_of_getElem? he)

theorem inside (x : P.SocketKey) :
    M.tip x ∈ Sum.inl (Sum.inr (P.footPrint x)) :: M.flock (.inl (.inr (P.footPrint x))) := by
  rcases x with s|⟨C,a⟩
  · change Sum.inl (M.Q.slot s) ∈ _
    rw [M.slot]
    exact List.mem_cons_self
  · have H := M.Q.slot_in_block P M.cs M.hc C (M.full C) a
    rw [M.anchor] at H
    exact H

theorem appears (x : P.SocketKey) : M.tip x ∈ M.words (M.keyRoom x) := by
  rw [M.words_eq]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,M.U.gap_at P.Widths (P.footPrint x),rfl⟩,
    M.inside x⟩

theorem strictly_before {x y : P.SocketKey} {i : ℕ}
    (h : [Sum.inr (P.footPrint x),Sum.inr (P.footPrint y)].Sublist (M.U.boundary P.Widths i)) :
    [M.tip x,M.tip y].Sublist (M.words i) := by
  rw [M.words_eq]
  exact slot_order _ (h.map Sum.inl) (M.inside x) (M.inside y)

theorem only_here (x : P.SocketKey) {i : ℕ} (h : M.tip x ∈ M.words i) : M.keyRoom x = i := by
  have H := M.appears x
  have le (r : ℕ) (hm : M.tip x ∈ M.words r) : r < M.B.fs.length := by
    by_contra! h
    rw [words,List.getElem?_eq_none h] at hm
    exact List.not_mem_nil hm
  have hi := le _ h
  have hj := le _ H
  rw [words,List.getElem?_eq_getElem hi] at h
  rw [words,List.getElem?_eq_getElem hj] at H
  have hd := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp M.words_clean).2
  rcases lt_trichotomy (M.keyRoom x) i with hl|hl|hl
  · exact (List.disjoint_left.mp (hd _ _ hj hi hl) H h).elim
  · exact hl
  · exact (List.disjoint_left.mp (hd _ _ hi hj hl) h H).elim

end Mounted
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Mounted.only_here
