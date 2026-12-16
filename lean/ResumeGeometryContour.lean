import ResumeGeometryAddress

/-! A physical slot index is the order of the actual stub in the open
contour. Under grafting this becomes one contiguous block on one page. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open RoomSplice Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)

theorem read_order {α β : Type} {l : List α} {f : α → Option β} {x y : β}
    (h : [x,y].Sublist (l.filterMap f)) :
    ∃ a b, [a,b].Sublist l ∧ f a = some x ∧ f b = some y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have skip (hs : [x,y].Sublist (l.filterMap f)) :
        ∃ c b, [c,b].Sublist (a :: l) ∧ f c = some x ∧ f b = some y := by
      obtain ⟨c,b,H,hc,hb⟩ := ih hs
      exact ⟨c,b,H.cons a,hc,hb⟩
    rw [List.filterMap_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; exact skip h
    | some b =>
      rw [ha] at h
      rcases List.sublist_cons_iff.mp h with hs|⟨r,hb,hr⟩
      · exact skip hs
      cases hb
      obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp (List.singleton_sublist.mp hr)
      exact ⟨a,c,(List.singleton_sublist.mpr hc).cons_cons a,ha,he⟩

def readHalf (C : P.Com) (x : P.ComToken C) : Option (E × Bool) :=
  (readStub (P.tree C) x).map (physicalHalf P.D F C (P.tree C) (P.a C))

theorem ports_tail (C : P.Com) :
    P.ports C = (@Stem.tail _ _ (P.componentStem C)).filterMap (P.readHalf C) := by
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  let B := activeNotch P.D F C (P.tree C) (P.a C) P.simple.1
  change B.endpointContour.leaves.map _ = _
  rw [RootedBook.endpointContour,RootedBook.listContour_leaves,exposed,List.map_filterMap]
  rfl

theorem readHalf_eq (C : P.Com) (a : P.ComHalf C) (x : P.ComToken C)
    (h : P.readHalf C x = some a.val) : x = stub (P.tree C) (P.slotStub C a) := by
  obtain ⟨s,hs,he⟩ := Option.map_eq_some_iff.mp h
  have H := half_injective P.D F C (P.tree C) (P.a C) (he.trans (P.slotStub_spec C a).symm)
  exact (readStub_eq _).mp (H ▸ hs)

theorem stub_order (C : P.Com) {a b : P.ComHalf C}
    (h : (P.ports C).idxOf a.val < (P.ports C).idxOf b.val) :
    [stub (P.tree C) (P.slotStub C a),stub (P.tree C) (P.slotStub C b)].Sublist
      (@Stem.tail _ _ (P.componentStem C)) := by
  have H := pair_of_addr b.property h
  conv at H => rhs; rw [P.ports_tail C]
  obtain ⟨x,y,hxy,hx,hy⟩ := read_order H
  rwa [P.readHalf_eq C a x hx,P.readHalf_eq C b y hy] at hxy

namespace Mounted
set_option synthInstance.maxSize 4096
variable {P} (M : P.Mounted)

theorem block_at (C : P.Com) :
    (M.Q.attachment P C).tree.block.Sublist (M.words (M.U.seats (.inl C))) := by
  have hN : ((M.cs.map (M.Q.attachment P)).map Attachment.anchor).Nodup := by
    rw [List.map_map]
    exact M.hc.map (Sum.inl_injective.comp M.Q.anchors_unique)
  have he := blocks_selected _ (M.Q.attachment P C) (List.mem_map.mpr ⟨C,M.full C,rfl⟩) hN
  have h : (M.Q.attachment P C).anchor ∈
      (M.U.boundary P.Widths (M.U.seats (.inl C))).map Sum.inl := by
    change Sum.inl (M.Q.anchor C) ∈ _
    rw [M.anchor]
    exact List.mem_map_of_mem (M.U.gap_at P.Widths (.inl (.inl C)))
  have hh := (List.singleton_sublist.mpr h).flatMap (fun x => x::M.flock x)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hh
  rw [M.words_eq,← he]
  exact ((List.Sublist.refl _).cons _).trans hh

theorem stub_pair (C : P.Com) {x y : P.ComHalf C}
    (h : (P.ports C).idxOf x.val < (P.ports C).idxOf y.val) :
    [M.tip (.inr ⟨C,x⟩),M.tip (.inr ⟨C,y⟩)].Sublist (M.words (M.U.seats (.inl C))) := by
  apply List.Sublist.trans _ (M.block_at C)
  exact List.sublist_append_of_sublist_left ((P.stub_order C h).map (P.insideInk P.Paper C))

theorem inner {i : ℕ} {r s : P.Thread}
    (hr : M.address.tag (.inl (r,false)) ∈ M.address.words i)
    (he : P.deck r=P.deck s) (h : P.portRank r<P.portRank s) :
    M.address.rank i (.inl (r,false)) < M.address.rank i (.inl (s,false)) := by
  rcases r with ⟨C,l⟩|e <;> rcases s with ⟨D,m⟩|f <;> simp only [deck,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at he
  · subst D
    rw [← M.seat_room hr]
    exact typed_addr (M.sheet_clean _) (M.stub_pair C
      (x:=P.physicalSlot C (.inr l.val)) (y:=P.physicalSlot C (.inr m.val)) h)
  · subst f
    exact (lt_irrefl _ h).elim

theorem address_sketch : M.address.Sketch M.U where
  seats := M.hs
  valid _ _ := M.valid
  trend _ _ _ := M.trend
  marks _ _ _ _ _ _ hr _ := M.marks hr
  tracks := M.tracks
  mouth _ _ _ _ _ := M.mouth
  inner _ _ _ hr _ := M.inner hr

end Mounted
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Mounted.address_sketch
