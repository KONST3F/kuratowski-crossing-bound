import GraftOpen

namespace Kuratowski.Rotation.Graft
open Classical RoomSplice
noncomputable section
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem slot_order (add : α → List α) {u : List α} {x y a b : α}
    (h : [x,y].Sublist u) (ha : a ∈ x::add x) (hb : b ∈ y::add y) :
    [a,b].Sublist (expandWord add u) := by
  have H := h.flatMap (fun x => x::add x)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at H
  exact ((List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)).trans H

theorem blocks_selected (ls : List (Attachment α)) (a : Attachment α) (ha : a∈ls)
    (h : (ls.map Attachment.anchor).Nodup) : blocks ls a.anchor = a.tree.block := by
  induction ls with
  | nil => cases ha
  | cons b ls ih =>
    have h' := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl|hs
    · simp [blocks]
    have hn : a.anchor ≠ b.anchor := fun H => h'.1 (List.mem_map.mpr ⟨_,hs,H⟩)
    simp [blocks,hn,ih hs h'.2]

end
end Kuratowski.Rotation.Graft

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open RoomSplice
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S : Type} [DecidableEq α]

theorem Ground.slot_in_block (Q : Ground P J α S) (cs : List P.Com) (hcs : cs.Nodup)
    (C : P.Com) (hC : C∈cs) (x : P.ComHalf C) :
    Q.allSlots P (.inr ⟨C,x⟩) ∈ (Sum.inl (Q.anchor C) ::
      blocks (cs.map (Q.attachment P)) (Sum.inl (Q.anchor C))) := by
  have hN : ((cs.map (Q.attachment P)).map Attachment.anchor).Nodup := by
    rw [List.map_map]
    exact hcs.map (Sum.inl_injective.comp Q.anchors_unique)
  have he := blocks_selected _ (Q.attachment P C) (List.mem_map.mpr ⟨C,hC,rfl⟩) hN
  change _ ∈ (Q.attachment P C).anchor :: blocks (cs.map (Q.attachment P)) (Q.attachment P C).anchor
  rw [he]
  apply List.mem_cons_of_mem
  change P.insideInk α C (stub (P.tree C) (P.slotStub C x)) ∈
    (P.componentStem C).tail.map (P.insideInk α C) ++ _
  apply List.mem_append_left
  apply List.mem_map_of_mem
  have hm := (P.componentStem C).inventory.mem_iff.mp
    (P.component_token_mem C (stub (P.tree C) (P.slotStub C x)))
  rcases List.mem_cons.mp hm with he|h
  · change stub (P.tree C) (P.slotStub C x) = rootPort (P.tree C) at he
    cases he
  · exact h

theorem Ground.post_words (Q : Ground P J α S) (cs : List P.Com) (B : Surface (P.GraftDart α))
    (hf : B.fs = expandBook (blocks (cs.map (Q.attachment P))) (Q.liftSurface P).fs)
    (r : ℕ) :
    (B.fs[r]?.getD []) = expandWord (blocks (cs.map (Q.attachment P))) ((Q.fs[r]?.getD []).map Sum.inl) := by
  rw [hf]
  change ((Q.fs.map (List.map Sum.inl)).map (expandWord _))[r]?.getD [] = _
  rw [List.getElem?_map,List.getElem?_map]
  cases Q.fs[r]? <;> rfl

theorem Ground.post_slot_order (Q : Ground P J α S) (cs : List P.Com) (B : Surface (P.GraftDart α))
    (hf : B.fs = expandBook (blocks (cs.map (Q.attachment P))) (Q.liftSurface P).fs)
    (r : ℕ) (u v : α) (x y : P.GraftDart α)
    (h : [u,v].Sublist (Q.fs[r]?.getD []))
    (hx : x ∈ Sum.inl u :: blocks (cs.map (Q.attachment P)) (Sum.inl u))
    (hy : y ∈ Sum.inl v :: blocks (cs.map (Q.attachment P)) (Sum.inl v)) :
    [x,y].Sublist (B.fs[r]?.getD []) := by
  rw [Q.post_words P cs B hf]
  exact slot_order _ (h.map Sum.inl) hx hy

end
end Kuratowski.OnePart.Plan
