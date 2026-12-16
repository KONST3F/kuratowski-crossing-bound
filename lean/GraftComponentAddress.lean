import GraftAddress

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S : Type} [DecidableEq α]

def ComHalf (C : P.Com) := {e : E×Bool // e∈P.ports C}

def physicalSlot (C : P.Com) (s : PhysicalStub P.D F C (P.tree C) (P.a C)) :
    P.ComHalf C := by
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  let B := activeNotch P.D F C (P.tree C) (P.a C) P.simple.1
  refine ⟨physicalHalf P.D F C (P.tree C) (P.a C) s,?_⟩
  exact List.mem_map.mpr ⟨s,B.endpointContour_exact.2 s,rfl⟩

theorem physicalSlot_surj (C : P.Com) : Function.Surjective (P.physicalSlot C) := by
  intro u
  obtain ⟨s,_,h⟩ := List.mem_map.mp u.property
  exact ⟨s,Subtype.ext h⟩

def slotStub (C : P.Com) : P.ComHalf C ↪ PhysicalStub P.D F C (P.tree C) (P.a C) where
  toFun x := (P.physicalSlot_surj C x).choose
  inj' := by
    intro x y he
    have H := congrArg (P.physicalSlot C) he
    exact ((P.physicalSlot_surj C x).choose_spec).symm.trans (H.trans (P.physicalSlot_surj C y).choose_spec)

theorem slotStub_spec (C : P.Com) (x : P.ComHalf C) :
    physicalHalf P.D F C (P.tree C) (P.a C) (P.slotStub C x)=x.val :=
  congrArg Subtype.val (P.physicalSlot_surj C x).choose_spec

def Ground.allSlots (Q : Ground P J α S) : (S ⊕ Σ C : P.Com, P.ComHalf C) ↪ P.GraftDart α where
  toFun
  | .inl s => .inl (Q.slot s)
  | .inr ⟨C,x⟩ => P.insideInk α C (RootedNotch.stub (P.tree C) (P.slotStub C x))
  inj' := by
    rintro (a|⟨C,x⟩) (b|⟨D,y⟩) h
    · exact congrArg Sum.inl (Q.slots_unique (Sum.inl.inj h))
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      have hCD := congrArg Sigma.fst h'
      change C = D at hCD
      subst D
      have hh := (P.insideInk α C).injective h
      have H := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hh))
      exact congrArg Sum.inr (congrArg (Sigma.mk C) ((P.slotStub C).injective H))

theorem Ground.attach_shape (Q : Ground P J α S) (cs : List P.Com) (hcs : cs.Nodup) :
    ∃ B : Surface (P.GraftDart α),
      B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs) ∧
      B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList) ∧
      B.fs = RoomSplice.expandBook (blocks (cs.map (Q.attachment P))) (Q.liftSurface P).fs := by
  obtain ⟨B,hv,he,hf⟩ := Q.attach_surface P cs hcs
  refine ⟨B,hv,he,?_⟩
  let ls := cs.map (Q.attachment P)
  have hn : (ls.map Attachment.anchor).Nodup := by
    simp only [ls,List.map_map]
    exact hcs.map (Sum.inl_injective.comp Q.anchors_unique)
  have hA (a) (ha : a ∈ ls) (b) (hb : b ∈ ls) : b.anchor ∉ a.tree.block := by
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨D,_,rfl⟩ := List.mem_map.mp hb
    intro H
    have hh : Sum.inl (Q.anchor D) ∈ (Q.attachment P C).tree.vs.flatten := by
      apply (Q.attachment P C).tree.inventory.mem_iff.mpr
      have n : (Q.attachment P D).anchor ∉ [(Q.attachment P C).tree.root] := by
        intro he
        have hN := List.mem_singleton.mp he
        change Sum.inl (Q.anchor D) = Sum.inr _ at hN
        cases hN
      exact List.mem_cons_of_mem _ ((List.mem_append.mp H).resolve_right n)
    change Sum.inl _ ∈ (((P.componentStem C).vs).map (List.map (P.insideInk α C))).flatten at hh
    rw [flatten_map] at hh
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hh
    cases hx
  have K := inlay_normalForm ls (Q.liftSurface P).fs hn hA
  rw [← K]
  simpa only [ls,List.foldl_map] using hf

end
end Kuratowski.OnePart.Plan
