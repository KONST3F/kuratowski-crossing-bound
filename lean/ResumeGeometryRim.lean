import ResumeGeometryColour
import ResumeGeometryGround

/-! Each unpaired physical end at an old vertex is either an anchor, a
singleton departure, a thread arrival or the return to an anchor.  This
is a partition of actual edge incidences, not just of their labels. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev Return (C : P.Com) :=
  {l : Leg P.D F C (P.a C) // l.val.label.val = (P.a C).label.val}
abbrev Rim := P.Extra ⊕ P.Thread ⊕ ((C : P.Com) × P.Return C)
abbrev MouthSlot := P.Com ⊕ P.Rim

def atSite : P.MouthSlot → On P.D
  | .inl C => (P.a C).label
  | .inr (.inl e) => P.lo e
  | .inr (.inr (.inl r)) => P.target r
  | .inr (.inr (.inr ⟨C,_⟩)) => (P.a C).label

def slotEdge : P.MouthSlot → F
  | .inl C => (P.a C).edge
  | .inr (.inl e) => ⟨e.val,(P.extra_data e).1⟩
  | .inr (.inr (.inl r)) => ⟨P.edge r,P.edge_active r⟩
  | .inr (.inr (.inr ⟨_,l⟩)) => l.val.val.edge

abbrev legalSocket (x : P.MouthSlot) (r : ℕ) : Prop :=
  match site P.D (P.atSite x) with
  | .inl a => Mode.vertexCode k a ∈ (P.M.chambers[r]?).getD []
  | .inr i => r = P.M.markFace i

structure Seating where
  seats : P.MouthSlot → ℕ
  order : List P.MouthSlot
  clean : order.Nodup
  full : ∀ s, s ∈ order
  legal : ∀ s, P.legalSocket s (seats s)

abbrev FeetOrExtras := ((C : P.Com) × Foot P.D F C) ⊕ P.Extra × Bool

def toRep : P.MouthSlot → P.FeetOrExtras
  | .inl C => .inl ⟨C,P.a C⟩
  | .inr (.inl e) => .inr (e,false)
  | .inr (.inr (.inl (.inl ⟨C,l⟩))) => .inl ⟨C,l.val.val⟩
  | .inr (.inr (.inl (.inr e))) => .inr (e,true)
  | .inr (.inr (.inr ⟨C,l⟩)) => .inl ⟨C,l.val.val⟩

def ofRep : P.FeetOrExtras → P.MouthSlot
  | .inl ⟨C,f⟩ =>
    if h : f=P.a C then .inl C else
    if h' : f.label.val=(P.a C).label.val then .inr (.inr (.inr ⟨C,⟨⟨f,h⟩,h'⟩⟩))
    else .inr (.inr (.inl (.inl ⟨C,⟨⟨f,h⟩,h'⟩⟩)))
  | .inr (e,false) => .inr (.inl e)
  | .inr (e,true) => .inr (.inr (.inl (.inr e)))

def slotRep : P.MouthSlot ≃ P.FeetOrExtras where
  toFun := P.toRep
  invFun := P.ofRep
  left_inv := by
    rintro (C|e|((⟨C,l⟩|e)|⟨C,l⟩))
    · simp [toRep,ofRep]
    · rfl
    · simp [toRep,ofRep,l.val.property,l.property]
    · rfl
    · simp [toRep,ofRep,l.val.property,l.property]
  right_inv := by
    rintro (⟨C,f⟩|⟨e,(_|_)⟩)
    · rw [ofRep]
      split
      next h => subst f; rfl
      next => split <;> rfl
    · rfl
    · rfl

def repEdge : P.FeetOrExtras → F
  | .inl ⟨_,f⟩ => f.edge
  | .inr (e,_) => ⟨e.val,(P.extra_data e).1⟩

def repSite : P.FeetOrExtras → On P.D
  | .inl ⟨_,f⟩ => f.label
  | .inr (e,false) => P.lo e
  | .inr (e,true) => P.hi e

theorem slotRep_edge (x : P.MouthSlot) : P.repEdge (P.slotRep x) = P.slotEdge x := by
  rcases x with C|e|((⟨C,l⟩|e)|⟨C,l⟩) <;> rfl

theorem slotRep_site (x : P.MouthSlot) : P.repSite (P.slotRep x) = P.atSite x := by
  rcases x with C|e|((⟨C,l⟩|e)|⟨C,l⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Subtype.ext l.property

theorem extra_ne (e : P.Extra) : P.lo e ≠ P.hi e := by
  intro h
  have H := P.extra_joins e
  rw [h] at H
  apply P.simple.1 e.val
  rcases H with h|h <;> rw [h]
  
theorem foot_ne_extra {C : P.Com} (f : Foot P.D F C) (e : P.Extra) : f.edge.val ≠ e.val := by
  intro h
  apply f.inner.property
  have H := f.joins
  rw [h] at H
  rcases H.incident_left with h|h
  · exact h ▸ (P.extra_data e).2.2.1
  · exact h ▸ (P.extra_data e).2.2.2.1

theorem slot_unique {x y : P.MouthSlot} (he : P.slotEdge x = P.slotEdge y)
    (hv : P.atSite x = P.atSite y) : x=y := by
  rw [←P.slotRep_site,←P.slotRep_site] at hv
  rw [←P.slotRep_edge,←P.slotRep_edge] at he
  apply P.slotRep.injective
  generalize P.slotRep x = a, P.slotRep y = b at *
  rcases a with ⟨C,f⟩|⟨e,i⟩ <;> rcases b with ⟨D,g⟩|⟨l,j⟩
  · have eq : C=D := Foot.group_unique P.D F f g (congrArg Subtype.val he)
    subst D
    rw [foot_id_inj P.D F C he]
  · exact (P.foot_ne_extra f l (congrArg Subtype.val he)).elim
  · exact (P.foot_ne_extra g e (congrArg Subtype.val he.symm)).elim
  · have eq : e=l := Subtype.ext (congrArg (fun x : F => x.val) he)
    subst l
    cases i <;> cases j
    · rfl
    · exact (P.extra_ne e hv).elim
    · exact (P.extra_ne e hv.symm).elim
    · rfl

end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.slot_unique
