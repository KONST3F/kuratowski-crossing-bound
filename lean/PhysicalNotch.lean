import RootedNotchGeometry
import NativeProtectedAllocation

/-! The two distinct physical half-edges of each non-tree internal edge,
and the one interior half-edge of each non-anchor foot, are exactly the
live notch stubs. The omitted anchor leg has its own single boundary port. -/
namespace Kuratowski.CoreBridges.Omega.PhysicalNotch
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter Trace LabelContraction RootedNotch
open PL

variable {V E : Type} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
variable (TD : TreeData (frame X F C).inside) (anchor : Foot X F C)

abbrev PhysicalStub :=
  ({e : InsideE X F C // e∉TD.edges} × Bool) ⊕ {l : Foot X F C // l≠anchor}

def halfEnd (e : E) (b : Bool) : V :=
  if b then (G.ends e).2 else (G.ends e).1

def footSide (f : Foot X F C) : Bool :=
  if (G.ends f.edge.val).1=f.inner.val then false else true

omit [Fintype V] in
theorem footSide_inner (f : Foot X F C) : halfEnd (G:=G) f.edge.val (footSide X F C f)=f.inner.val := by
  by_cases h : (G.ends f.edge.val).1=f.inner.val
  · simp [halfEnd,footSide,h]
  · have H : (G.ends f.edge.val).2=f.inner.val := f.joins.incident_left.resolve_left h
    simp [halfEnd,footSide,h,H]

omit [Fintype V] in
theorem footSide_other (f : Foot X F C) : halfEnd (G:=G) f.edge.val (!(footSide X F C f))=f.label.val := by
  rcases f.joins with h|h
  · have h₀ : (G.ends f.edge.val).1=f.inner.val := congrArg Prod.fst h
    rw [footSide,ite_eq_left h₀]
    simp [halfEnd,h]
  · have hn : (G.ends f.edge.val).1≠f.inner.val := by
      intro h₀
      have hh := (congrArg Prod.fst h).symm.trans h₀
      exact f.inner.property (hh ▸ f.label.property)
    rw [footSide,ite_eq_right hn]
    simp [halfEnd,h]

def physicalHalf : PhysicalStub X F C TD anchor → E × Bool
  | .inl (e,b) => (e.val.val.val,b)
  | .inr f => (f.val.edge.val,footSide X F C f.val)

def stubOwner : PhysicalStub X F C TD anchor → InsideV X F C
  | .inl (e,b) => if b then ((frame X F C).inside.ends e.val).2
      else ((frame X F C).inside.ends e.val).1
  | .inr f => ((frame X F C).foot f.val).1

theorem stub_owner_exact (s : PhysicalStub X F C TD anchor) :
    (stubOwner X F C TD anchor s).val.val =
      halfEnd (G:=G) (physicalHalf X F C TD anchor s).1 (physicalHalf X F C TD anchor s).2 := by
  rcases s with (⟨e,b⟩|f)
  · cases b <;> rfl
  · exact (footSide_inner X F C f.val).symm

theorem actualInternal_ne_foot (e : InsideE X F C) (f : Foot X F C) :
    e.val.val≠f.edge.val := by
  intro h
  have H := (coordinateEmbed X F C).injective (show
    coordinateEmbed X F C (.inl e)=coordinateEmbed X F C (.inr f) from h)
  cases H

theorem half_injective : Function.Injective (physicalHalf X F C TD anchor) := by
  rintro (⟨e,b⟩|f) (⟨e',b'⟩|f') h
  · have h₀ : e.val.val.val=e'.val.val.val := congrArg Prod.fst h
    have h₁ : b=b' := congrArg (fun z : E × Bool => z.2) h
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext h₀))) h₁)
  · exact (actualInternal_ne_foot X F C e.val f'.val (congrArg Prod.fst h)).elim
  · exact (actualInternal_ne_foot X F C e'.val f.val (congrArg Prod.fst h).symm).elim
  · have h₀ : f.val.edge.val=f'.val.edge.val := congrArg Prod.fst h
    exact congrArg Sum.inr (Subtype.ext (foot_id_inj X F C (Subtype.ext h₀)))

theorem stub_not_anchor (s : PhysicalStub X F C TD anchor) :
    (physicalHalf X F C TD anchor s).1≠anchor.edge.val := by
  rcases s with (⟨e,_⟩|f)
  · exact actualInternal_ne_foot X F C e.val anchor
  · exact fun h => f.property (foot_id_inj X F C (Subtype.ext h))

def stub_kind (s : PhysicalStub X F C TD anchor) : Sum Unit Bool :=
  match s with
  | .inl _ => .inl ()
  | .inr f => .inr (decide (f.val.label.val=anchor.label.val))

theorem return_exact (f : {l : Foot X F C // l≠anchor}) :
    stub_kind X F C TD anchor (.inr f)=.inr true ↔
      (Sum.inr f : Protected.FC X F C TD anchor) ∈ Protected.Ret X F C TD anchor := by
  rw [Protected.return_iff]
  simp [stub_kind]

def rootOwner : InsideV X F C := ((frame X F C).foot anchor).1

def activeNotch (hG : G.Loopless) :
    letI : Fintype (InsideV X F C) := Fintype.ofFinite _
    letI : Fintype (InsideE X F C) := Fintype.ofFinite _
    letI : Fintype (Foot X F C) := feetFintype X F C
    letI : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
    RootedBook TD (stubOwner X F C TD anchor) (rootOwner X F C anchor) :=
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  RootedNotch.fromTree TD (stubOwner X F C TD anchor) (rootOwner X F C anchor)
    (inside_loops_absent X F C hG)

def physicalPorts (hG : G.Loopless) : List (E × Bool) :=
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  ((activeNotch X F C TD anchor hG).endpointContour.leaves).map (physicalHalf X F C TD anchor)

theorem physicalPorts_exact (hG : G.Loopless) (e : E) (b : Bool) :
    (e,b)∈physicalPorts X F C TD anchor hG ↔
      (∃ i : InsideE X F C, i.val.val=e ∧ i∉TD.edges) ∨
      ∃ f : Foot X F C, f.edge.val=e ∧ f≠anchor ∧ b=footSide X F C f := by
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  let B := activeNotch X F C TD anchor hG
  change (e,b)∈B.endpointContour.leaves.map (physicalHalf X F C TD anchor) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨(⟨i,s⟩|f),_,h⟩
    · exact .inl ⟨i.val,congrArg Prod.fst h,i.property⟩
    · exact .inr ⟨f.val,congrArg Prod.fst h,f.property,(congrArg Prod.snd h).symm⟩
  · rintro (⟨i,rfl,hi⟩|⟨f,rfl,hf,rfl⟩)
    · exact ⟨.inl (⟨i,hi⟩,b),B.endpointContour_exact.2 _,rfl⟩
    · exact ⟨.inr ⟨f,hf⟩,B.endpointContour_exact.2 _,rfl⟩

theorem physicalPorts_nodup (hG : G.Loopless) :
    (physicalPorts X F C TD anchor hG).Nodup := by
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  let B := activeNotch X F C TD anchor hG
  exact List.Nodup.map (half_injective X F C TD anchor) B.endpointContour_exact.1

def anchorHalf : E × Bool := (anchor.edge.val,footSide X F C anchor)

theorem anchor_not_exposed (hG : G.Loopless) :
    anchorHalf X F C anchor ∉ physicalPorts X F C TD anchor hG := by
  intro h
  rcases (physicalPorts_exact X F C TD anchor hG _ _).mp h with (⟨e,he,_⟩|⟨f,h₀,h₁,_⟩)
  · exact actualInternal_ne_foot X F C e anchor he
  · exact h₁ (foot_id_inj X F C (Subtype.ext h₀))

def componentNotch (hConn : ConnectedAfterTwo G F) (hG : G.Loopless) :
    let T := Protected.componentTree X F C hG
    let a := Protected.chosenFoot X F C hConn
    letI : Fintype (InsideV X F C) := Fintype.ofFinite _
    letI : Fintype (InsideE X F C) := Fintype.ofFinite _
    letI : Fintype (Foot X F C) := feetFintype X F C
    letI : Fintype (PhysicalStub X F C T a) := Fintype.ofFinite _
    RootedBook T (stubOwner X F C T a) (rootOwner X F C a) :=
  activeNotch X F C (Protected.componentTree X F C hG) (Protected.chosenFoot X F C hConn) hG



end
end Kuratowski.CoreBridges.Omega.PhysicalNotch

