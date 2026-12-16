import NotchChamber
import PhysicalNotch

/-! The exact old chamber sector and every newly exposed slot are
identified by actual physical edge IDs and endpoint bits. -/
namespace Kuratowski.CoreBridges.Omega.PhysicalNotch
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter Trace LabelContraction RootedNotch Rotation

variable {V E : Type} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
variable (TD : TreeData (frame X F C).inside) (anchor : Foot X F C)

abbrev OldDart (K : Finset E) := K × Bool

def reverseDart {K : Finset E} (d : OldDart K) : OldDart K := (d.1,!d.2)

/-- A cut at a true old chamber side. Its reversed dart is owned by the
actual original terminal of the anchor foot, not a fresh vertex ID. -/
structure RealSector (K : Finset E) (fs : FaceBook (OldDart K)) where
  dart : OldDart K
  tail : List (OldDart K)
  face_mem : dart::tail∈fs
  face_nodup : (dart::tail).Nodup
  old_at : halfEnd (G:=G) (reverseDart dart).1.val (reverseDart dart).2=anchor.label.val
  old_in_core : dart.1.val∈X.edges

inductive Tag (V E : Type)
  | inherited (e : E) (side : Bool)
  | paired (e : E) (side : Bool)
  | live (e : E) (side : Bool)
  | locator (v : V)

variable {K : Finset E} {fs : FaceBook (OldDart K)}

abbrev Port := ChamberInsert.ChToken TD (OldDart K) (PhysicalStub X F C TD anchor)

def physicalTag : Port X F C TD anchor (K:=K) → Tag V E
  | .inl d => .inherited d.1.val d.2
  | .inr (.inl _) => .paired anchor.edge.val (!(footSide X F C anchor))
  | .inr (.inr (.inl u)) => .locator u.val.val
  | .inr (.inr (.inr (.inl (e,b)))) => .paired e.val.val.val b
  | .inr (.inr (.inr (.inr (.inl s)))) => .live (physicalHalf X F C TD anchor s).1
      (physicalHalf X F C TD anchor s).2
  | .inr (.inr (.inr (.inr (.inr _)))) => .paired anchor.edge.val (footSide X F C anchor)

omit [Fintype V] [LinearOrder V] in
theorem physical_face_anchor (sector : RealSector X F C anchor K fs) :
    halfEnd (G:=G) sector.dart.1.val (!sector.dart.2)=anchor.label.val :=
  sector.old_at

omit [Fintype V] in
theorem physical_anchor_dart_port (sector : RealSector X F C anchor K fs) :
    halfEnd (G:=G) anchor.edge.val (!(footSide X F C anchor))=
      halfEnd (G:=G) sector.dart.1.val (!sector.dart.2) :=
  (footSide_other X F C anchor).trans (physical_face_anchor X F C anchor sector).symm

theorem band_physical_support (p : Port X F C TD anchor (K:=K) × Port X F C TD anchor (K:=K))
    (h : p∈ChamberInsert.insertedBands TD) :
    ∃ (e : E) (b : Bool), physicalTag X F C TD anchor p.1=.paired e b ∧
      physicalTag X F C TD anchor p.2=.paired e (!b) ∧ e∈F := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨e.val.val.val,false,rfl,rfl,e.val.val.property⟩
  · have hh := List.mem_singleton.mp h
    subst p
    refine ⟨anchor.edge.val,!(footSide X F C anchor),rfl,?_,anchor.edge.property⟩
    change Tag.paired anchor.edge.val (footSide X F C anchor)=
      Tag.paired anchor.edge.val (!(!(footSide X F C anchor)))
    rw [Bool.not_not]

def actualChamber (hG : G.Loopless) (sector : RealSector X F C anchor K fs) :
    RoomSeams.Chamber (α:=Port X F C TD anchor (K:=K)) :=
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  ChamberInsert.chamber TD (activeNotch X F C TD anchor hG) sector.dart sector.tail sector.face_nodup

omit [LinearOrder V] in
theorem actualChamber_preserves_counts (hG : G.Loopless) (sector : RealSector X F C anchor K fs) :
    (actualChamber X F C TD anchor hG sector).faces.length=1 ∧
      (actualChamber X F C TD anchor hG sector).interior.length =
      (actualChamber X F C TD anchor hG sector).edges.length := by
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  exact ChamberInsert.insertion_counts TD (activeNotch X F C TD anchor hG) _ _ sector.face_nodup

omit [LinearOrder V] in
theorem actualChamber_splice_boundary (hG : G.Loopless) (sector : RealSector X F C anchor K fs) :
    (actualChamber X F C TD anchor hG sector).boundary =
      RoomSplice.expandWord (ChamberInsert.addAt TD sector.dart)
        ((sector.dart::sector.tail).map (ChamberInsert.old TD)) :=
  (ChamberInsert.splice_existing_word TD sector.dart sector.tail (List.nodup_cons.mp sector.face_nodup).1).symm

def encodeVisible : ChamberInsert.RoomPort (OldDart K) (PhysicalStub X F C TD anchor) →
    Sum (E × Bool) (E × Bool)
  | .inl d => .inl (d.1.val,d.2)
  | .inr s => .inr (physicalHalf X F C TD anchor s)

theorem encodeVisible_inj : Function.Injective (encodeVisible X F C TD anchor (K:=K)) := by
  rintro (a|a) (b|b) h
  · have H := Sum.inl.inj h
    have hd : a.2=b.2 := congrArg (fun z : E×Bool => z.2) H
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst H)) hd)
  · cases h
  · cases h
  · exact congrArg Sum.inr (half_injective X F C TD anchor (Sum.inr.inj h))

def actualLiveFace (hG : G.Loopless) (sector : RealSector X F C anchor K fs) :
    List (Sum (E × Bool) (E × Bool)) :=
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  (ChamberInsert.liveFace TD (activeNotch X F C TD anchor hG) sector.dart sector.tail).map
    (encodeVisible X F C TD anchor)

theorem actualLiveFace_exact (hG : G.Loopless) (sector : RealSector X F C anchor K fs) :
    actualLiveFace X F C TD anchor hG sector =
      (physicalPorts X F C TD anchor hG).map Sum.inr ++
        sector.tail.map (fun d => Sum.inl (d.1.val,d.2)) ++ [Sum.inl (sector.dart.1.val,sector.dart.2)] := by
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (PhysicalStub X F C TD anchor) := Fintype.ofFinite _
  unfold actualLiveFace
  rw [ChamberInsert.liveFace_exact]
  simp only [physicalPorts,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl


private theorem rank_inr_map {L R : Type} [DecidableEq L] [DecidableEq R] (w : List R) (x : R) :
    EndpointSlots.rank (w.map (fun k => (Sum.inr k : Sum L R))) (.inr x) =
      EndpointSlots.rank w x := by
  induction w with
  | nil => rfl
  | cons a w IH =>
    change List.idxOf (Sum.inr x : Sum L R) (Sum.inr a :: w.map Sum.inr) = List.idxOf x (a::w)
    by_cases h : a=x
    · subst a
      rw [List.idxOf_cons_self,List.idxOf_cons_self]
    · have h' : (Sum.inr a : Sum L R)≠.inr x := fun he => h (Sum.inr.inj he)
      rw [List.idxOf_cons_ne _ h',List.idxOf_cons_ne _ h]
      exact congrArg Nat.succ IH

theorem actualLiveFace_order (hG : G.Loopless) (sector : RealSector X F C anchor K fs)
    (s t : E×Bool) (hs : s∈physicalPorts X F C TD anchor hG) (ht : t∈physicalPorts X F C TD anchor hG) :
    EndpointSlots.rank (actualLiveFace X F C TD anchor hG sector) (.inr s) <
      EndpointSlots.rank (actualLiveFace X F C TD anchor hG sector) (.inr t) ↔
      EndpointSlots.rank (physicalPorts X F C TD anchor hG) s <
      EndpointSlots.rank (physicalPorts X F C TD anchor hG) t := by
  rw [actualLiveFace_exact,List.append_assoc]
  have hs' : (.inr s : Sum (E×Bool) (E×Bool))∈(physicalPorts X F C TD anchor hG).map Sum.inr :=
    List.mem_map.mpr ⟨s,hs,rfl⟩
  have ht' : (.inr t : Sum (E×Bool) (E×Bool))∈(physicalPorts X F C TD anchor hG).map Sum.inr :=
    List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [EndpointSlots.rank_append_left _ _ _ hs',EndpointSlots.rank_append_left _ _ _ ht']
  have hsR := rank_inr_map (L:=E×Bool) (physicalPorts X F C TD anchor hG) s
  have htR := rank_inr_map (L:=E×Bool) (physicalPorts X F C TD anchor hG) t
  rw [hsR,htR]





end
end Kuratowski.CoreBridges.Omega.PhysicalNotch

