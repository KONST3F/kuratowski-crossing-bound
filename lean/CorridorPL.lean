
import CorridorGeometry
import ConvexRoomPL
import Mathlib.Algebra.BigOperators.Fin

/-! Actual polygonal drawing and exact crossing ledger of one corridor. -/
namespace Kuratowski.PL
open CorridorGeometry Classical
open scoped BigOperators
noncomputable section

abbrev StripEdge (n : Nat) := Option (Fin n)
abbrev StripVertex (n : Nat) := StripEdge n × Bool

def stripGraph (n : Nat) : Graph (StripVertex n) (StripEdge n) :=
  ⟨fun e => ((e,false),(e,true))⟩

abbrev stripEdges (n : Nat) : Finset (StripEdge n) := Finset.univ

def stripId {n : Nat} (e : StripEdge n) : ↥(stripEdges n) := ⟨e,Finset.mem_univ _⟩

variable {n : Nat} (C : Data ℝ n)

def stripStart : StripEdge n→Plane
  | none => C.coreBottom
  | some i => C.laneLeft i

def stripEnd : StripEdge n→Plane
  | none => C.coreTop
  | some i => C.laneRight i

def stripPlace : StripVertex n→Plane
  | (e,false) => stripStart C e
  | (e,true) => stripEnd C e

theorem strip_ends_ne (e : StripEdge n) : stripStart C e≠stripEnd C e := by
  intro h
  cases e with
  | none => exact ne_of_lt C.height_pos (congrArg Prod.snd h)
  | some i => exact ne_of_lt C.width_pos (congrArg Prod.fst h)

theorem strip_place_inj : Function.Injective (stripPlace C) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases u <;> cases v <;> cases i <;> cases j <;>
    dsimp [stripPlace,stripStart,stripEnd,Data.coreBottom,Data.coreTop,Data.laneLeft,Data.laneRight] at hx hy
  all_goals first
    | rfl
    | exact (ne_of_lt C.width_pos hx).elim
    | exact (ne_of_lt C.width_pos hx.symm).elim
    | exact (ne_of_lt C.height_pos hy).elim
    | exact (ne_of_lt C.height_pos hy.symm).elim
    | exact (ne_of_lt C.c0_inside.1 hx).elim
    | exact (ne_of_lt C.c0_inside.1 hx.symm).elim
    | exact (ne_of_lt C.c0_inside.2 hx).elim
    | exact (ne_of_lt C.c0_inside.2 hx.symm).elim
    | exact (ne_of_lt C.c1_inside.1 hx).elim
    | exact (ne_of_lt C.c1_inside.1 hx.symm).elim
    | exact (ne_of_lt C.c1_inside.2 hx).elim
    | exact (ne_of_lt C.c1_inside.2 hx.symm).elim
    | exact Prod.ext (congrArg some (C.left_order.injective hy)) rfl
    | exact Prod.ext (congrArg some (C.right_order.injective hy)) rfl

theorem strip_vertices_on_boundary (v : StripVertex n) : ¬C.Inside (stripPlace C v) := by
  rintro ⟨h0,h1,h2,h3⟩
  rcases v with ⟨e,b⟩
  cases e <;> cases b
  · exact lt_irrefl _ h2
  · exact lt_irrefl _ h3
  · exact lt_irrefl _ h0
  · exact lt_irrefl _ h1

def stripArc (e : StripEdge n) : Arc :=
  affineArc (stripStart C e) (stripEnd C e) (strip_ends_ne C e)

def StripOpen (e : StripEdge n) (X : Plane) : Prop :=
  ConvexRoom.OpenSegment (stripStart C e) (stripEnd C e) X

theorem strip_open_piece (e : StripEdge n) (i : Fin (stripArc C e).pieces) (X : Plane) :
    (stripArc C e).onOpenSegment i X ↔ StripOpen C e X := by
  have hi : i=(stripArc C e).firstPiece := Fin.ext (by
    have hh := i.isLt
    change i.val<1 at hh
    change i.val=0
    omega)
  rw [hi]
  exact affineArc_open _ _ (strip_ends_ne C e) X

theorem strip_arc_interior (e : StripEdge n) (X : Plane) :
    (stripArc C e).interiorContains X ↔ StripOpen C e X :=
  (show (stripArc C e).interiorContains X ↔
      (stripArc C e).onOpenSegment (stripArc C e).firstPiece X from Iff.rfl).trans
    (strip_open_piece C e _ X)

theorem strip_direction (e : StripEdge n) (i : Fin (stripArc C e).pieces) :
    (stripArc C e).direction i = displacement (stripStart C e) (stripEnd C e) := by
  have hi : i=(stripArc C e).firstPiece := Fin.ext (by
    have hh := i.isLt
    change i.val<1 at hh
    change i.val=0
    omega)
  rw [hi]
  exact affineArc_dir _ _ (strip_ends_ne C e)

theorem strip_inside {e : StripEdge n} {X : Plane} (h : StripOpen C e X) : C.Inside X := by
  cases e with
  | none => exact C.core_inside h
  | some i => exact C.lane_inside i h

def stripCurves : CurveSystem (stripGraph n) (stripEdges n) where
  place := ⟨stripPlace C,strip_place_inj C⟩
  arc := fun e => stripArc C e.val
  begin_at := fun e => affineArc_first _ _ (strip_ends_ne C e.val)
  end_at := fun e => affineArc_last _ _ (strip_ends_ne C e.val)
  avoid_vertices := fun e v h =>
    strip_vertices_on_boundary C v (strip_inside C ((strip_arc_interior C e.val _).mp h))

theorem strip_proper_iff (e f : ↥(stripEdges n)) (X : Plane) :
    (stripCurves C).Proper e f X ↔ ConvexRoom.ProperAt (stripStart C e.val)
      (stripEnd C e.val) (stripStart C f.val) (stripEnd C f.val) X := by
  unfold CurveSystem.Proper
  constructor
  · rintro ⟨i,j,h₁,h₂,hT⟩
    change Fin (stripArc C e.val).pieces at i
    change Fin (stripArc C f.val).pieces at j
    exact ⟨(strip_open_piece C e.val i X).mp h₁,(strip_open_piece C f.val j X).mp h₂,by
      change det ((stripArc C e.val).direction i) ((stripArc C f.val).direction j)≠0 at hT
      rwa [strip_direction,strip_direction] at hT⟩
  · rintro ⟨h₁,h₂,hT⟩
    let i := (stripArc C e.val).firstPiece
    let j := (stripArc C f.val).firstPiece
    exact ⟨i,j,(strip_open_piece C e.val i X).mpr h₁,(strip_open_piece C f.val j X).mpr h₂,by
      change det ((stripArc C e.val).direction i) ((stripArc C f.val).direction j)≠0
      rwa [strip_direction,strip_direction]⟩

theorem strip_meeting_classification {e f : StripEdge n} (hef : e≠f) {X : Plane}
    (he : StripOpen C e X) (hf : StripOpen C f X) :
    ∃ i : Fin n, X=C.crossing i ∧ (e=some i ∧ f=none ∨ e=none ∧ f=some i) := by
  cases e with
  | none =>
    cases f with
    | none => exact (hef rfl).elim
    | some j => exact ⟨j,C.crossing_unique j hf he,Or.inr ⟨rfl,rfl⟩⟩
  | some i =>
    cases f with
    | none => exact ⟨i,C.crossing_unique i he hf,Or.inl ⟨rfl,rfl⟩⟩
    | some j => exact (C.no_lane_meeting (fun h => hef (congrArg some h)) he hf).elim

theorem strip_meeting_proper {e f : ↥(stripEdges n)} (hef : e≠f) {X : Plane}
    (he : ((stripCurves C).arc e).interiorContains X)
    (hf : ((stripCurves C).arc f).interiorContains X) : (stripCurves C).Proper e f X := by
  have hne : e.val≠f.val := fun h=>hef (Subtype.ext h)
  obtain ⟨i,rfl,his⟩ := strip_meeting_classification C hne
    ((strip_arc_interior C e.val X).mp he) ((strip_arc_interior C f.val X).mp hf)
  apply (strip_proper_iff C e f _).mpr
  rcases his with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb]
    exact C.crossing_proper i
  · rw [ha,hb]
    exact (ConvexRoom.properAt_swap _ _ _ _ _).mp (C.crossing_proper i)

theorem strip_no_triple {e f g : ↥(stripEdges n)} (hef : e≠f) (hfg : f≠g) (hge : g≠e)
    {X : Plane} (he : ((stripCurves C).arc e).interiorContains X)
    (hf : ((stripCurves C).arc f).interiorContains X)
    (hg : ((stripCurves C).arc g).interiorContains X) : False := by
  have eO := (strip_arc_interior C e.val X).mp he
  have fO := (strip_arc_interior C f.val X).mp hf
  have gO := (strip_arc_interior C g.val X).mp hg
  obtain ⟨i,hi,hA⟩ := strip_meeting_classification C (fun h=>hef (Subtype.ext h)) eO fO
  obtain ⟨j,hj,hB⟩ := strip_meeting_classification C (fun h=>hfg (Subtype.ext h)) fO gO
  have hij := C.distinct_crossings (hi.symm.trans hj)
  subst j
  rcases hA with ⟨ha,hf'⟩|⟨ha,hf'⟩ <;> rcases hB with ⟨hf'',hg'⟩|⟨hf'',hg'⟩
  · exact Option.some_ne_none i (hf''.symm.trans hf')
  · exact hge (Subtype.ext (hg'.trans ha.symm))
  · exact hge (Subtype.ext (hg'.trans ha.symm))
  · exact Option.some_ne_none i (hf'.symm.trans hf'')

def stripCrossing (i : Fin n) : (stripCurves C).Crossing where
  first := stripId (some i)
  second := stripId none
  distinct := fun h=>Option.some_ne_none i (congrArg Subtype.val h)
  location := C.crossing i
  proper := (strip_proper_iff C _ _ _).mpr (C.crossing_proper i)

def stripDrawing : Drawing (stripGraph n) (stripEdges n) where
  curves := stripCurves C
  all_meetings_proper := fun e f h _ he hf => strip_meeting_proper C h he hf
  no_triple := fun e f g h₁ h₂ h₃ _ he hf hg => strip_no_triple C h₁ h₂ h₃ he hf hg
  crossings := n
  event := stripCrossing C
  no_duplicates := C.distinct_crossings
  all_recorded := by
    intro e f hef X hX
    obtain ⟨he,hf,_⟩ := (strip_proper_iff C e f X).mp hX
    obtain ⟨i,hi,h⟩ := strip_meeting_classification C (fun h=>hef (Subtype.ext h)) he hf
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨i,hi.symm,Or.inl ⟨Subtype.ext h₁.symm,Subtype.ext h₂.symm⟩⟩
    · exact ⟨i,hi.symm,Or.inr ⟨Subtype.ext h₂.symm,Subtype.ext h₁.symm⟩⟩

theorem stripDrawing_cost (w : StripEdge n→ℕ) :
    (stripDrawing C).certificate.cost w = ∑ i : Fin n, w (some i)*w none := by
  rw [WeightedCrossing.Certificate.cost,Drawing.certificate,List.map_ofFn,List.sum_ofFn]
  rfl

end
end Kuratowski.PL
