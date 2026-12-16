import Kuratowski.CellWires
import GenericRoom

/-! A polygonal drawing of a finite graph from a vertex/port incidence
recipe. All realization conditions are finite word/slot conditions;
there is no premise asserting geometry or absence of plane crossings. -/
namespace Kuratowski.BoundaryCodes.Matching

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

inductive WireRecipe where
  | tree (p : M.Chord)
  | residual (i j : Fin n) (ordered : i<j) (leftLive : M.mate i=i)
    (rightLive : M.mate j=j) (apart : M.sign i≠M.sign j)

namespace WireRecipe
variable {M}

def first : M.WireRecipe→Fin n
  | .tree p => p.val
  | .residual i _ _ _ _ _ => i

def last : M.WireRecipe→Fin n
  | .tree p => M.mate p.val
  | .residual _ j _ _ _ _ => j

def HasSlot (e : M.WireRecipe) (i : Fin n) : Prop := i=e.first ∨ i=e.last

theorem mate_slot {e : M.WireRecipe} {i : Fin n} (hi : e.HasSlot i) :
    e.HasSlot (M.mate i) := by
  rcases e with (p|⟨a,b,ho,ha,hb,hc⟩)
  · rcases hi with (h|h)
    · exact Or.inr (congrArg M.mate h)
    · exact Or.inl ((congrArg M.mate h).trans (M.twice p.val))
  · rcases hi with (h|h)
    · exact Or.inl ((congrArg M.mate h).trans ha)
    · exact Or.inr ((congrArg M.mate h).trans hb)

def arc (C : M.Placed) : M.WireRecipe→Arc
  | .tree p => C.treeArc p
  | .residual _ _ ho hi hj hs => C.residualArc ho hi hj hs

@[simp] theorem arc_zero (C : M.Placed) (e : M.WireRecipe) :
    (e.arc C).point zeroT=C.vertex e.first := by
  cases e <;> simp [arc,first]
@[simp] theorem arc_one (C : M.Placed) (e : M.WireRecipe) :
    (e.arc C).point oneT=C.vertex e.last := by
  cases e <;> simp [arc,last]

def Spoke (C : M.Placed) (e : M.WireRecipe) (X : Plane) : Prop :=
  ∃ (i : Fin n) (r : ℝ), e.HasSlot i ∧ 0<r ∧ r≤1 ∧
    C.foldPoint (affine r (C.center i) (M.terminal i))=X

def Cap (X : Plane) : M.WireRecipe→Prop
  | .tree _ => False
  | .residual _ _ ho _ _ _ => (Placed.cap ho).interiorContains X

def capSlots : M.WireRecipe→Option (GenericRoom.Chord n)
  | .tree _ => none
  | .residual i j ho _ _ _ => some ⟨(i,j),ho⟩

private theorem left_interior_spoke (C : M.Placed) (e : M.WireRecipe)
    {i : Fin n} {X : Plane} (hi : e.HasSlot i) (h : (C.outwardFolded i).interiorContains X) :
    e.Spoke C X := by
  obtain ⟨t,h0,h1,he⟩ := h
  exact ⟨i,t.val,hi,h0,h1.le,he⟩

private theorem right_interior_spoke (C : M.Placed) (e : M.WireRecipe)
    {i : Fin n} {X : Plane} (hi : e.HasSlot i) (h : (C.inwardFolded i).interiorContains X) :
    e.Spoke C X := by
  obtain ⟨t,h0,h1,he⟩ := h
  rw [C.inwardFolded_point] at he
  exact ⟨i,1-t.val,hi,sub_pos.mpr h1,sub_le_self _ h0.le,he⟩

private theorem terminal_spoke (C : M.Placed) (e : M.WireRecipe)
    {i : Fin n} {X : Plane} (hi : e.HasSlot i) (h : X=C.portFold i) : e.Spoke C X := by
  refine ⟨i,1,hi,by norm_num,by norm_num,?_⟩
  simpa [affine,Placed.portFold] using h.symm

theorem interior_split (C : M.Placed) (e : M.WireRecipe) {X : Plane}
    (h : (e.arc C).interiorContains X) : e.Spoke C X ∨ e.Cap X := by
  cases e with
  | tree p =>
    change (C.treeArc p).interiorContains X at h
    rcases (C.treeArc_interior p X).mp h with (h|h|h)
    · exact Or.inl (left_interior_spoke C _ (Or.inl rfl) h)
    · exact Or.inl (terminal_spoke C _ (i:=p.val) (Or.inl rfl)
        (h.trans (congrArg C.foldPoint (M.terminal_small p)).symm))
    · exact Or.inl (right_interior_spoke C _ (Or.inr rfl) h)
  | residual i j hI hL hR hS =>
    change (C.residualArc hI hL hR hS).interiorContains X at h
    rcases (C.residualArc_interior hI hL hR hS X).mp h with (h|h|h|h|h)
    · exact Or.inl (left_interior_spoke C _ (Or.inl rfl) h)
    · exact Or.inl (terminal_spoke C _ (i:=i) (Or.inl rfl) (h.trans (C.live_port_fixed hL).symm))
    · exact Or.inr h
    · exact Or.inl (terminal_spoke C _ (i:=j) (Or.inr rfl) (h.trans (C.live_port_fixed hR).symm))
    · exact Or.inl (right_interior_spoke C _ (Or.inr rfl) h)

theorem spoke_below (C : M.Placed) (e : M.WireRecipe) {X : Plane} (h : e.Spoke C X) :
    X.2≤chain (hullSize n) X.1 := by
  obtain ⟨i,r,_,hr,hr',he⟩ := h
  let t : UnitInterval := ⟨r,⟨hr.le,hr'⟩⟩
  have H := C.outwardFolded_nonstrict i t
  change (C.outwardFolded i).point t = X at he
  dsimp only at H
  rwa [he] at H

theorem cap_above (e : M.WireRecipe) {X : Plane} (h : e.Cap X) :
    chain (hullSize n) X.1 < X.2 := by
  cases e with
  | tree p => exact h.elim
  | residual i j ho hi hj hs =>
    obtain ⟨t,h0,h1,he⟩ := h
    have H := Placed.cap_strict ho (ne_of_gt h0) (ne_of_lt h1)
    dsimp only at H
    rwa [he] at H

def portX (i : Fin n) : ℝ := portIndex i

theorem portX_ordered : StrictMono (portX (n:=n)) := by
  intro i j h
  change (portIndex i:ℝ)<portIndex j
  have H : portIndex i < portIndex j := by
    change i.val<j.val at h
    unfold portIndex
    omega
  exact_mod_cast H

theorem cap_on_chord (e : M.WireRecipe) {X : Plane} {a : GenericRoom.Chord n}
    (ha : e.capSlots=some a) (h : e.Cap X) : GenericRoom.OnChord portX a X := by
  cases e with
  | tree p => cases h
  | residual i j ho hi hj hs =>
    change some ⟨(i,j),ho⟩ = some a at ha
    cases ha
    obtain ⟨t,h0,h1,he⟩ := h
    exact ⟨t,h0,h1,by
      have hI : (port i)=ConvexRoom.parabola (portX i) := by
        unfold port portX ConvexRoom.parabola Spokes.parabola
        simp [pow_two]
      have hJ : (port j)=ConvexRoom.parabola (portX j) := by
        unfold port portX ConvexRoom.parabola Spokes.parabola
        simp [pow_two]
      change X=ConvexRoom.affine (t:ℝ) _ _
      rw [← hI,← hJ]
      exact he.symm⟩

theorem cap_has_slots (e : M.WireRecipe) {X : Plane} (h : e.Cap X) :
    ∃ a : GenericRoom.Chord n, e.capSlots=some a := by
  cases e with
  | tree p => cases h
  | residual i j ho hi hj hs => exact ⟨⟨(i,j),ho⟩,rfl⟩

theorem cap_slots_imply (e : M.WireRecipe) {a : GenericRoom.Chord n} (h : e.capSlots=some a) :
    e.HasSlot a.val.1 ∧ e.HasSlot a.val.2 := by
  cases e with
  | tree p => cases h
  | residual i j ho hi hj hs =>
    change some ⟨(i,j),ho⟩ = some a at h
    cases h
    exact ⟨Or.inl rfl,Or.inr rfl⟩

theorem avoids_vertex (C : M.Placed) (e : M.WireRecipe) (k : Fin n) :
    ¬ (e.arc C).interiorContains (C.vertex k) := by
  intro h
  rcases e.interior_split C h with (h|h)
  · obtain ⟨i,r,hi,h0,h1,he⟩ := h
    exact C.folded_spoke_no_vertex i k h0 h1 he
  · have H := e.cap_above h
    have H' := (reflect_strict_below_iff _ _).mpr (C.region k).1.2.2.1
    exact (lt_asymm H) H'

abbrev DisjointSlots (e f : M.WireRecipe) : Prop :=
  ∀ i, e.HasSlot i → ¬ f.HasSlot i

theorem spokes_disjoint (C : M.Placed) {e f : M.WireRecipe} (hD : DisjointSlots e f)
    {X : Plane} (he : e.Spoke C X) (hf : f.Spoke C X) : False := by
  obtain ⟨i,s,hi,hS,hS',he⟩ := he
  obtain ⟨j,t,hj,hT,hT',hf⟩ := hf
  have hI : i≠j := fun h => hD i hi (h.symm ▸ hj)
  rcases C.folded_spokes_meet hI hS.le hS' hT.le hT' (he.trans hf.symm) with (H|H)
  · exact hS.ne' H.2.1
  · exact hD (M.mate i) (mate_slot hi) (H.1.symm ▸ hj)

theorem no_meet (C : M.Placed) {e f : M.WireRecipe} (hD : DisjointSlots e f)
    (hLam : ∀ a b, e.capSlots=some a → f.capSlots=some b →
       ¬ ConvexRoom.Alternate (portX a.val.1) (portX a.val.2) (portX b.val.1) (portX b.val.2))
    {X : Plane} (he : (e.arc C).interiorContains X) (hf : (f.arc C).interiorContains X) : False := by
  rcases e.interior_split C he with (he|he) <;> rcases f.interior_split C hf with (hf|hf)
  · exact spokes_disjoint C hD he hf
  · exact (not_lt_of_ge (e.spoke_below C he)) (f.cap_above hf)
  · exact (not_lt_of_ge (f.spoke_below C hf)) (e.cap_above he)
  · obtain ⟨a,ha⟩ := e.cap_has_slots he
    obtain ⟨b,hb⟩ := f.cap_has_slots hf
    have hab : a≠b := by
      intro hx
      subst b
      exact hD a.val.1 (e.cap_slots_imply ha).1 (f.cap_slots_imply hb).1
    have H := (GenericRoom.ordered_pair_meets_iff portX_ordered hab).mp
      ⟨X,e.cap_on_chord ha he,f.cap_on_chord hb hf⟩
    exact hLam a b ha hb H

end WireRecipe

structure CellAssembly {V E : Type*} (G : Graph V E) (F : Finset E) where
  vertexSlot : V→Fin n
  vertex_injective_code : Function.Injective (fun v => M.sign (vertexSlot v))
  edge : F→M.WireRecipe
  first_code : ∀ e : F, M.sign (edge e).first = M.sign (vertexSlot (G.ends e.val).1)
  last_code : ∀ e : F, M.sign (edge e).last = M.sign (vertexSlot (G.ends e.val).2)
  disjoint_slots : ∀ e f : F, e≠f → (edge e).DisjointSlots (edge f)
  noninterleaving : ∀ e f : F, e≠f → ∀ a b, (edge e).capSlots=some a →
    (edge f).capSlots=some b → ¬ ConvexRoom.Alternate
      (WireRecipe.portX a.val.1) (WireRecipe.portX a.val.2)
      (WireRecipe.portX b.val.1) (WireRecipe.portX b.val.2)

namespace CellAssembly
variable {M} {V E : Type*} {G : Graph V E} {F : Finset E}
variable (A : M.CellAssembly G F)

def curves : CurveSystem G F where
  place := ⟨fun v => M.placed.vertex (A.vertexSlot v),
    fun _ _ h => A.vertex_injective_code ((M.placed.vertex_eq_iff _ _).mp h)⟩
  arc := fun e => (A.edge e).arc M.placed
  begin_at e := ((A.edge e).arc_zero M.placed).trans
    ((M.placed.vertex_eq_iff _ _).mpr (A.first_code e))
  end_at e := ((A.edge e).arc_one M.placed).trans
    ((M.placed.vertex_eq_iff _ _).mpr (A.last_code e))
  avoid_vertices e v := (A.edge e).avoids_vertex M.placed (A.vertexSlot v)

theorem no_interiors_meet {e f : F} (h : e≠f) {X : Plane} :
    A.curves.arc e |>.interiorContains X →
    ¬(A.curves.arc f |>.interiorContains X) :=
  WireRecipe.no_meet M.placed (A.disjoint_slots _ _ h) (A.noninterleaving _ _ h)

/-- Direct zero-crossing drawing of the original finite graph, with
actual continuous PL curves. -/
def drawing : Drawing G F where
  curves := A.curves
  all_meetings_proper _ _ h _ he hf := (A.no_interiors_meet h he hf).elim
  no_triple _ _ _ h _ _ _ he hf _ := A.no_interiors_meet h he hf
  crossings := 0
  event := Fin.elim0
  no_duplicates := fun i => Fin.elim0 i
  all_recorded e f h X := by
    intro hp
    obtain ⟨i,j,hi,hj,_⟩ := hp
    exact (A.no_interiors_meet h (Arc.onOpenPiece_isInterior _ _ _ hi)
      (Arc.onOpenPiece_isInterior _ _ _ hj)).elim

@[simp] theorem drawing_zero : A.drawing.crossings=0 := rfl
end CellAssembly

end
end Kuratowski.BoundaryCodes.Matching

#print axioms Kuratowski.BoundaryCodes.Matching.WireRecipe.interior_split
#print axioms Kuratowski.BoundaryCodes.Matching.WireRecipe.no_meet
#print axioms Kuratowski.BoundaryCodes.Matching.CellAssembly.drawing
#print axioms Kuratowski.BoundaryCodes.Matching.CellAssembly.drawing_zero

