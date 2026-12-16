import Kuratowski.CropWires
import Kuratowski.FragmentRecovery
import Kuratowski.RotationDrawing
import Mathlib.Tactic.FinCases

/-! Concrete inverse planarization. The fragment geometry is produced
from exact owner-star sector labels and checked four-port determinants;
only the original wire routes and endpoint data are symbolic inputs. -/
namespace Kuratowski.BoundaryCodes.Matching.Inverse

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Kuratowski.PL.FragmentRecovery
open Kuratowski.PL.CrossingReplacement
open Classical
noncomputable section

abbrev Label (V : Type*) (m : ℕ) := V ⊕ (Fin m × Fin 4)
abbrev Frag (E : Type*) (m : ℕ) := E ⊕ (Fin m × Bool)

variable {n m : ℕ} {M : Matching n} {V E : Type*}

def portSlot {i : Fin n} (Q : M.AlternatingFour i) (j : Fin 4) : Fin n :=
  if j.val=0 then Q.a else if j.val=1 then Q.d else if j.val=2 then Q.c else Q.b

@[simp] theorem portSlot_zero {i : Fin n} (Q : M.AlternatingFour i) : portSlot Q 0=Q.a := rfl
@[simp] theorem portSlot_one {i : Fin n} (Q : M.AlternatingFour i) : portSlot Q 1=Q.d := rfl
@[simp] theorem portSlot_two {i : Fin n} (Q : M.AlternatingFour i) : portSlot Q 2=Q.c := rfl
@[simp] theorem portSlot_three {i : Fin n} (Q : M.AlternatingFour i) : portSlot Q 3=Q.b := rfl

theorem portSlot_code {i : Fin n} (Q : M.AlternatingFour i) (j : Fin 4) :
    M.sign (portSlot Q j)=M.sign i := by
  fin_cases j
  · exact Q.asgn
  · exact Q.dsgn
  · exact Q.csgn
  · exact Q.bsgn

def Fits (old : V→Fin n) (mark : Fin m→Fin n)
    (Q : ∀ k, M.AlternatingFour (mark k)) (l : Label V m) (i : Fin n) : Prop :=
  match l with
  | .inl v => M.sign i=M.sign (old v)
  | .inr (k,j) => i=portSlot (Q k) j

structure Layout (M : Matching n) (V E : Type*) (m : ℕ) where
  old : V→Fin n
  mark : Fin m→Fin n
  old_inj : Function.Injective (fun v => M.sign (old v))
  mark_inj : Function.Injective (fun k => M.sign (mark k))
  old_mark : ∀ v k, M.sign (old v)≠M.sign (mark k)
  four : ∀ k, M.AlternatingFour (mark k)
  exterior : E→M.WireRecipe
  ext_disjoint : ∀ e f, e≠f → (exterior e).DisjointSlots (exterior f)
  ext_laminar : ∀ e f, e≠f → ∀ a b, (exterior e).capSlots=some a →
    (exterior f).capSlots=some b →
    ¬ ConvexRoom.Alternate (WireRecipe.portX a.val.1) (WireRecipe.portX a.val.2)
      (WireRecipe.portX b.val.1) (WireRecipe.portX b.val.2)
  ext_start : E→Label V m
  ext_stop : E→Label V m
  fits_start : ∀ e, Fits old mark four (ext_start e) (exterior e).first
  fits_stop : ∀ e, Fits old mark four (ext_stop e) (exterior e).last

namespace Layout
variable (D : Layout M V E m)

def patch (k : Fin m) : M.placed.Patch (D.mark k) := M.placed.patch (D.mark k)

private def patchIndex (i : Fin n) (h : ∃ k, M.sign i=M.sign (D.mark k)) : Fin m :=
  Classical.choose h

private theorem patchIndex_eq (i : Fin n) (h : ∃ k, M.sign i=M.sign (D.mark k))
    (k : Fin m) (hk : M.sign i=M.sign (D.mark k)) : D.patchIndex i h=k :=
  D.mark_inj ((Classical.choose_spec h).symm.trans hk)

def level (i : Fin n) : ℝ :=
  if h : ∃ k, M.sign i=M.sign (D.mark k) then (D.patch (D.patchIndex i h)).scale else 0

theorem level_at_marker (i : Fin n) (k : Fin m) (hk : M.sign i=M.sign (D.mark k)) :
    D.level i=(D.patch k).scale := by
  unfold level
  rw [dite_eq_left ⟨k,hk⟩,D.patchIndex_eq i _ k hk]

theorem level_at_old (i : Fin n) (v : V) (hv : M.sign i=M.sign (D.old v)) :
    D.level i=0 := by
  unfold level
  rw [dite_eq_right (by rintro ⟨k,hk⟩; exact D.old_mark v k (hv.symm.trans hk))]

def clipping : M.placed.Clipping where
  level := D.level
  level_nonneg i := by
    unfold level
    split
    · exact (D.patch _).pos.le
    · exact le_rfl
  level_lt_one i := by
    unfold level
    split
    · exact (D.patch _).small
    · exact zero_lt_one
  same i j h := by
    by_cases hI : ∃ k, M.sign i=M.sign (D.mark k)
    · obtain ⟨k,hk⟩ := hI
      rw [D.level_at_marker i k hk,D.level_at_marker j k (h.symm.trans hk)]
    · unfold level
      rw [dite_eq_right hI,dite_eq_right (by rintro ⟨k,hk⟩; exact hI ⟨k,h.trans hk⟩)]

def fourGeom (k : Fin m) : ConvexPorts.Ports ℝ := (D.patch k).fourPorts (D.four k)

def mouth (k : Fin m) (j : Fin 4) : Plane := (D.patch k).localPort (portSlot (D.four k) j)

@[simp] theorem mouth_zero (k : Fin m) : D.mouth k 0=(D.fourGeom k).a := rfl
@[simp] theorem mouth_one (k : Fin m) : D.mouth k 1=(D.fourGeom k).b := rfl
@[simp] theorem mouth_two (k : Fin m) : D.mouth k 2=(D.fourGeom k).c := rfl
@[simp] theorem mouth_three (k : Fin m) : D.mouth k 3=(D.fourGeom k).d := rfl

theorem mouth_inside (k : Fin m) (j : Fin 4) : (D.patch k).inside (D.mouth k j) :=
  (D.patch k).localPort_inside (portSlot_code (D.four k) j)

set_option linter.unusedSimpArgs false in
theorem mouth_inj (k : Fin m) : Function.Injective (D.mouth k) := by
  intro i j h
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := (D.fourGeom k).six_distinct
  fin_cases i <;> fin_cases j <;> first | rfl | (exact (by
    simp only [mouth_zero,mouth_one,mouth_two,mouth_three] at h
    first | exact h01 h | exact h02 h | exact h03 h | exact h12 h | exact h13 h | exact h23 h
          | exact h01 h.symm | exact h02 h.symm | exact h03 h.symm
          | exact h12 h.symm | exact h13 h.symm | exact h23 h.symm : False).elim)

theorem old_outside_patch (v : V) (k : Fin m) :
    ¬ (D.patch k).inside (M.placed.vertex (D.old v)) := by
  intro h
  have H := (D.patch k).inside_unfolded h
  have HA : Region (hullSize n) M.cut (M.sign (D.mark k)) (M.placed.center (D.old v)) := by
    simpa only [Placed.vertex,Placed.foldPoint,reflect_twice] using H
  exact different_cells_no_open_closed (D.old_mark v k) (M.placed.region (D.old v)).2
    (fun p => (HA.2 p).le)

def labelPoint : Label V m→Plane
  | .inl v => M.placed.vertex (D.old v)
  | .inr (k,j) => D.mouth k j

theorem labelPoint_inj : Function.Injective D.labelPoint := by
  intro p q h
  cases p with
  | inl v =>
    cases q with
    | inl w => exact congrArg Sum.inl (D.old_inj ((M.placed.vertex_eq_iff _ _).mp h))
    | inr z =>
      rcases z with ⟨k,j⟩
      change M.placed.vertex (D.old v)=D.mouth k j at h
      exact (D.old_outside_patch v k (h.symm ▸ D.mouth_inside k j)).elim
  | inr z =>
    rcases z with ⟨k,i⟩
    cases q with
    | inl v =>
      change D.mouth k i=M.placed.vertex (D.old v) at h
      exact (D.old_outside_patch v k (h ▸ D.mouth_inside k i)).elim
    | inr q =>
      rcases q with ⟨l,j⟩
      by_cases hl : k=l
      · subst l
        exact congrArg (fun z => Sum.inr (k,z)) (D.mouth_inj k h)
      · change D.mouth k i=D.mouth l j at h
        exact ((D.patch k).distinct_cells_disjoint (D.patch l)
          (fun h => hl (D.mark_inj h)) (D.mouth_inside k i) (h.symm ▸ D.mouth_inside l j)).elim

theorem startFolded_fit (l : Label V m) (i : Fin n) (h : Fits D.old D.mark D.four l i) :
    D.clipping.startFolded i=D.labelPoint l := by
  cases l with
  | inl v =>
    have H := D.level_at_old i v h
    unfold Placed.Clipping.startFolded Placed.Clipping.start
    change M.placed.foldPoint (affine (D.level i) (M.placed.center i) (M.terminal i)) =
      M.placed.vertex (D.old v)
    rw [H]
    simpa [affine,Placed.vertex] using congrArg M.placed.foldPoint (M.placed.coherent _ _ h)
  | inr kj =>
    rcases kj with ⟨k,j⟩
    change i=portSlot (D.four k) j at h
    subst i
    exact D.clipping.start_same_patch (D.patch k) (portSlot_code (D.four k) j)
      (D.level_at_marker _ k (portSlot_code (D.four k) j))

def extArc (e : E) : Arc := WireRecipe.croppedArc D.clipping (D.exterior e)

theorem extArc_start (e : E) : (D.extArc e).point zeroT=D.labelPoint (D.ext_start e) :=
  (WireRecipe.cropped_start D.clipping _).trans (D.startFolded_fit _ _ (D.fits_start e))

theorem extArc_stop (e : E) : (D.extArc e).point oneT=D.labelPoint (D.ext_stop e) :=
  (WireRecipe.cropped_end D.clipping _).trans (D.startFolded_fit _ _ (D.fits_stop e))

theorem extArc_injective (e : E) : Function.Injective (D.extArc e).point := by
  unfold extArc
  generalize D.exterior e = W
  cases W with
  | tree p => exact Arc.gluedPoint_injective _ _ (D.clipping.tree_crop_join p) (D.clipping.tree_crop_only p)
  | residual i j h hi hj hs =>
    exact Arc.gluedPoint_injective _ _ (D.clipping.residualCrop_right_join h hi hj)
      (D.clipping.residualCrop_right_only h hi hj hs)

theorem extArc_inside_old (e : E) {X : Plane} (h : (D.extArc e).interiorContains X) :
    ((D.exterior e).arc M.placed).interiorContains X :=
  WireRecipe.cropped_interior_subset D.clipping _ h

theorem extArc_outside_patch (e : E) (k : Fin m) {X : Plane} (h : (D.extArc e).interiorContains X) :
    ¬ (D.patch k).inside X :=
  WireRecipe.cropped_wire_avoids_patch D.clipping _ _ (fun j _ h => D.level_at_marker j k h) h

theorem extArc_avoids_label (e : E) (l : Label V m) : ¬ (D.extArc e).interiorContains (D.labelPoint l) := by
  intro h
  rcases l with (v|⟨k,j⟩)
  · exact (D.exterior e).avoids_vertex M.placed (D.old v) (D.extArc_inside_old e h)
  · exact D.extArc_outside_patch e k h (D.mouth_inside k j)

theorem extArcs_disjoint {e f : E} (h : e≠f) {X : Plane} (he : (D.extArc e).interiorContains X) :
    ¬ (D.extArc f).interiorContains X :=
  fun hf => WireRecipe.no_meet M.placed (D.ext_disjoint e f h) (D.ext_laminar e f h)
    (D.extArc_inside_old e he) (D.extArc_inside_old f hf)

def midArc (k : Fin m) (b : Bool) : Arc := if b then secondCenter (D.fourGeom k) else firstCenter (D.fourGeom k)

def midStart (k : Fin m) (b : Bool) : Label V m := Sum.inr (k,if b then 1 else 0)
def midStop (k : Fin m) (b : Bool) : Label V m := Sum.inr (k,if b then 3 else 2)

theorem midArc_start (k : Fin m) (b : Bool) : (D.midArc k b).point zeroT=D.labelPoint (midStart k b) := by
  cases b
  · exact firstCenter_start _
  · exact secondCenter_start _
theorem midArc_stop (k : Fin m) (b : Bool) : (D.midArc k b).point oneT=D.labelPoint (midStop k b) := by
  cases b
  · exact firstCenter_end _
  · exact secondCenter_end _

theorem midArc_injective (k : Fin m) (b : Bool) : Function.Injective (D.midArc k b).point := by
  cases b
  · exact fun _ _ h => Subtype.ext (affine_parameter_injective (D.fourGeom k).six_distinct.2.1 h)
  · exact fun _ _ h => Subtype.ext (affine_parameter_injective (D.fourGeom k).six_distinct.2.2.2.2.1 h)

theorem midArc_inside (k : Fin m) (b : Bool) (t : UnitInterval) :
    (D.patch k).inside ((D.midArc k b).point t) := by
  cases b
  · exact (D.patch k).convex t (D.mouth_inside k 0) (D.mouth_inside k 2)
  · exact (D.patch k).convex t (D.mouth_inside k 1) (D.mouth_inside k 3)

theorem midArc_interior_inside (k : Fin m) (b : Bool) {X : Plane}
    (h : (D.midArc k b).interiorContains X) : (D.patch k).inside X := by
  obtain ⟨t,_,_,he⟩ := h
  exact he ▸ D.midArc_inside k b t

private theorem midArc_avoids_start (k : Fin m) (b : Bool) :
    ¬ (D.midArc k b).interiorContains (D.labelPoint (midStart k b)) := by
  rintro ⟨t,h0,_,he⟩
  exact h0.ne (D.midArc_injective _ _ ((D.midArc_start _ _).trans he.symm))
private theorem midArc_avoids_stop (k : Fin m) (b : Bool) :
    ¬ (D.midArc k b).interiorContains (D.labelPoint (midStop k b)) := by
  rintro ⟨t,_,h1,he⟩
  exact h1.ne (D.midArc_injective _ _ (he.trans (D.midArc_stop _ _).symm))

theorem midArc_misses_mouth (k : Fin m) (b : Bool) (j : Fin 4) :
    ¬ (D.midArc k b).interiorContains (D.mouth k j) := by
  cases b
  · fin_cases j
    · exact D.midArc_avoids_start k false
    · rintro ⟨t,_,_,he⟩
      exact (firstCenter_misses_opposite (D.fourGeom k) t).1 he
    · exact D.midArc_avoids_stop k false
    · rintro ⟨t,_,_,he⟩
      exact (firstCenter_misses_opposite (D.fourGeom k) t).2 he
  · fin_cases j
    · rintro ⟨t,_,_,he⟩
      exact (secondCenter_misses_opposite (D.fourGeom k) t).1 he
    · exact D.midArc_avoids_start k true
    · rintro ⟨t,_,_,he⟩
      exact (secondCenter_misses_opposite (D.fourGeom k) t).2 he
    · exact D.midArc_avoids_stop k true

theorem midArc_avoids_label (k : Fin m) (b : Bool) (l : Label V m) :
    ¬ (D.midArc k b).interiorContains (D.labelPoint l) := by
  intro h
  have H := D.midArc_interior_inside k b h
  rcases l with (v|⟨l,j⟩)
  · exact D.old_outside_patch v k H
  · by_cases he : k=l
    · subst l
      exact D.midArc_misses_mouth k b j h
    · exact (D.patch k).distinct_cells_disjoint (D.patch l) (fun hh => he (D.mark_inj hh))
        H (D.mouth_inside l j)

def event (k : Fin m) : Plane := (D.patch k).openingEvent (D.four k)

theorem event_inside (k : Fin m) : (D.patch k).inside (D.event k) :=
  (D.patch k).openingEvent_inside (D.four k)

theorem event_inj : Function.Injective D.event := by
  intro k l h
  by_contra hn
  exact (D.patch k).distinct_cells_disjoint (D.patch l) (fun h => hn (D.mark_inj h))
    (D.event_inside k) (h.symm ▸ D.event_inside l)

def arc : Frag E m→Arc
  | .inl e => D.extArc e
  | .inr (k,b) => D.midArc k b

def begin : Frag E m→Label V m
  | .inl e => D.ext_start e
  | .inr (k,b) => midStart k b

def finish : Frag E m→Label V m
  | .inl e => D.ext_stop e
  | .inr (k,b) => midStop k b

def leftFrag (k : Fin m) : Frag E m := Sum.inr (k,false)
def rightFrag (k : Fin m) : Frag E m := Sum.inr (k,true)

theorem geometry_left (a : Frag E m) : (D.arc a).point zeroT=D.labelPoint (D.begin a) := by
  rcases a with (e|⟨k,b⟩)
  · exact D.extArc_start e
  · exact D.midArc_start k b

theorem geometry_right (a : Frag E m) : (D.arc a).point oneT=D.labelPoint (D.finish a) := by
  rcases a with (e|⟨k,b⟩)
  · exact D.extArc_stop e
  · exact D.midArc_stop k b

theorem arc_injective (a : Frag E m) : Function.Injective (D.arc a).point := by
  rcases a with (e|⟨k,b⟩)
  · exact D.extArc_injective e
  · exact D.midArc_injective k b

theorem arc_avoids (a : Frag E m) (l : Label V m) :
    ¬ (D.arc a).interiorContains (D.labelPoint l) := by
  rcases a with (e|⟨k,b⟩)
  · exact D.extArc_avoids_label e l
  · exact D.midArc_avoids_label k b l

theorem event_proper (k : Fin m) :
    (D.arc (leftFrag k)).ProperBetween (D.arc (rightFrag k)) (D.event k) :=
  ((D.patch k).openingEvent_unique (D.four k) _).mpr rfl

theorem event_only_cross (a b : Frag E m) (h : a≠b) (X : Plane)
    (ha : (D.arc a).interiorContains X) (hb : (D.arc b).interiorContains X) :
    ∃ k, X=D.event k ∧ ((leftFrag k=a ∧ rightFrag k=b) ∨ (leftFrag k=b ∧ rightFrag k=a)) := by
  rcases a with (e|⟨k,u⟩) <;> rcases b with (f|⟨l,v⟩)
  · exact (D.extArcs_disjoint (fun he : e=f => h (congrArg Sum.inl he)) ha hb).elim
  · exact (D.extArc_outside_patch e l ha (D.midArc_interior_inside l v hb)).elim
  · exact (D.extArc_outside_patch f k hb (D.midArc_interior_inside k u ha)).elim
  · by_cases he : k=l
    · subst l
      cases u <;> cases v
      · exact (h rfl).elim
      · exact ⟨k,(centers_meet_iff (D.fourGeom k) X).mp ⟨ha,hb⟩,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨k,(centers_meet_iff (D.fourGeom k) X).mp ⟨hb,ha⟩,Or.inr ⟨rfl,rfl⟩⟩
      · exact (h rfl).elim
    · exact ((D.patch k).distinct_cells_disjoint (D.patch l) (fun h => he (D.mark_inj h))
          (D.midArc_interior_inside k u ha) (D.midArc_interior_inside l v hb)).elim

/-- All abstract fragment geometry fields proved from actual owner cells. -/
def pieces : Pieces (Label V m) (Frag E m) m where
  label := ⟨D.labelPoint,D.labelPoint_inj⟩
  arc := D.arc
  begin := D.begin
  finish := D.finish
  geometry_begin := D.geometry_left
  geometry_finish := D.geometry_right
  injective := D.arc_injective
  avoids_labels := D.arc_avoids
  left := leftFrag
  right := rightFrag
  point := D.event
  points_inj := D.event_inj
  event_proper := D.event_proper
  only_crossings := D.event_only_cross

variable {E₀ : Type*} (G : Graph V E₀) (F : Finset E₀)

/-- Exact symbolic reconstruction of edges from the exterior and
diagonal pieces. In particular every recorded crossing has two
different original edge owners, each diagonal appears in its owner
word, and port labels never join distinct original words. -/
structure Routes where
  owner : Frag E m→F
  cross_owners : ∀ k, owner (leftFrag k)≠owner (rightFrag k)
  route : F→List (Pieces.Atom (A:=Frag E m))
  valid : ∀ e, D.pieces.Word (route e)
  begins : ∀ e : F, D.pieces.beginWord (route e)=some (Sum.inl (G.ends e.val).1)
  finishes : ∀ e : F, D.pieces.finishWord (route e)=some (Sum.inl (G.ends e.val).2)
  piece_owner : ∀ e p, p∈route e → owner p.1=e
  uses_left : ∀ k, ∃ p∈route (owner (leftFrag k)), p.1=leftFrag k
  uses_right : ∀ k, ∃ p∈route (owner (rightFrag k)), p.1=rightFrag k
  junctions_not_vertices : ∀ e v, Sum.inl v ∉ D.pieces.junctionLabels (route e)
  junctions_distinct : ∀ e f, e≠f → ∀ j, j∈D.pieces.junctionLabels (route e) →
    j∉D.pieces.junctionLabels (route f)

variable {D G F}

def Routes.plan (R : D.Routes G F) : Plan D.pieces G F where
  vertex := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  owner := R.owner
  cross_owners := R.cross_owners
  route := R.route
  valid := R.valid
  begins := R.begins
  finishes := R.finishes
  piece_owner := R.piece_owner
  uses_left := R.uses_left
  uses_right := R.uses_right
  junctions_not_vertices := R.junctions_not_vertices
  junctions_distinct := R.junctions_distinct

/-- Concrete inverse planarization, with no supplied geometric proof
premises: only slot/layout and labelled routes. -/
def Routes.recover (R : D.Routes G F) : Drawing G F := R.plan.drawing

theorem Routes.recover_count (R : D.Routes G F) : R.recover.crossings=m := rfl

theorem Routes.recover_events (R : D.Routes G F) (k : Fin m) :
    (R.recover.event k).location=D.event k ∧
      (R.recover.event k).first=R.owner (leftFrag k) ∧
      (R.recover.event k).second=R.owner (rightFrag k) :=
  ⟨rfl,rfl,rfl⟩

theorem Routes.recover_events_offBreak (R : D.Routes G F) (k : Fin m) :
    OffBreak (hullSize n) (R.recover.event k).location :=
  (D.patch k).openingEvent_offBreak (D.four k)

end Layout

open Kuratowski.Rotation

variable {α V₁ E₁ : Type} [DecidableEq α] {H : Graph V₁ E₁} {F₁ : Finset E₁}
variable {fs : FaceBook α} {tree chords : List (α×α)} {w : List α}

theorem rotation_vertex_code_inj (D : GraphDarts H F₁ fs tree chords)
    (T : RetainedCells fs w tree) (hNE : ∀ u ∈ fs,u≠[])
    (hD : (pairedDarts (tree ++ chords)).Nodup) :
    Function.Injective (fun v => T.mateData.sign (D.vertexSlot T hNE v)) := by
  intro u v he
  have ht : (pairedDarts tree).Nodup := (List.nodup_append.mp
    (by simpa [pairedDarts,List.flatMap_append] using hD :
      (pairedDarts tree ++ pairedDarts chords).Nodup)).1
  have ho := (T.sign_eq_iff_owner ht _ _).mp he
  rw [D.vertexSlot_owner,D.vertexSlot_owner] at ho
  exact D.word_inj ho

/-- Canonical exterior fragments of the actual retained-rotation graph.
The extra inputs are only which vertex words are original/crossing words,
the integer alternation check, and the incoming dart labels at mouths. -/
def Layout.ofRotation (D : GraphDarts H F₁ fs tree chords)
    (T : RetainedCells fs w tree) (hNE : ∀ u ∈ fs,u≠[])
    (hp : admissiblePairs fs.flatten (tree ++ chords))
    (hD : (pairedDarts (tree ++ chords)).Nodup) (hL : H.Loopless) (hInt : ¬ interleaves w chords)
    (original : V↪V₁) (crossing : Fin m↪V₁) (apart : ∀ v k, original v≠crossing k)
    (four : ∀ k, T.mateData.AlternatingFour (D.vertexSlot T hNE (crossing k)))
    (start stop : F₁→Label V m)
    (hstart : ∀ e, Fits (fun v => D.vertexSlot T hNE (original v))
      (fun k => D.vertexSlot T hNE (crossing k)) four (start e) (D.recipe T hp hD hL e).first)
    (hstop : ∀ e, Fits (fun v => D.vertexSlot T hNE (original v))
      (fun k => D.vertexSlot T hNE (crossing k)) four (stop e) (D.recipe T hp hD hL e).last) :
    Layout T.mateData V F₁ m where
  old := fun v => D.vertexSlot T hNE (original v)
  mark := fun k => D.vertexSlot T hNE (crossing k)
  old_inj := (rotation_vertex_code_inj D T hNE hD).comp original.injective
  mark_inj := (rotation_vertex_code_inj D T hNE hD).comp crossing.injective
  old_mark v k h := apart v k (rotation_vertex_code_inj D T hNE hD h)
  four := four
  exterior := D.recipe T hp hD hL
  ext_disjoint := D.recipe_disjoint T hp hD hL
  ext_laminar e f _ := D.recipe_noninterleaving T hp hD hL hInt e f
  ext_start := start
  ext_stop := stop
  fits_start := hstart
  fits_stop := hstop

end
end Kuratowski.BoundaryCodes.Matching.Inverse

#print axioms Kuratowski.BoundaryCodes.Matching.Inverse.Layout.pieces
#print axioms Kuratowski.BoundaryCodes.Matching.Inverse.Layout.Routes.recover
#print axioms Kuratowski.BoundaryCodes.Matching.Inverse.Layout.Routes.recover_count
#print axioms Kuratowski.BoundaryCodes.Matching.Inverse.Layout.Routes.recover_events
#print axioms Kuratowski.BoundaryCodes.Matching.Inverse.Layout.ofRotation

