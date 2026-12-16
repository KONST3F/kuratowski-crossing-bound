import Kuratowski.OpenedSubdivision
import Kuratowski.SegmentCheck
import ConvexRoomPL

/-! Exact rational certificates for a finite set of straight fragments.
Finite checking of all pair and vertex conditions is separate from the
real-parameter soundness proved here. -/
namespace Kuratowski.PL.RationalDiagram

open Kuratowski.PL.Segment
open Kuratowski.PL.FragmentRecovery
open Classical
noncomputable section

abbrev QPt := ℚ×ℚ

def realPoint (p : QPt) : Plane := (p.1,p.2)

theorem realPoint_inj : Function.Injective realPoint := by
  intro p q h
  apply Prod.ext
  · have H : (p.1:ℝ)=q.1 := congrArg Prod.fst h
    exact_mod_cast H
  · have H : (p.2:ℝ)=q.2 := congrArg Prod.snd h
    exact_mod_cast H

def qaffine (t : ℚ) (p q : QPt) : QPt := ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)
def qsub (p q : QPt) : QPt := (q.1-p.1,q.2-p.2)
def qdet (p q : QPt) : ℚ := p.1*q.2-p.2*q.1
def openQ (s : ℚ) : Prop := 0<s ∧ s<1
instance (s : ℚ) : Decidable (openQ s) := by unfold openQ; infer_instance

@[simp] theorem realPoint_affine (t : ℚ) (p q : QPt) :
    realPoint (qaffine t p q)=affine t (realPoint p) (realPoint q) := by
  apply Prod.ext <;> simp [realPoint,qaffine,affine]

theorem real_denom (p q u v : QPt) :
    denom (realPoint p) (realPoint q) (realPoint u) (realPoint v) =
      (qdet (qsub p q) (qsub u v):ℝ) := by
  simp [denom,det,displacement,realPoint,qdet,qsub]
 
theorem real_numLeft (p u v : QPt) :
    numeratorLeft (realPoint p) (realPoint u) (realPoint v) =
      (qdet (qsub p u) (qsub u v):ℝ) := by
  simp [numeratorLeft,det,displacement,realPoint,qdet,qsub]
 
theorem real_numRight (p q u : QPt) :
    numeratorRight (realPoint p) (realPoint q) (realPoint u) =
      (qdet (qsub p u) (qsub p q):ℝ) := by
  simp [numeratorRight,det,displacement,realPoint,qdet,qsub]
 
def SepQ (p q u v : ℚ) : Prop :=
  p≠q ∧ u≠v ∧ (max p q ≤ min u v ∨ max u v ≤ min p q)
instance (p q u v : ℚ) : Decidable (SepQ p q u v) := by unfold SepQ; infer_instance

private theorem affine_coord_interior {a b t : ℝ} (h : a≠b) (h0 : 0<t) (h1 : t<1) :
    min a b < (1-t)*a+t*b ∧ (1-t)*a+t*b < max a b := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    constructor
    · have hp := mul_pos h0 (sub_pos.mpr h); linarith only [hp]
    · have hp := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h); linarith only [hp]
  · rw [min_eq_right h.le,max_eq_left h.le]
    constructor
    · have hp := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h); linarith only [hp]
    · have hp := mul_pos h0 (sub_pos.mpr h); linarith only [hp]

theorem sepQ_no_meet {a b c d : ℚ} (h : SepQ a b c d) {r s : ℝ}
    (hr0 : 0<r) (hr1 : r<1) (hs0 : 0<s) (hs1 : s<1) :
    ((1-r)*a+r*b : ℝ) ≠ (1-s)*c+s*d := by
  obtain ⟨ha,hb,hc⟩ := h
  have H := affine_coord_interior (by exact_mod_cast ha : (a:ℝ)≠b) hr0 hr1
  have K := affine_coord_interior (by exact_mod_cast hb : (c:ℝ)≠d) hs0 hs1
  intro He
  rcases hc with (hc|hc)
  · have hh : max (a:ℝ) b ≤ min (c:ℝ) d := by exact_mod_cast hc
    exact not_lt_of_ge ((K.1.trans_eq He.symm).le) (H.2.trans_le hh)
  · have hh : max (c:ℝ) d ≤ min (a:ℝ) b := by exact_mod_cast hc
    exact not_lt_of_ge ((H.1.trans_eq He).le) (K.2.trans_le hh)

structure Data (v e m : ℕ) where
  coord : Fin v→QPt
  source : Fin e→Fin v
  target : Fin e→Fin v
  cross : Fin m→Fin e×Fin e
  crossAt : Fin m→QPt
  param : Fin m→ℚ×ℚ

namespace Data
variable {v e m : ℕ} (D : Data v e m)

def S (i : Fin e) : QPt := D.coord (D.source i)
def T (i : Fin e) : QPt := D.coord (D.target i)
def den (i j : Fin e) : ℚ := qdet (qsub (D.S i) (D.T i)) (qsub (D.S j) (D.T j))
def numL (i j : Fin e) : ℚ := qdet (qsub (D.S i) (D.S j)) (qsub (D.S j) (D.T j))
def numR (i j : Fin e) : ℚ := qdet (qsub (D.S i) (D.S j)) (qsub (D.S i) (D.T i))

def eventOf (i j : Fin e) (x : QPt) : Prop :=
  ∃ k, x=D.crossAt k ∧ (D.cross k=(i,j) ∨ D.cross k=(j,i))

def PairCheck (i j : Fin e) : Prop :=
  if D.den i j=0 then
    D.numL i j≠0 ∨ SepQ (D.S i).1 (D.T i).1 (D.S j).1 (D.T j).1 ∨
      SepQ (D.S i).2 (D.T i).2 (D.S j).2 (D.T j).2
  else
    let r := D.numL i j / D.den i j
    let s := D.numR i j / D.den i j
    openQ r ∧ openQ s → D.eventOf i j (qaffine r (D.S i) (D.T i))

instance (i j : Fin e) (x : QPt) : Decidable (D.eventOf i j x) := by unfold eventOf; infer_instance
instance (i j : Fin e) : Decidable (D.PairCheck i j) := by unfold PairCheck; infer_instance

def pointParam (i : Fin e) (p : QPt) : ℚ :=
  if (D.T i).1 = (D.S i).1 then (p.2-(D.S i).2)/((D.T i).2-(D.S i).2)
  else (p.1-(D.S i).1)/((D.T i).1-(D.S i).1)

def VertexCheck (i : Fin e) (j : Fin v) : Prop :=
    ¬ openQ (D.pointParam i (D.coord j)) ∨
      D.coord j≠qaffine (D.pointParam i (D.coord j)) (D.S i) (D.T i)

instance (i : Fin e) (j : Fin v) : Decidable (D.VertexCheck i j) := by unfold VertexCheck; infer_instance

structure Checked : Prop where
  coords : Function.Injective D.coord
  ends : ∀ i, D.source i≠D.target i
  points : Function.Injective D.crossAt
  pairs : ∀ i j, i≠j → D.PairCheck i j
  vertices : ∀ i j, D.VertexCheck i j
  cross_param : ∀ k, openQ (D.param k).1 ∧ openQ (D.param k).2 ∧
    qaffine (D.param k).1 (D.S (D.cross k).1) (D.T (D.cross k).1)=D.crossAt k ∧
    qaffine (D.param k).2 (D.S (D.cross k).2) (D.T (D.cross k).2)=D.crossAt k ∧
    D.den (D.cross k).1 (D.cross k).2≠0

namespace Checked
variable {D} (C : D.Checked)
include C

theorem ends_ne (i : Fin e) : D.S i≠D.T i := fun h => C.ends i (C.coords h)

theorem pointParam_sound {i : Fin e} {p : QPt} {r : ℝ}
    (h : affine r (realPoint (D.S i)) (realPoint (D.T i))=realPoint p) :
    (D.pointParam i p:ℝ)=r := by
  unfold pointParam
  split
  next hX =>
    have hY : (D.T i).2≠(D.S i).2 := fun hY => C.ends_ne i (Prod.ext hX.symm hY.symm)
    have h' := congrArg Prod.snd h
    change (1-r)*(D.S i).2+r*(D.T i).2 = p.2 at h'
    have hD : ((D.T i).2:ℝ)≠(D.S i).2 := by exact_mod_cast hY
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr hD)).mpr
    linarith only [h']
  next hX =>
    have h' := congrArg Prod.fst h
    change (1-r)*(D.S i).1+r*(D.T i).1 = p.1 at h'
    have hD : ((D.T i).1:ℝ)≠(D.S i).1 := by exact_mod_cast hX
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr hD)).mpr
    linarith only [h']

theorem geometric_vertex {i : Fin e} {j : Fin v} {r : ℝ} (hr : 0<r) (hr' : r<1) :
    affine r (realPoint (D.S i)) (realPoint (D.T i)) ≠ realPoint (D.coord j) := by
  intro h
  have he := C.pointParam_sound h
  rcases C.vertices i j with (hN|hN)
  · exact hN ⟨by exact_mod_cast (show (0:ℝ)<(D.pointParam i (D.coord j):ℝ) from he.symm ▸ hr),
      by exact_mod_cast (show (D.pointParam i (D.coord j):ℝ)<1 from he.symm ▸ hr')⟩
  · exact hN (realPoint_inj (h.symm.trans (by rw [realPoint_affine,he])))

theorem geometric_pair {i j : Fin e} (hne : i≠j) {r s : ℝ}
    (hr : 0<r) (hr' : r<1) (hs : 0<s) (hs' : s<1)
    (h : affine r (realPoint (D.S i)) (realPoint (D.T i)) =
      affine s (realPoint (D.S j)) (realPoint (D.T j))) :
    ∃ k, affine r (realPoint (D.S i)) (realPoint (D.T i))=realPoint (D.crossAt k) ∧
      (D.cross k=(i,j) ∨ D.cross k=(j,i)) := by
  have H := C.pairs i j hne
  obtain ⟨hL,hR⟩ := Segment.necessary h
  rw [real_denom,real_numLeft] at hL
  rw [real_denom,real_numRight] at hR
  by_cases hd : D.den i j=0
  · simp only [PairCheck,hd,ite_true] at H
    rcases H with (H|H|H)
    · change (D.numL i j:ℝ)=r*(D.den i j:ℝ) at hL
      have H0 : (D.numL i j:ℝ)=0 := by simpa only [hd,Rat.cast_zero,mul_zero] using hL
      exact (H (by exact_mod_cast H0)).elim
    · exact (sepQ_no_meet H hr hr' hs hs' (congrArg Prod.fst h)).elim
    · exact (sepQ_no_meet H hr hr' hs hs' (congrArg Prod.snd h)).elim
  · have hd' : (D.den i j:ℝ)≠0 := by exact_mod_cast hd
    have HR : ((D.numL i j / D.den i j : ℚ):ℝ)=r := by
      rw [Rat.cast_div]
      exact (div_eq_iff hd').mpr hL
    have HS : ((D.numR i j / D.den i j : ℚ):ℝ)=s := by
      rw [Rat.cast_div]
      exact (div_eq_iff hd').mpr hR
    simp only [PairCheck,hd,ite_false] at H
    obtain ⟨k,hx,hPair⟩ := H
      ⟨⟨by exact_mod_cast (show (0:ℝ)<((D.numL i j/D.den i j:ℚ):ℝ) from HR.symm ▸ hr),
        by exact_mod_cast (show ((D.numL i j/D.den i j:ℚ):ℝ)<1 from HR.symm ▸ hr')⟩,
       ⟨by exact_mod_cast (show (0:ℝ)<((D.numR i j/D.den i j:ℚ):ℝ) from HS.symm ▸ hs),
        by exact_mod_cast (show ((D.numR i j/D.den i j:ℚ):ℝ)<1 from HS.symm ▸ hs')⟩⟩
    exact ⟨k,by rw [← hx,realPoint_affine,HR],hPair⟩

def arc (i : Fin e) : Arc :=
  affineArc (realPoint (D.S i)) (realPoint (D.T i)) (fun he => C.ends_ne i (realPoint_inj he))

theorem arc_begins (i : Fin e) : (C.arc i).point zeroT=realPoint (D.S i) :=
  affineArc_first ..
theorem arc_ends (i : Fin e) : (C.arc i).point oneT=realPoint (D.T i) :=
  affineArc_last ..

theorem actual_cross (k : Fin m) :
    (C.arc (D.cross k).1).ProperBetween (C.arc (D.cross k).2) (realPoint (D.crossAt k)) := by
  obtain ⟨hl,hr,h1,h2,hd⟩ := C.cross_param k
  let i := (D.cross k).1
  let j := (D.cross k).2
  have H1 : ConvexRoom.OpenSegment (realPoint (D.S i)) (realPoint (D.T i)) (realPoint (D.crossAt k)) :=
    ⟨(D.param k).1,by exact_mod_cast hl.1,by exact_mod_cast hl.2,
      (congrArg realPoint h1.symm).trans (realPoint_affine ..)⟩
  have H2 : ConvexRoom.OpenSegment (realPoint (D.S j)) (realPoint (D.T j)) (realPoint (D.crossAt k)) :=
    ⟨(D.param k).2,by exact_mod_cast hr.1,by exact_mod_cast hr.2,
      (congrArg realPoint h2.symm).trans (realPoint_affine ..)⟩
  refine ⟨(C.arc i).firstPiece,(C.arc j).firstPiece,
    (affineArc_open ..).mpr H1,(affineArc_open ..).mpr H2,?_⟩
  unfold arc
  rw [affineArc_dir,affineArc_dir]
  change denom _ _ _ _ ≠ 0
  rw [real_denom]
  exact_mod_cast hd

theorem crossing_distinct (k : Fin m) : (D.cross k).1≠(D.cross k).2 := by
  intro h
  have hz : D.den (D.cross k).1 (D.cross k).1=0 := by
    unfold den qdet
    ring
  exact (C.cross_param k).2.2.2.2 (h ▸ hz)

def fragments : Pieces (Fin v) (Fin e) m where
  label := ⟨fun i => realPoint (D.coord i),fun _ _ h => C.coords (realPoint_inj h)⟩
  arc := C.arc
  begin := D.source
  finish := D.target
  geometry_begin := C.arc_begins
  geometry_finish := C.arc_ends
  injective i _ _ h := Subtype.ext (affine_parameter_injective (fun h => C.ends_ne i (realPoint_inj h)) h)
  avoids_labels i j h := by
    obtain ⟨r,h0,h1,he⟩ := h
    exact C.geometric_vertex h0 h1 he
  left k := (D.cross k).1
  right k := (D.cross k).2
  point k := realPoint (D.crossAt k)
  points_inj _ _ h := C.points (realPoint_inj h)
  event_proper := C.actual_cross
  only_crossings i j h X he hf := by
    obtain ⟨r,h0,h1,he⟩ := he
    obtain ⟨s,h2,h3,hf⟩ := hf
    obtain ⟨k,hx,hPair⟩ := C.geometric_pair h h0 h1 h2 h3 (he.trans hf.symm)
    exact ⟨k,he.symm.trans hx,hPair.imp (fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
          (fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)⟩

abbrev allEdges : Finset (Fin e) := Finset.univ

def active (i : Fin e) : allEdges (e:=e) := ⟨i,Finset.mem_univ _⟩

def segment_plan : Plan C.fragments C.fragments.opened allEdges where
  vertex := Function.Embedding.refl _
  owner := active
  cross_owners k h := C.crossing_distinct k (congrArg Subtype.val h)
  route := fun i => [(i.val,false)]
  valid e := Pieces.Word.one (e.val,false)
  begins _ := rfl
  finishes _ := rfl
  piece_owner := by
    intro i p h
    have he := List.mem_singleton.mp h
    subst p
    exact Subtype.ext rfl
  uses_left k := ⟨((D.cross k).1,false),List.mem_cons_self,rfl⟩
  uses_right k := ⟨((D.cross k).2,false),List.mem_cons_self,rfl⟩
  junctions_not_vertices _ _ := by simp [Pieces.junctionLabels]
  junctions_distinct _ _ _ _ := by simp [Pieces.junctionLabels]

def segment_drawing : Drawing C.fragments.opened allEdges := C.segment_plan.drawing

theorem segment_count : C.segment_drawing.crossings=m := rfl

end Checked
end Data
end
end Kuratowski.PL.RationalDiagram

#print axioms Kuratowski.PL.RationalDiagram.Data.Checked.geometric_pair
#print axioms Kuratowski.PL.RationalDiagram.Data.Checked.fragments
#print axioms Kuratowski.PL.RationalDiagram.Data.Checked.segment_drawing

