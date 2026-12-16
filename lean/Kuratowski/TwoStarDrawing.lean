import Kuratowski.TwoStar

/-! A realized crossing-free two-star model. Its positions may be supplied
by the local disk surgery; this theorem does not itself construct the
disk or match the existing boundary labels. -/
namespace Kuratowski.PL.TwoStar
open Kuratowski.PL
open Classical
noncomputable section
universe u v

abbrev Vert (L : Type u) (R : Type v) := Fin 2 ⊕ (L⊕R)
abbrev Edg (L : Type u) (R : Type v) := Unit ⊕ (L⊕R)
variable {L : Type u} {R : Type v}

def leftCenter : Vert L R := Sum.inl 0
def rightCenter : Vert L R := Sum.inl 1
def leftPort (i : L) : Vert L R := Sum.inr (Sum.inl i)
def rightPort (i : R) : Vert L R := Sum.inr (Sum.inr i)

def bridge : Edg L R := Sum.inl ()
def leftSpoke (i : L) : Edg L R := Sum.inr (Sum.inl i)
def rightSpoke (i : R) : Edg L R := Sum.inr (Sum.inr i)

def graph (L : Type u) (R : Type v) : Graph (Vert L R) (Edg L R) where
  ends := fun e => e.elim (fun _ => (leftCenter,rightCenter))
    (Sum.elim (fun i => (leftCenter,leftPort i)) (fun i => (rightCenter,rightPort i)))

theorem graph_loopless : (graph L R).Loopless := by
  rintro (a|(a|a)) hh
  · have hh' : (0:Fin 2)=1 := Sum.inl.inj hh
    exact (by decide : (0:Fin 2)≠1) hh'
  · cases hh
  · cases hh

structure Positions (L : Type u) (R : Type v) where
  place : Vert L R ↪ Plane
  ordered : (place leftCenter).1 < (place rightCenter).1
  left_out : ∀ i : L, (place (leftPort i)).1 < (place leftCenter).1
  right_out : ∀ i : R, (place rightCenter).1 < (place (rightPort i)).1
  left_nocollinear : ∀ i j : L, i≠j →
    det (displacement (place leftCenter) (place (leftPort i)))
      (displacement (place leftCenter) (place (leftPort j)))≠0
  right_nocollinear : ∀ i j : R, i≠j →
    det (displacement (place rightCenter) (place (rightPort i)))
      (displacement (place rightCenter) (place (rightPort j)))≠0

namespace Positions
variable (P : Positions L R)

def start (e : Edg L R) : Plane := P.place ((graph L R).ends e).1
def finish (e : Edg L R) : Plane := P.place ((graph L R).ends e).2

theorem endpoints_ne (e : Edg L R) : P.start e≠P.finish e :=
  fun h => graph_loopless e (P.place.injective h)

/-- An open point of any one straight edge cannot be on another
closed edge. This includes all bridge-spoke and spoke-spoke cases. -/
theorem open_edge_other_closed {e f : Edg L R} (hne : e≠f)
    {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    affine s (P.start e) (P.finish e)≠affine t (P.start f) (P.finish f) := by
  rintro he
  rcases e with (⟨⟩|(i|i)) <;> rcases f with (⟨⟩|(j|j))
  · exact hne rfl
  · exact hs.ne' (left_bridge_only_center P.ordered (P.left_out j) ht hs.le hs'.le he.symm).2
  · exact hs'.ne (right_bridge_only_center P.ordered (P.right_out j) ht hs.le hs'.le he.symm).2
  · exact hs.ne' (left_bridge_only_center P.ordered (P.left_out i) hs.le ht ht' he).1
  · have h : i≠j := fun h => hne (congrArg leftSpoke h)
    exact hs.ne' (same_center_only_center (P.left_nocollinear i j h) he).1
  · exact opposite_disjoint P.ordered (P.left_out i) (P.right_out j) hs.le ht he
  · exact hs.ne' (right_bridge_only_center P.ordered (P.right_out i) hs.le ht ht' he).1
  · exact opposite_disjoint P.ordered (P.left_out j) (P.right_out i) ht hs.le he.symm
  · have h : i≠j := fun h => hne (congrArg rightSpoke h)
    exact hs.ne' (same_center_only_center (P.right_nocollinear i j h) he).1

private theorem affine_inj {a b : Plane} (h : a≠b) :
    Function.Injective (fun r : ℝ => affine r a b) := by
  intro r s hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  simp only [affine] at h1 h2
  by_cases hn : a.1=b.1
  · have ht : a.2≠b.2 := fun hh=> h (Prod.ext hn hh)
    have h' : (r-s)*(b.2-a.2)=0 := by linarith only [h2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (Ne.symm ht)))
  · have h' : (r-s)*(b.1-a.1)=0 := by linarith only [h1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (Ne.symm hn)))

private def points (e : Edg L R) (i : ℕ) : Plane := if i=0 then P.start e else P.finish e

private theorem point_eq (e : Edg L R) (t : UnitInterval) :
    Polygon.point 1 (P.points e) t=affine t (P.start e) (P.finish e) := by
  have h := Polygon.point_segment 1 0 (P.points e) t (by decide)
    (by simpa only [Nat.cast_zero,Nat.cast_one,one_mul] using t.property.1)
    (by simpa only [Nat.cast_zero,Nat.cast_one,one_mul,zero_add] using t.property.2)
  simpa [points] using h

def segmentArc (e : Edg L R) : Arc :=
  Polygon.arc (n:=1) (by decide) (P.points e) (fun a b h=> by
    left
    apply Subtype.ext
    apply affine_inj (P.endpoints_ne e)
    rwa [P.point_eq e a,P.point_eq e b] at h)

theorem segmentArc_point (e : Edg L R) (t : UnitInterval) :
    (P.segmentArc e).point t=affine t (P.start e) (P.finish e) := P.point_eq e t

theorem vertex_endpoint (v : Vert L R) :
    ∃ (e : Edg L R) (t : UnitInterval), (t=zeroT ∨ t=oneT) ∧ (P.segmentArc e).point t=P.place v := by
  rcases v with v|(v|v)
  · fin_cases v
    · exact ⟨bridge,zeroT,Or.inl rfl,by rw [P.segmentArc_point]; simp [start,graph,zeroT,affine,leftCenter,bridge]⟩
    · exact ⟨bridge,oneT,Or.inr rfl,by rw [P.segmentArc_point]; simp [finish,graph,oneT,affine,rightCenter,bridge]⟩
  · exact ⟨leftSpoke v,oneT,Or.inr rfl,by rw [P.segmentArc_point]; simp [finish,graph,oneT,affine,leftSpoke,leftPort]⟩
  · exact ⟨rightSpoke v,oneT,Or.inr rfl,by rw [P.segmentArc_point]; simp [finish,graph,oneT,affine,rightSpoke,rightPort]⟩

theorem segmentArc_avoids (e : Edg L R) (v : Vert L R) :
    ¬ (P.segmentArc e).interiorContains (P.place v) := by
  rintro ⟨t,ht0,ht1,ht⟩
  obtain ⟨f,s,hends,hs⟩ := P.vertex_endpoint v
  have H := ht.trans hs.symm
  rw [P.segmentArc_point,P.segmentArc_point] at H
  by_cases h : e=f
  · subst f
    have H' := Subtype.ext (affine_inj (P.endpoints_ne e) H)
    rcases hends with h|h
    · exact ht0.ne' (H'.trans h)
    · exact ht1.ne (H'.trans h)
  · exact (P.open_edge_other_closed h ht0 ht1 s.property.1 s.property.2) H

variable [Fintype L] [Fintype R]
abbrev allEdges : Finset (Edg L R) := Finset.univ

def curves : CurveSystem (graph L R) (allEdges (L:=L) (R:=R)) where
  place := P.place
  arc := fun e => P.segmentArc e.val
  begin_at := fun e => by rw [P.segmentArc_point]; simp [zeroT,affine,start]
  end_at := fun e => by rw [P.segmentArc_point]; simp [oneT,affine,finish]
  avoid_vertices := fun e v => P.segmentArc_avoids e.val v

theorem no_common {e f : allEdges (L:=L) (R:=R)} (hne : e≠f) {p : Plane}
    (h : (P.curves.arc e).interiorContains p) (h' : (P.curves.arc f).interiorContains p) : False := by
  obtain ⟨s,hs0,hs1,hs⟩ := h
  obtain ⟨t,_,_,ht⟩ := h'
  change (P.segmentArc e.val).point s=p at hs
  change (P.segmentArc f.val).point t=p at ht
  rw [P.segmentArc_point] at hs ht
  exact (P.open_edge_other_closed (fun h => hne (Subtype.ext h)) hs0 hs1 t.property.1 t.property.2)
    (hs.trans ht.symm)

private theorem open_in_arc {A : Arc} {i : Fin A.pieces} {p : Plane} (h : A.onOpenSegment i p) :
    A.interiorContains p := by
  obtain ⟨t,h0,h1,ht⟩ := h
  have a : zeroT ≤ A.knot i.castSucc := (A.knot i.castSucc).property.1
  have b : A.knot i.succ ≤ oneT := (A.knot i.succ).property.2
  exact ⟨t,a.trans_lt h0,h1.trans_le b,ht⟩

/-- A genuine local PL drawing of the two stars plus bridge, not an
assertion about embedding this gadget into a larger disk. -/
def drawing : Drawing (graph L R) (allEdges (L:=L) (R:=R)) where
  curves := P.curves
  all_meetings_proper := fun _ _ hne _ h h' => (P.no_common hne h h').elim
  no_triple := fun _ _ _ hne _ _ _ h h' _ => P.no_common hne h h'
  crossings := 0
  event := Fin.elim0
  no_duplicates := fun i => Fin.elim0 i
  all_recorded := by
    intro e f hne x h
    obtain ⟨i,j,hi,hj,_⟩ := h
    exact (P.no_common hne (open_in_arc hi) (open_in_arc hj)).elim

theorem drawing_no_crossings : P.drawing.crossings=0 := rfl

end Positions
end
end Kuratowski.PL.TwoStar

