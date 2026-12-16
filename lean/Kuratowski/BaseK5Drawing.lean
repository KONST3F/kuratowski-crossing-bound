import Kuratowski.BaseK5Arc
import Kuratowski.CoreBudget
import Mathlib.Tactic.Linarith

/-! A concrete, end-to-end checked one-crossing drawing of K5. -/
namespace Kuratowski.PL.BaseK5
open Kuratowski.PL
noncomputable section

abbrev G := Kind.K5.graph
abbrev F : Finset K5Edge := Finset.univ
abbrev Active := ↥F

def active (e : K5Edge) : Active := ⟨e,Finset.mem_univ _⟩

def curves : CurveSystem G F where
  place := place
  arc := fun e => wireArc e.val
  begin_at := fun e => (wireArc_endpoints e.val).1
  end_at := fun e => (wireArc_endpoints e.val).2
  avoid_vertices := fun e v => wire_avoids_vertex e.val v

def Mark (e f : K5Edge) : Prop := (e=e02 ∧ f=e13) ∨ (e=e13 ∧ f=e02)

theorem marked_meeting {e f : K5Edge} (hne : e≠f) {t u : UnitInterval}
    (ht0 : zeroT<t) (ht1 : t<oneT) (_hu0 : zeroT<u) (_hu1 : u<oneT)
    (he : wireCurve e t=wireCurve f u) :
    Mark e f ∧ wireCurve e t=(0,0) := by
  let R := trace e t
  let S := trace f u
  have hn : R.globalIdx≠S.globalIdx := fun h =>
    hne (R.labelEdge.symm.trans ((congrArg (fun i => (label i).1) h).trans S.labelEdge))
  have meet := R.point_eq.symm.trans (he.trans S.point_eq)
  rcases geometric_pair_unordered hn R.low R.high S.low S.high meet with h|h
  · obtain ⟨b,i,hi,_,hB⟩ := R.boundary h.1
    obtain ⟨c,j,hj,_,hC⟩ := S.boundary h.2
    have hEnds : endpointQ R.globalIdx b=endpointQ S.globalIdx c :=
      castPoint_inj (hB.symm.trans (he.trans hC))
    have hne' : (label R.globalIdx).1≠(label S.globalIdx).1 := by
      rw [R.labelEdge,S.labelEdge]
      exact hne
    obtain ⟨v,hv⟩ := commonEndpoints R.globalIdx S.globalIdx b c hne' hEnds
    exact (wire_avoids_vertex e v ⟨t,ht0,ht1,hB.trans (congrArg castPoint hv)⟩).elim
  · rcases h with ⟨hI,hJ,hR,hS⟩|⟨hJ,hI,hS,hR⟩
    · have hEl := R.labelEdge
      have hFl := S.labelEdge
      rw [hI] at hEl
      rw [hJ] at hFl
      refine ⟨Or.inl ⟨hEl.symm,hFl.symm⟩,?_⟩
      have hP := R.point_eq
      rw [hI,hR] at hP
      exact hP.trans crossing_at_origin.1
    · have hEl := R.labelEdge
      have hFl := S.labelEdge
      rw [hI] at hEl
      rw [hJ] at hFl
      refine ⟨Or.inr ⟨hEl.symm,hFl.symm⟩,?_⟩
      have hP := R.point_eq
      rw [hI,hR] at hP
      exact hP.trans crossing_at_origin.2.1

theorem marked_common {e f : Active} (hne : e≠f) {x : Plane}
    (he : (curves.arc e).interiorContains x) (hf : (curves.arc f).interiorContains x) :
    Mark e.val f.val ∧ x=(0,0) := by
  obtain ⟨t,ht0,ht1,ht⟩ := he
  obtain ⟨u,hu0,hu1,hu⟩ := hf
  have h := marked_meeting (fun h => hne (Subtype.ext h)) ht0 ht1 hu0 hu1 (ht.trans hu.symm)
  exact ⟨h.1,ht.symm.trans h.2⟩

theorem proper_symm {e f : Active} {x : Plane} (h : curves.Proper e f x) :
    curves.Proper f e x := by
  obtain ⟨i,j,hi,hj,hd⟩ := h
  refine ⟨j,i,hj,hi,?_⟩
  have he (a b : Plane) : det a b = -det b a := by
    unfold det
    ring
  exact fun H => hd (by rw [he _,H,neg_zero])

def half : UnitInterval := ⟨(1:ℝ)/2,by norm_num⟩

private theorem one_piece {e : K5Edge} (hn : wireSize e=1) (t : UnitInterval) :
    wireCurve e t=affine t (place e.val.1) (place e.val.2) := by
  have hi : 0<wireSize e := wireSize_pos e
  have ht := Polygon.point_segment (wireSize e) 0 (wirePlace e) t hi
    (by simpa only [hn,Nat.cast_one,one_mul,Nat.cast_zero] using t.property.1)
    (by simpa only [hn,Nat.cast_one,one_mul,Nat.cast_zero,zero_add] using t.property.2)
  have hStart : wirePlace e 0=place e.val.1 := congrArg castPoint (wirePoint_first e)
  have hEnd : wirePlace e 1=place e.val.2 := congrArg castPoint (by rw [← hn,wirePoint_last])
  rw [wireCurve,ht]
  simp only [hn,Nat.cast_one,one_mul,Nat.cast_zero,sub_zero,Nat.zero_add,hStart,hEnd]

theorem proper_origin : curves.Proper (active e02) (active e13) (0,0) := by
  have hn02 : wireSize e02=1 := by decide +kernel
  have hn13 : wireSize e13=1 := by decide +kernel
  let i : Fin ((curves.arc (active e02)).pieces) := ⟨0,wireSize_pos e02⟩
  let j : Fin ((curves.arc (active e13)).pieces) := ⟨0,wireSize_pos e13⟩
  have hI0 : i.castSucc=0 := Fin.ext rfl
  have hJ0 : j.castSucc=0 := Fin.ext rfl
  have hI1 : i.succ=Fin.last (curves.arc (active e02)).pieces := Fin.ext hn02.symm
  have hJ1 : j.succ=Fin.last (curves.arc (active e13)).pieces := Fin.ext hn13.symm
  have hP02 : wireCurve e02 half=(0,0) := by
    rw [one_piece hn02]
    norm_num [half,affine,place,e02,vertexPoint,locations,castPoint]
  have hP13 : wireCurve e13 half=(0,0) := by
    rw [one_piece hn13]
    norm_num [half,affine,place,e13,vertexPoint,locations,castPoint]
  refine ⟨i,j,?_,?_,?_⟩
  · refine ⟨half,?_,?_,hP02⟩
    · rw [hI0,(curves.arc (active e02)).first]
      change (0:ℝ)<(1:ℝ)/2
      norm_num
    · rw [hI1,(curves.arc (active e02)).last]
      change (1:ℝ)/2<1
      norm_num
  · refine ⟨half,?_,?_,hP13⟩
    · rw [hJ0,(curves.arc (active e13)).first]
      change (0:ℝ)<(1:ℝ)/2
      norm_num
    · rw [hJ1,(curves.arc (active e13)).last]
      change (1:ℝ)/2<1
      norm_num
  · unfold Arc.direction
    rw [hI0,hI1,hJ0,hJ1,(curves.arc (active e02)).first,(curves.arc (active e02)).last,
      (curves.arc (active e13)).first,(curves.arc (active e13)).last]
    change det (displacement ((wireArc e02).point zeroT) ((wireArc e02).point oneT))
      (displacement ((wireArc e13).point zeroT) ((wireArc e13).point oneT))≠0
    rw [(wireArc_endpoints e02).1,(wireArc_endpoints e02).2,
      (wireArc_endpoints e13).1,(wireArc_endpoints e13).2]
    norm_num [det,displacement,place,e02,e13,vertexPoint,locations,castPoint]

private theorem open_segment_interior {A : Arc} {i : Fin A.pieces} {x : Plane}
    (h : A.onOpenSegment i x) : A.interiorContains x := by
  obtain ⟨t,ht0,ht1,ht⟩ := h
  have h0 : zeroT ≤ A.knot i.castSucc := (A.knot i.castSucc).property.1
  have h1 : A.knot i.succ ≤ oneT := (A.knot i.succ).property.2
  exact ⟨t,h0.trans_lt ht0,ht1.trans_le h1,ht⟩

theorem proper_mark {e f : Active} (hne : e≠f) {x : Plane}
    (h : curves.Proper e f x) : Mark e.val f.val ∧ x=(0,0) := by
  obtain ⟨i,j,hi,hj,_⟩ := h
  exact marked_common hne (open_segment_interior hi) (open_segment_interior hj)

theorem distinct_active : active e02≠active e13 := by
  intro H
  exact (by decide : e02≠e13) (congrArg Subtype.val H)

def drawing : Drawing G F where
  curves := curves
  all_meetings_proper := by
    intro e f hne x he hf
    obtain ⟨h,xEq⟩ := marked_common hne he hf
    subst x
    rcases h with ⟨he,hf⟩|⟨he,hf⟩
    · have hE : e=active e02 := Subtype.ext he
      have hF : f=active e13 := Subtype.ext hf
      rw [hE,hF]
      exact proper_origin
    · have hE : e=active e13 := Subtype.ext he
      have hF : f=active e02 := Subtype.ext hf
      rw [hE,hF]
      exact proper_symm proper_origin
  no_triple := by
    intro e f h hef hfh hhe x he hf hh
    rcases (marked_common hef he hf).1 with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases (marked_common (Ne.symm hhe) he hh).1 with ⟨c,d⟩|⟨c,d⟩
    · exact hfh (Subtype.ext (b.trans d.symm))
    · exact (by decide : e02≠e13) (a.symm.trans c)
    · exact (by decide : e13≠e02) (a.symm.trans c)
    · exact hfh (Subtype.ext (b.trans d.symm))
  crossings := 1
  event := fun _ => ⟨active e02,active e13,distinct_active,(0,0),proper_origin⟩
  no_duplicates := fun _ _ _ => Subsingleton.elim _ _
  all_recorded := by
    intro e f hne x h
    obtain ⟨hh,hx⟩ := proper_mark hne h
    refine ⟨0,hx.symm,?_⟩
    rcases hh with ⟨he,hf⟩|⟨he,hf⟩
    · exact Or.inl ⟨Subtype.ext he.symm,Subtype.ext hf.symm⟩
    · exact Or.inr ⟨Subtype.ext hf.symm,Subtype.ext he.symm⟩

theorem crossing_count : drawing.crossings=1 := rfl

theorem weighted_bound :
    WeightedBound G F := by
  intro w hw
  exact ⟨drawing,one_crossing_occurrence_budget drawing (by decide) (prototype_occurs .K5) w hw⟩

end
end Kuratowski.PL.BaseK5

