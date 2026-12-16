import Kuratowski.BaseK5Data
import Mathlib.Tactic.Linarith

/-! The fourteen verified segments constitute simple polygonal wires. -/
namespace Kuratowski.PL.BaseK5
open Kuratowski.PL
noncomputable section

abbrev wireParam (e : K5Edge) (i : Fin (wireSize e)) (t : UnitInterval) : ℝ :=
  (wireSize e:ℝ)*(t:ℝ)-i.val

abbrev wireCurve (e : K5Edge) : UnitInterval→Plane :=
  Polygon.point (wireSize e) (wirePlace e)

structure Trace (e : K5Edge) (t : UnitInterval) where
  localIdx : Fin (wireSize e)
  globalIdx : Fin 14
  loc : Location e localIdx globalIdx
  low : 0 ≤ wireParam e localIdx t
  high : wireParam e localIdx t ≤ 1
  point_eq : wireCurve e t=affine (wireParam e localIdx t) (source globalIdx) (target globalIdx)

def trace (e : K5Edge) (t : UnitInterval) : Trace e t := Classical.choice (by
  obtain ⟨i,hi,hi'⟩ := Polygon.exists_segment (wireSize_pos e) t
  obtain ⟨j,hj⟩ := location_exists e i
  have H := Polygon.point_segment (wireSize e) i.val (wirePlace e) t i.isLt hi hi'
  obtain ⟨hs,ht⟩ := real_location hj
  rw [← hs,← ht] at H
  exact ⟨⟨i,j,hj,by linarith only [hi],by linarith only [hi'],H⟩⟩)

theorem Trace.labelEdge {e : K5Edge} {t : UnitInterval} (R : Trace e t) :
    (label R.globalIdx).1=e := congrArg Prod.fst R.loc.1

theorem Trace.labelIndex {e : K5Edge} {t : UnitInterval} (R : Trace e t) :
    (label R.globalIdx).2=R.localIdx.val := congrArg Prod.snd R.loc.1

theorem Trace.boundary {e : K5Edge} {t : UnitInterval} (R : Trace e t)
    (h : End (wireParam e R.localIdx t)) :
    ∃ (b : Fin 2) (k : Fin (wireSize e+1)), (wireSize e:ℝ)*(t:ℝ)=k.val ∧
      endpointQ R.globalIdx b=wirePoint e k.val ∧ wireCurve e t=castPoint (endpointQ R.globalIdx b) := by
  obtain ⟨b,hb,hb'⟩ := real_endpoint h
  have hh : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have hi := R.localIdx.isLt
  let k : Fin (wireSize e+1) := ⟨R.localIdx.val+b.val,by omega⟩
  refine ⟨b,k,?_,?_,R.point_eq.trans hb'⟩
  · change (wireSize e:ℝ)*(t:ℝ)=((R.localIdx.val+b.val:ℕ):ℝ)
    push_cast
    linarith only [hb]
  · have H := R.loc.2
    fin_cases b
    · change (segment R.globalIdx).1=wirePoint e (R.localIdx.val+0)
      simpa only [add_zero] using congrArg Prod.fst H
    · change (segment R.globalIdx).2=wirePoint e (R.localIdx.val+1)
      exact congrArg Prod.snd H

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

private theorem endpoints_differ (i : Fin 14) : source i≠target i := by
  have h : ∀ i : Fin 14, (segment i).1≠(segment i).2 := by decide +kernel
  exact fun H => h i (castPoint_inj H)

theorem wireCurve_injective (e : K5Edge) : Function.Injective (wireCurve e) := by
  intro t u he
  let R := trace e t
  let S := trace e u
  have meet := R.point_eq.symm.trans (he.trans S.point_eq)
  have hn : (wireSize e:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (wireSize_pos e)
  by_cases h : R.globalIdx=S.globalIdx
  · have hij : R.localIdx.val=S.localIdx.val := R.labelIndex.symm.trans <|
      (congrArg (fun i => (label i).2) h).trans S.labelIndex
    rw [h] at meet
    have hpara := affine_inj (endpoints_differ S.globalIdx) meet
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    linarith only [hpara,show (R.localIdx.val:ℝ)=S.localIdx.val by exact_mod_cast hij]
  · rcases geometric_pair_unordered h R.low R.high S.low S.high meet with hEnds|hCross
    · obtain ⟨b,i,hi,hi',he'⟩ := R.boundary hEnds.1
      obtain ⟨c,j,hj,hj',hf'⟩ := S.boundary hEnds.2
      have hh : wirePoint e i.val=wirePoint e j.val := by
        apply castPoint_inj
        rw [← hi',← hj',← he',← hf',he]
      have heq : i=j := wirePoints_inj e i j hh
      subst j
      exact Subtype.ext (mul_left_cancel₀ hn (hi.trans hj.symm))
    · have hDiff : e02≠e13 := by decide
      rcases hCross with ⟨hI,hJ,_,_⟩|⟨hJ,hI,_,_⟩
      · have ha := R.labelEdge
        have hb := S.labelEdge
        rw [hI] at ha
        rw [hJ] at hb
        exact (hDiff (ha.trans hb.symm)).elim
      · have ha := R.labelEdge
        have hb := S.labelEdge
        rw [hI] at ha
        rw [hJ] at hb
        exact (hDiff (hb.trans ha.symm)).elim

def wireArc (e : K5Edge) : Arc :=
  Polygon.arc (wireSize_pos e) (wirePlace e) (fun _ _ h=> Or.inl (wireCurve_injective e h))

theorem wireArc_endpoints (e : K5Edge) :
    (wireArc e).point zeroT=place e.val.1 ∧ (wireArc e).point oneT=place e.val.2 := by
  change wireCurve e zeroT=castPoint (vertexPoint e.val.1) ∧
    wireCurve e oneT=castPoint (vertexPoint e.val.2)
  constructor
  · rw [wireCurve,Polygon.point_first (wireSize_pos e),wirePlace,wirePoint_first]
  · rw [wireCurve,Polygon.point_last (wireSize_pos e),wirePlace,wirePoint_last]

theorem wire_avoids_vertex (e : K5Edge) (v : K5Vertex) :
    ¬ (wireArc e).interiorContains (place v) := by
  rintro ⟨t,t0,t1,h⟩
  change wireCurve e t=castPoint (vertexPoint v) at h
  let R := trace e t
  obtain ⟨j,b,hj,hb⟩ := otherEnd e v
  have hne : R.globalIdx≠j := fun h => hj ((congrArg (fun i => (label i).1) h).symm.trans R.labelEdge)
  have he : affine (b.val:ℝ) (source j) (target j) = castPoint (endpointQ j b) := by
    fin_cases b
    · simp [source,affine,endpointQ,castPoint]
    · simp [target,affine,endpointQ,castPoint]
  have hs : (0:ℝ) ≤ b.val := by positivity
  have hs' : (b.val:ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  have meet : affine (wireParam e R.localIdx t) (source R.globalIdx) (target R.globalIdx) =
      affine (b.val:ℝ) (source j) (target j) :=
    R.point_eq.symm.trans (h.trans ((congrArg castPoint hb).symm.trans he.symm))
  have er : End (wireParam e R.localIdx t) := by
    rcases geometric_pair_unordered hne R.low R.high hs hs' meet with h|h
    · exact h.1
    · exfalso
      have H : (b.val:ℝ)=1/2 := by
        rcases h with ⟨_,_,_,h⟩|⟨_,_,h,_⟩
        · exact h
        · exact h
      fin_cases b <;> norm_num at H
  obtain ⟨c,i,hi,hi',hf⟩ := R.boundary er
  have hx : wirePoint e i.val=vertexPoint v :=
    hi'.symm.trans (castPoint_inj (hf.symm.trans h))
  have ht0 : (0:ℝ)<t := t0
  have ht1 : (t:ℝ)<1 := t1
  have hn : (0:ℝ)<wireSize e := by exact_mod_cast wireSize_pos e
  rcases vertexHit e i v hx with ⟨hi0,_⟩|⟨hiN,_⟩
  · rw [hi0,Nat.cast_zero] at hi
    exact (mul_pos hn ht0).ne' hi
  · rw [hiN] at hi
    have H := mul_lt_mul_of_pos_left ht1 hn
    rw [hi,mul_one] at H
    exact (lt_irrefl _ H)

end
end Kuratowski.PL.BaseK5

