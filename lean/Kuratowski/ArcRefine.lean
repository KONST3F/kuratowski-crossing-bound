import Kuratowski.PLDrawing
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite PL refinement, with unchanged parameter function.
Additional knots subdivide old straight pieces without creating new
geometric curves, accidental self-meetings, or lost endpoints. -/
namespace Kuratowski.PL
open Classical
noncomputable section

namespace Arc

theorem knot_cover (A : Arc) (t : UnitInterval) :
    ∃ i : Fin A.pieces, A.knot i.castSucc ≤ t ∧ t ≤ A.knot i.succ := by
  let S := Finset.univ.filter (fun i : Fin (A.pieces+1) => t ≤ A.knot i)
  have he (i : Fin (A.pieces+1)) : i∈S ↔ t ≤ A.knot i := by simp [S]
  have hl : t ≤ A.knot (Fin.last A.pieces) := by
    rw [A.last]
    exact t.property.2
  have hn : S.Nonempty := ⟨_,(he _).mpr hl⟩
  let j := S.min' hn
  have hj : t ≤ A.knot j := (he _).mp (Finset.min'_mem S hn)
  have hp := A.positive
  by_cases h : j=0
  · have hj0 := h ▸ hj
    have H0 : A.knot 0 ≤ t := A.first.symm ▸ t.property.1
    let i : Fin A.pieces := ⟨0,hp⟩
    have hi : i.castSucc=0 := Fin.ext rfl
    exact ⟨i,hi.symm ▸ H0,hj0.trans (A.ordered.monotone (Fin.zero_le _))⟩
  · have hv : j.val≠0 := fun hh => h (Fin.ext hh)
    let i : Fin A.pieces := ⟨j.val-1,by have := j.isLt; omega⟩
    have hJ : i.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
    have hI : i.castSucc<j := by change j.val-1<j.val; omega
    have hT : A.knot i.castSucc < t := by
      by_contra ht
      have hS : i.castSucc∈S := (he _).mpr (le_of_not_gt ht)
      exact (not_le_of_gt hI) (Finset.min'_le S _ hS)
    exact ⟨i,hT.le,hJ.symm ▸ hj⟩

/-- Restrict either end of a knot interval without changing its affine
geometry. -/
theorem affine_on_subinterval (A : Arc) (i : Fin A.pieces)
    {s u v : UnitInterval} (h0 : A.knot i.castSucc ≤ u) (h1 : v ≤ A.knot i.succ)
    (huv : u<v) (hus : u ≤ s) (hsv : s ≤ v) :
    A.point s=affine (((s:ℝ)-(u:ℝ))/((v:ℝ)-(u:ℝ))) (A.point u) (A.point v) := by
  have hd0 : ((A.knot i.succ:ℝ)-(A.knot i.castSucc:ℝ))≠0 :=
    (sub_pos.mpr (show (A.knot i.castSucc:ℝ)<(A.knot i.succ:ℝ) from A.ordered Fin.castSucc_lt_succ)).ne'
  have hd1 : ((v:ℝ)-(u:ℝ))≠0 := (sub_pos.mpr (show (u:ℝ)<(v:ℝ) from huv)).ne'
  rw [A.segment_affine i s (h0.trans hus) (hsv.trans h1),
    A.segment_affine i u h0 (huv.le.trans h1),
    A.segment_affine i v (h0.trans huv.le) h1]
  apply Prod.ext
  · simp only [affine]
    field_simp [hd0,hd1]
    ring
  · simp only [affine]
    field_simp [hd0,hd1]
    ring

end Arc

structure SortedKnots (S : Finset UnitInterval) where
  pieces : ℕ
  positive : 0<pieces
  knot : Fin (pieces+1)→UnitInterval
  ordered : StrictMono knot
  first : knot 0=zeroT
  last : knot (Fin.last pieces)=oneT
  listed : ∀ i, knot i∈S
  covers : ∀ t∈S, ∃ i, knot i=t

namespace SortedKnots

def make (S : Finset UnitInterval) (h0 : zeroT∈S) (h1 : oneT∈S) : SortedKnots S := by
  have hdiff : zeroT≠oneT := by
    intro h
    have hh := congrArg Subtype.val h
    norm_num [zeroT,oneT] at hh
  have hs : ({zeroT,oneT} : Finset UnitInterval)⊆S := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)
  have hSize : 2 ≤ S.card := by
    have h := Finset.card_le_card hs
    simpa [Finset.card_insert_of_notMem,hdiff] using h
  let k := S.card-1
  have hk : S.card=k+1 := by unfold k; omega
  let e := S.orderIsoOfFin hk
  let K (i : Fin (k+1)) := (e i).val
  have hsM : StrictMono K := e.strictMono
  have hcover (t : UnitInterval) (ht : t∈S) : ∃ i, K i=t :=
    ⟨e.symm ⟨t,ht⟩,congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)⟩
  refine ⟨k,by unfold k; omega,K,hsM,?_,?_,fun i => (e i).property,hcover⟩
  · obtain ⟨i,hi⟩ := hcover zeroT h0
    exact le_antisymm (hi ▸ hsM.monotone (Fin.zero_le i)) (K 0).property.1
  · obtain ⟨i,hi⟩ := hcover oneT h1
    exact le_antisymm (K _).property.2 (hi ▸ hsM.monotone (Fin.le_last i))

theorem no_between {S : Finset UnitInterval} (R : SortedKnots S) (i : Fin R.pieces)
    {t : UnitInterval} (ht : t∈S) :
    ¬ (R.knot i.castSucc<t ∧ t<R.knot i.succ) := by
  obtain ⟨j,rfl⟩ := R.covers t ht
  rintro ⟨h0,h1⟩
  have hp := R.ordered.lt_iff_lt.mp h0
  have hq := R.ordered.lt_iff_lt.mp h1
  change i.val<j.val at hp
  change j.val < i.val+1 at hq
  omega

end SortedKnots

namespace Arc
variable (A : Arc)

/-- An arbitrary finite refinement of the old knots retains one old
affine piece on each of its own knot intervals. -/
theorem of_sorted_inside_old {S : Finset UnitInterval} (R : SortedKnots S)
    (hK : ∀ i, A.knot i∈S) (j : Fin R.pieces) :
    ∃ i : Fin A.pieces, A.knot i.castSucc ≤ R.knot j.castSucc ∧
      R.knot j.succ ≤ A.knot i.succ := by
  let a := R.knot j.castSucc
  let b := R.knot j.succ
  have hab : a<b := R.ordered Fin.castSucc_lt_succ
  let m : UnitInterval := ⟨((a:ℝ)+(b:ℝ))/2,by
    obtain ⟨a0,a1⟩ := a.property
    obtain ⟨b0,b1⟩ := b.property
    exact ⟨by linarith only [a0,b0],by linarith only [a1,b1]⟩⟩
  have hm0 : a<m := by
    change (a:ℝ)<((a:ℝ)+(b:ℝ))/2
    linarith only [show (a:ℝ)<(b:ℝ) from hab]
  have hm1 : m<b := by
    change ((a:ℝ)+(b:ℝ))/2<(b:ℝ)
    linarith only [show (a:ℝ)<(b:ℝ) from hab]
  obtain ⟨i,hi,hi'⟩ := A.knot_cover m
  refine ⟨i,?_,?_⟩
  · by_contra! h
    exact R.no_between j (hK _) ⟨h,hi.trans_lt hm1⟩
  · by_contra! h
    exact R.no_between j (hK _) ⟨hm0.trans_le hi',h⟩

def refine {S : Finset UnitInterval} (R : SortedKnots S) (hK : ∀ i, A.knot i∈S) : Arc where
  pieces := R.pieces
  positive := R.positive
  knot := R.knot
  ordered := R.ordered
  first := R.first
  last := R.last
  point := A.point
  continuous := A.continuous
  simple := A.simple
  segment_affine := by
    intro j t ht ht'
    obtain ⟨i,hi,hi'⟩ := A.of_sorted_inside_old R hK j
    exact A.affine_on_subinterval i hi hi' (R.ordered Fin.castSucc_lt_succ) ht ht'

@[simp] theorem refine_point {S : Finset UnitInterval} (R : SortedKnots S) (hK : ∀ i, A.knot i∈S)
    (t : UnitInterval) : (A.refine R hK).point t=A.point t := rfl
end Arc
end
end Kuratowski.PL

