import Kuratowski.Fold
import Kuratowski.ArcRefine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact PL reparametrization for the chain fold: all old time knots
are retained, and every preimage of a vertical breakpoint on a
nonvertical old piece is inserted. Vertical pieces are already
contained in one closed slab, including a vertical wall itself. -/
namespace Kuratowski.PL.Fold
open Kuratowski.PL
open Classical
noncomputable section

def WithinWindow (n : ℕ) (A : Arc) : Prop :=
  ∀ t : UnitInterval, 0 ≤ (A.point t).1 ∧ (A.point t).1 ≤ n

def OnOld (A : Arc) (i : Fin A.pieces) (t : UnitInterval) : Prop :=
  A.knot i.castSucc ≤ t ∧ t ≤ A.knot i.succ

def Nonvertical (A : Arc) (i : Fin A.pieces) : Prop :=
  (A.point (A.knot i.castSucc)).1≠(A.point (A.knot i.succ)).1

def CutAt (A : Arc) (i : Fin A.pieces) (k : ℕ) : Prop :=
  Nonvertical A i ∧ ∃ t : UnitInterval, OnOld A i t ∧ (A.point t).1=k

def oneCut (A : Arc) (i : Fin A.pieces) (k : ℕ) : Finset UnitInterval :=
  if h : CutAt A i k then {h.2.choose} else ∅

def oldKnots (A : Arc) : Finset UnitInterval := Finset.univ.image A.knot

def cutKnots (A : Arc) (n : ℕ) : Finset UnitInterval :=
  Finset.univ.biUnion (fun i : Fin A.pieces => (Finset.range (n+1)).biUnion (oneCut A i))

def allKnots (A : Arc) (n : ℕ) : Finset UnitInterval := oldKnots A∪cutKnots A n

theorem old_in_all (A : Arc) (n : ℕ) (i : Fin (A.pieces+1)) :
    A.knot i∈allKnots A n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem old_zero_in_all (A : Arc) (n : ℕ) : zeroT∈allKnots A n :=
  A.first ▸ old_in_all A n 0

theorem old_one_in_all (A : Arc) (n : ℕ) : oneT∈allKnots A n :=
  A.last ▸ old_in_all A n (Fin.last A.pieces)

def knotBook (A : Arc) (n : ℕ) : SortedKnots (allKnots A n) :=
  SortedKnots.make _ (old_zero_in_all A n) (old_one_in_all A n)

theorem x_constant_on_vertical {A : Arc} {i : Fin A.pieces} (h : ¬ Nonvertical A i)
    {t : UnitInterval} (ht : OnOld A i t) :
    (A.point t).1=(A.point (A.knot i.castSucc)).1 := by
  have he : (A.point (A.knot i.castSucc)).1=(A.point (A.knot i.succ)).1 := not_ne_iff.mp h
  rw [A.segment_affine i t ht.1 ht.2]
  simp only [affine,← he]
  ring

theorem x_injective_on_nonvertical {A : Arc} {i : Fin A.pieces} (h : Nonvertical A i)
    {t u : UnitInterval} (ht : OnOld A i t) (hu : OnOld A i u)
    (hx : (A.point t).1=(A.point u).1) : t=u := by
  rw [A.segment_affine i t ht.1 ht.2,A.segment_affine i u hu.1 hu.2] at hx
  let a := (A.point (A.knot i.castSucc)).1
  let b := (A.point (A.knot i.succ)).1
  let l := (A.knot i.castSucc:ℝ)
  let r := (A.knot i.succ:ℝ)
  let α := ((t:ℝ)-l)/(r-l)
  let β := ((u:ℝ)-l)/(r-l)
  have he : (α-β)*(b-a)=0 := by
    change (1-α)*a+α*b=(1-β)*a+β*b at hx
    linarith only [hx]
  have hh : α=β := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (Ne.symm h)))
  have hOld : (A.knot i.castSucc:ℝ)<(A.knot i.succ:ℝ) := A.ordered Fin.castSucc_lt_succ
  have hD : r-l≠0 := sub_ne_zero.mpr hOld.ne'
  change ((t:ℝ)-l)/(r-l)=((u:ℝ)-l)/(r-l) at hh
  have h' := (div_left_inj₀ hD).mp hh
  exact Subtype.ext (by linarith only [h'])

theorem cut_preimage_mem {A : Arc} {n : ℕ} {i : Fin A.pieces} {k : ℕ} (hk : k ≤ n)
    (hv : Nonvertical A i) {t : UnitInterval} (ht : OnOld A i t) (he : (A.point t).1=k) :
    t∈allKnots A n := by
  have H : CutAt A i k := ⟨hv,t,ht,he⟩
  have hEq : t=H.2.choose :=
    x_injective_on_nonvertical hv ht H.2.choose_spec.1 (he.trans H.2.choose_spec.2.symm)
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩⟩
  rw [oneCut,dite_eq_left H]
  exact Finset.mem_singleton.mpr hEq

theorem mem_new_cut {A : Arc} {n : ℕ} {t : UnitInterval} (h : t∈cutKnots A n) :
    ∃ k : ℕ, k ≤ n ∧ (A.point t).1=k := by
  obtain ⟨i,_,ht⟩ := Finset.mem_biUnion.mp h
  obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp ht
  by_cases H : CutAt A i k
  · rw [oneCut,dite_eq_left H] at h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),H.2.choose_spec.2⟩
  · rw [oneCut,dite_eq_right H] at h
    exact (Finset.notMem_empty t h).elim

private theorem affine_coefficient {a b x : ℝ} (h₀ : min a b<x) (h₁ : x<max a b) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (1-r)*a+r*b=x := by
  rcases lt_trichotomy a b with h|h|h
  · rw [min_eq_left h.le] at h₀
    rw [max_eq_right h.le] at h₁
    let r := (x-a)/(b-a)
    have hD : 0<b-a := sub_pos.mpr h
    refine ⟨r,div_pos (sub_pos.mpr h₀) hD,(div_lt_one hD).mpr (by linarith only [h₁]),?_⟩
    unfold r
    field_simp [hD.ne']
    ring
  · subst b
    rw [min_self] at h₀
    rw [max_self] at h₁
    exact (lt_asymm h₀ h₁).elim
  · rw [min_eq_right h.le] at h₀
    rw [max_eq_left h.le] at h₁
    let r := (a-x)/(a-b)
    have hD : 0<a-b := sub_pos.mpr h
    refine ⟨r,div_pos (sub_pos.mpr h₁) hD,(div_lt_one hD).mpr (by linarith only [h₀]),?_⟩
    unfold r
    field_simp [hD.ne']
    ring

private theorem coordinate_between {A : Arc} {i : Fin A.pieces} {u v : UnitInterval} (huv : u<v)
    (hu : A.knot i.castSucc ≤ u) (hv : v ≤ A.knot i.succ) {x : ℝ}
    (h₀ : min (A.point u).1 (A.point v).1<x) (h₁ : x<max (A.point u).1 (A.point v).1) :
    ∃ t : UnitInterval, u<t ∧ t<v ∧ (A.point t).1=x := by
  obtain ⟨r,hr,hr',he⟩ := affine_coefficient h₀ h₁
  let t : UnitInterval := ⟨(1-r)*(u:ℝ)+r*(v:ℝ),by
    obtain ⟨hu₀,hu₁⟩ := u.property
    obtain ⟨hv₀,hv₁⟩ := v.property
    have H₀ := mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr hu₁)
    have H₁ := mul_nonneg hr.le (sub_nonneg.mpr hv₁)
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) hu₀) (mul_nonneg hr.le hv₀),
      by linarith only [H₀,H₁]⟩⟩
  have hD : 0 < (v:ℝ)-(u:ℝ) := sub_pos.mpr (show (u:ℝ)<(v:ℝ) from huv)
  have hT₀ : u<t := by
    have H := mul_pos hr hD
    change (u:ℝ)<(1-r)*(u:ℝ)+r*(v:ℝ)
    linarith only [H]
  have hT₁ : t<v := by
    have H := mul_pos (sub_pos.mpr hr') hD
    change (1-r)*(u:ℝ)+r*(v:ℝ)<(v:ℝ)
    linarith only [H]
  have htr : ((t:ℝ)-(u:ℝ))/((v:ℝ)-(u:ℝ))=r := by
    change (((1-r)*(u:ℝ)+r*(v:ℝ))-(u:ℝ))/((v:ℝ)-(u:ℝ))=r
    field_simp [hD.ne']
    ring
  have H := A.affine_on_subinterval i hu hv huv hT₀.le hT₁.le
  rw [htr] at H
  exact ⟨t,hT₀,hT₁,(congrArg Prod.fst H).trans he⟩

private theorem same_slab {n : ℕ} (hn : 0<n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n) (avoid : ∀ k : ℕ, k ≤ n → a<k → k<b → False) :
    ∃ i : Fin n, (i.val:ℝ) ≤ a ∧ b ≤ i.val+1 := by
  obtain ⟨i,hi,hi'⟩ := index_slab hn ha (hab.trans hb)
  by_cases h : b ≤ (i.val:ℝ)+1
  · exact ⟨i,hi,h⟩
  · have hiN : i.val+1 ≤ n := i.isLt
    have hiN' : i.val+1<n := by
      by_contra! h
      have hh : (n:ℝ) ≤ (i.val:ℝ)+1 := by exact_mod_cast h
      exact ‹¬ b ≤ (i.val:ℝ)+1› (hb.trans hh)
    have H : ¬ a<((i.val:ℝ)+1) := by
      intro hh
      exact avoid (i.val+1) hiN (by exact_mod_cast hh) (by exact_mod_cast lt_of_not_ge h)
    let j : Fin n := ⟨i.val+1,hiN'⟩
    have hi2 : i.val+2 ≤ n := hiN'
    refine ⟨j,by change ((i.val+1:ℕ):ℝ) ≤ a; exact_mod_cast le_of_not_gt H,?_⟩
    by_contra! hj
    exact avoid (i.val+2) hi2
      (by have he := hi'; push_cast; linarith only [he])
      (by exact_mod_cast hj)

theorem each_refined_pair_in_slab (A : Arc) (n : ℕ) (hn : 0<n) (hw : WithinWindow n A)
    (j : Fin (knotBook A n).pieces) :
    ∃ i : Fin n,
      (i.val:ℝ) ≤ (A.point ((knotBook A n).knot j.castSucc)).1 ∧
      (A.point ((knotBook A n).knot j.castSucc)).1 ≤ i.val+1 ∧
      (i.val:ℝ) ≤ (A.point ((knotBook A n).knot j.succ)).1 ∧
      (A.point ((knotBook A n).knot j.succ)).1 ≤ i.val+1 := by
  let R := knotBook A n
  let a := R.knot j.castSucc
  let b := R.knot j.succ
  have hab : a<b := R.ordered Fin.castSucc_lt_succ
  obtain ⟨o,ho,ho'⟩ := A.of_sorted_inside_old R (old_in_all A n) j
  let x := (A.point a).1
  let y := (A.point b).1
  have h₀ : 0 ≤ min x y := le_min (hw a).1 (hw b).1
  have h₁ : max x y ≤ n := max_le (hw a).2 (hw b).2
  have avoid (k : ℕ) (hk : k ≤ n) (hl : min x y<k) (hh : (k:ℝ)<max x y) : False := by
    obtain ⟨t,ht,ht',hx⟩ := coordinate_between hab ho ho' hl hh
    have hT : OnOld A o t := ⟨ho.trans ht.le,ht'.le.trans ho'⟩
    have hv : Nonvertical A o := by
      by_contra hV
      have ha := x_constant_on_vertical hV (show OnOld A o a from ⟨ho,hab.le.trans ho'⟩)
      have hb := x_constant_on_vertical hV (show OnOld A o b from ⟨ho.trans hab.le,ho'⟩)
      have hxy : x=y := ha.trans hb.symm
      rw [hxy,min_self] at hl
      rw [hxy,max_self] at hh
      exact lt_asymm hl hh
    exact R.no_between j (cut_preimage_mem hk hv hT hx) ⟨ht,ht'⟩
  obtain ⟨i,ha,hb⟩ := same_slab hn h₀ (min_le_max) h₁ avoid
  exact ⟨i,ha.trans (min_le_left _ _),(le_max_left _ _).trans hb,
    ha.trans (min_le_right _ _),(le_max_right _ _).trans hb⟩

def arc (A : Arc) (n : ℕ) (hn : 0<n) (hw : WithinWindow n A) : Arc where
  pieces := (knotBook A n).pieces
  positive := (knotBook A n).positive
  knot := (knotBook A n).knot
  ordered := (knotBook A n).ordered
  first := (knotBook A n).first
  last := (knotBook A n).last
  point := fun t => reflect (chain n) (A.point t)
  continuous := (continuous_reflect (chain_continuous n)).comp A.continuous
  simple := fun t u he => A.simple t u (reflect_injective _ he)
  segment_affine := by
    intro j t ht ht'
    let R := knotBook A n
    let B := A.refine R (old_in_all A n)
    let a := R.knot j.castSucc
    let b := R.knot j.succ
    have hab : (a:ℝ)<b := R.ordered Fin.castSucc_lt_succ
    let s := ((t:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
    have h₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hab.le)
    have h₁ : s ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith only [show (t:ℝ) ≤ b from ht'])
    obtain ⟨i,hi0,hi1,hi2,hi3⟩ := each_refined_pair_in_slab A n hn hw j
    have he := B.segment_affine j t ht ht'
    change A.point t=affine s (A.point a) (A.point b) at he
    change reflect (chain n) (A.point t)=affine s (reflect (chain n) (A.point a)) (reflect (chain n) (A.point b))
    rw [he]
    exact reflect_single_slab i.isLt h₀ h₁ hi0 hi1 hi2 hi3

@[simp] theorem arc_point (A : Arc) (n : ℕ) (hn : 0<n) (hw : WithinWindow n A) (t : UnitInterval) :
    (arc A n hn hw).point t=reflect (chain n) (A.point t) := rfl

end
end Kuratowski.PL.Fold

