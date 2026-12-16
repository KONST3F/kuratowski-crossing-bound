import Kuratowski.FoldArc
import Kuratowski.FoldCells

/-! Transverse crossing preservation for the PL fold, at points whose
abscissa is not a slab breakpoint. This is an exact determinant
calculation on refined line segments, not a continuity argument. -/
namespace Kuratowski.PL.Fold
open Kuratowski.PL
open Kuratowski.PL.FoldCells
open Classical
noncomputable section

def OffBreak (n : ℕ) (p : Plane) : Prop :=
  ∀ k : ℕ, k ≤ n → p.1≠k

def scale (a : ℝ) (p : Plane) : Plane := (a*p.1,a*p.2)

def linearFold (i : ℕ) (p : Plane) : Plane := (p.1,2*(2*(i:ℝ)+1)*p.1-p.2)

theorem det_linearFold (i : ℕ) (a b : Plane) :
    det (linearFold i a) (linearFold i b) = -det a b := by
  unfold det linearFold
  dsimp only
  ring

theorem det_scale (r s : ℝ) (a b : Plane) :
    det (scale r a) (scale s b)=r*s*det a b := by
  unfold det scale
  dsimp only
  ring

theorem reflect_displacement {n i : ℕ} (h : i<n) {a b : Plane}
    (hal : (i:ℝ) ≤ a.1) (hah : a.1 ≤ i+1) (hbl : (i:ℝ) ≤ b.1) (hbh : b.1 ≤ i+1) :
    displacement (reflect (chain n) a) (reflect (chain n) b)=linearFold i (displacement a b) := by
  unfold displacement reflect linearFold
  dsimp only
  rw [chain_step_line h hal hah,chain_step_line h hbl hbh]
  unfold chainLine
  congr 1
  ring

private theorem refined_direction_scale (A : Arc) (i : Fin A.pieces) {a b : UnitInterval}
    (ha : OnOld A i a) (hb : OnOld A i b) :
    displacement (A.point a) (A.point b)=
      scale (((b:ℝ)-(a:ℝ))/((A.knot i.succ:ℝ)-(A.knot i.castSucc:ℝ))) (A.direction i) := by
  have H : (A.knot i.castSucc:ℝ)<(A.knot i.succ:ℝ) := A.ordered Fin.castSucc_lt_succ
  have hn := (sub_pos.mpr H).ne'
  rw [A.segment_affine i a ha.1 ha.2,A.segment_affine i b hb.1 hb.2]
  unfold Arc.direction scale displacement affine
  apply Prod.ext
  · dsimp only
    field_simp [hn]
    ring
  · dsimp only
    field_simp [hn]
    ring

private theorem old_open_no_old_knot {A : Arc} {i : Fin A.pieces} {t : UnitInterval}
    (ht0 : A.knot i.castSucc<t) (ht1 : t<A.knot i.succ) : t∉oldKnots A := by
  intro h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  have h0 := A.ordered.lt_iff_lt.mp ht0
  have h1 := A.ordered.lt_iff_lt.mp ht1
  change i.val<j.val at h0
  change j.val < i.val+1 at h1
  omega

private theorem unique_old_open {A : Arc} {i j : Fin A.pieces} {t : UnitInterval}
    (hi0 : A.knot i.castSucc<t) (hi1 : t<A.knot i.succ)
    (hj0 : A.knot j.castSucc<t) (hj1 : t<A.knot j.succ) : i=j := by
  rcases lt_trichotomy i j with hl|rfl|hl
  · have H : i.succ ≤ j.castSucc := hl
    exact (lt_asymm hi1 ((A.ordered.monotone H).trans_lt hj0)).elim
  · rfl
  · have H : j.succ ≤ i.castSucc := hl
    exact (lt_asymm hj1 ((A.ordered.monotone H).trans_lt hi0)).elim

private theorem unique_slab_offBreak {n : ℕ} {a b : Fin n} {p : Plane}
    (h : OffBreak n p) (ha : (a.val:ℝ) ≤ p.1 ∧ p.1 ≤ a.val+1)
    (hb : (b.val:ℝ) ≤ p.1 ∧ p.1 ≤ b.val+1) : a=b := by
  rcases lt_trichotomy a b with hl|rfl|hl
  · have hn : a.val+1 ≤ n := a.isLt
    have H : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast hl
    have he : p.1=(a.val:ℝ)+1 := le_antisymm ha.2 (H.trans hb.1)
    exact (h (a.val+1) hn (by exact_mod_cast he)).elim
  · rfl
  · have hn : b.val+1 ≤ n := b.isLt
    have H : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast hl
    have he : p.1=(b.val:ℝ)+1 := le_antisymm hb.2 (H.trans ha.1)
    exact (h (b.val+1) hn (by exact_mod_cast he)).elim

/-- At an old open-segment parameter away from every vertical cut, the
new parameter still belongs to one open segment. Its direction is the
old one multiplied by a positive refinement factor and then transformed
by the exact shear-reflection linear map of its slab. -/
theorem local_direction (A : Arc) (n : ℕ) (hn : 0<n) (hw : WithinWindow n A)
    {i : Fin A.pieces} {t : UnitInterval} (ht0 : A.knot i.castSucc<t) (ht1 : t<A.knot i.succ)
    (hBreak : OffBreak n (A.point t)) :
    ∃ (j : Fin (arc A n hn hw).pieces) (k : Fin n) (r : ℝ),
      (arc A n hn hw).knot j.castSucc<t ∧ t<(arc A n hn hw).knot j.succ ∧
      (k.val:ℝ) ≤ (A.point t).1 ∧ (A.point t).1 ≤ k.val+1 ∧ 0<r ∧
      (arc A n hn hw).direction j=linearFold k.val (scale r (A.direction i)) := by
  let B := arc A n hn hw
  let R := knotBook A n
  have htNot : t∉allKnots A n := by
    intro ht
    rcases Finset.mem_union.mp ht with h|h
    · exact old_open_no_old_knot ht0 ht1 h
    · obtain ⟨k,hk,hx⟩ := mem_new_cut h
      exact hBreak k hk hx
  obtain ⟨j,hj,hj'⟩ := B.knot_cover t
  have hL : B.knot j.castSucc<t := lt_of_le_of_ne hj (fun h => htNot (h ▸ R.listed j.castSucc))
  have hR : t<B.knot j.succ := lt_of_le_of_ne hj' (fun h => htNot (h.symm ▸ R.listed j.succ))
  obtain ⟨o,ho,ho'⟩ := A.of_sorted_inside_old R (old_in_all A n) j
  have ho0 : A.knot o.castSucc<t := ho.trans_lt hL
  have ho1 : t<A.knot o.succ := hR.trans_le ho'
  have he : o=i := unique_old_open ho0 ho1 ht0 ht1
  subst o
  let a := B.knot j.castSucc
  let b := B.knot j.succ
  have hab : a<b := B.ordered Fin.castSucc_lt_succ
  have ha : OnOld A i a := ⟨ho,hab.le.trans ho'⟩
  have hb : OnOld A i b := ⟨ho.trans hab.le,ho'⟩
  let r := ((b:ℝ)-(a:ℝ))/((A.knot i.succ:ℝ)-(A.knot i.castSucc:ℝ))
  have hOrg : (A.knot i.castSucc:ℝ)<(A.knot i.succ:ℝ) := A.ordered Fin.castSucc_lt_succ
  have hRef : (a:ℝ)<(b:ℝ) := hab
  have hr : 0<r := div_pos (sub_pos.mpr hRef) (sub_pos.mpr hOrg)
  obtain ⟨k,hKa,hKa',hKb,hKb'⟩ := each_refined_pair_in_slab A n hn hw j
  change (k.val:ℝ) ≤ (A.point a).1 at hKa
  change (A.point a).1 ≤ (k.val:ℝ)+1 at hKa'
  change (k.val:ℝ) ≤ (A.point b).1 at hKb
  change (A.point b).1 ≤ (k.val:ℝ)+1 at hKb'
  have hwithin₀ := A.affine_on_subinterval i ho ho' hab hj hj'
  let s := ((t:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
  have hwithin : A.point t=affine s (A.point a) (A.point b) := hwithin₀
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ t from hj)) (sub_nonneg.mpr hRef.le)
  have hs' : s ≤ 1 := (div_le_one (sub_pos.mpr hRef)).mpr (by linarith only [show (t:ℝ) ≤ b from hj'])
  refine ⟨j,k,r,hL,hR,?_,?_,hr,?_⟩
  · rw [hwithin]
    have H := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hKa)
    have H' := mul_nonneg hs (sub_nonneg.mpr hKb)
    change (k.val:ℝ) ≤ (1-s)*(A.point a).1+s*(A.point b).1
    linarith only [H,H']
  · rw [hwithin]
    have H := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hKa')
    have H' := mul_nonneg hs (sub_nonneg.mpr hKb')
    change (1-s)*(A.point a).1+s*(A.point b).1 ≤ (k.val:ℝ)+1
    linarith only [H,H']
  · change displacement (reflect (chain n) (A.point a)) (reflect (chain n) (A.point b))=_
    rw [reflect_displacement k.isLt hKa hKa' hKb hKb',refined_direction_scale A i ha hb]

def ProperBetween (A B : Arc) (x : Plane) : Prop :=
  ∃ (i : Fin A.pieces) (j : Fin B.pieces),
    A.onOpenSegment i x ∧ B.onOpenSegment j x ∧ det (A.direction i) (B.direction j)≠0

theorem proper_between_fold {A B : Arc} {n : ℕ} (hn : 0<n)
    (hA : WithinWindow n A) (hB : WithinWindow n B) {x : Plane} (hX : OffBreak n x)
    (h : ProperBetween A B x) :
    ProperBetween (arc A n hn hA) (arc B n hn hB) (reflect (chain n) x) := by
  obtain ⟨i,j,⟨t,t0,t1,ht⟩,⟨u,u0,u1,hu⟩,hd⟩ := h
  obtain ⟨i',k,r,h0,h1,hk,hk',hr,hdr⟩ := local_direction A n hn hA t0 t1 (ht.symm ▸ hX)
  obtain ⟨j',l,s,h2,h3,hl,hl',hs,hds⟩ := local_direction B n hn hB u0 u1 (hu.symm ▸ hX)
  rw [ht] at hk hk'
  rw [hu] at hl hl'
  have hKL : k=l := unique_slab_offBreak hX ⟨hk,hk'⟩ ⟨hl,hl'⟩
  subst l
  refine ⟨i',j',⟨t,h0,h1,congrArg (reflect (chain n)) ht⟩,
    ⟨u,h2,h3,congrArg (reflect (chain n)) hu⟩,?_⟩
  rw [hdr,hds,det_linearFold,det_scale]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_pos hr hs).ne' hd)

end
end Kuratowski.PL.Fold

