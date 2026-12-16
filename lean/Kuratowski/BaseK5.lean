import Kuratowski.SegmentCheck
import Mathlib.Tactic.NormNum

/-! The fourteen line segments of the explicit one-crossing K5 diagram.
The exact rational check is kernel-only, and the theorem lifts its
conclusion to arbitrary real parameters on the segments. -/
namespace Kuratowski.PL.BaseK5
open Kuratowski.PL
open Kuratowski.PL.Segment
noncomputable section

abbrev QPt := ℚ×ℚ

def table : List (QPt×QPt) :=
  [((-4,4),(4,4)),((-4,4),(4,-4)),((-4,4),(-4,-4)),((-4,4),(0,8)),
   ((4,4),(4,-4)),((4,4),(-4,-4)),((4,4),(0,8)),((4,-4),(-4,-4)),
   ((4,-4),(7,-4)),((7,-4),(7,7)),((7,7),(0,8)),((-4,-4),(-7,-4)),
   ((-7,-4),(-7,7)),((-7,7),(0,8))]

def segment (i : Fin 14) : QPt×QPt := table[i.val]!

def source (i : Fin 14) : Plane := ((segment i).1.1,(segment i).1.2)
def target (i : Fin 14) : Plane := ((segment i).2.1,(segment i).2.2)

private def subQ (a b : QPt) : QPt := (b.1-a.1,b.2-a.2)
private def detQ (a b : QPt) : ℚ := a.1*b.2-a.2*b.1

def δ (i j : Fin 14) : ℚ := detQ (subQ (segment i).1 (segment i).2)
  (subQ (segment j).1 (segment j).2)

def ξ (i j : Fin 14) : ℚ := detQ (subQ (segment i).1 (segment j).1)
  (subQ (segment j).1 (segment j).2)

def η (i j : Fin 14) : ℚ := detQ (subQ (segment i).1 (segment j).1)
  (subQ (segment i).1 (segment i).2)

def Closed (r : ℚ) : Prop := 0 ≤ r ∧ r ≤ 1
def End {A : Type*} [Zero A] [One A] (r : A) : Prop := r=0 ∨ r=1

def CollinearCases (i j : Fin 14) : Prop :=
  (i=7 ∧ j=8) ∨ (i=7 ∧ j=11) ∨ (i=8 ∧ j=11)

def Distinguished {A : Type*} [OfNat A 1] [OfNat A 2] [Div A]
    (i j : Fin 14) (r s : A) : Prop := i=1 ∧ j=5 ∧ r=1/2 ∧ s=1/2

def Check (i j : Fin 14) : Prop :=
  if δ i j=0 then ξ i j≠0 ∨ CollinearCases i j
  else let r := ξ i j/δ i j
       let s := η i j/δ i j
       (Closed r ∧ Closed s) → (End r ∧ End s) ∨ Distinguished i j r s

instance (r : ℚ) : Decidable (Closed r) := inferInstanceAs (Decidable (0 ≤ r ∧ r ≤ 1))
instance {A : Type*} [Zero A] [One A] [DecidableEq A] (r : A) : Decidable (End r) :=
  inferInstanceAs (Decidable (r=0 ∨ r=1))
instance (i j : Fin 14) : Decidable (CollinearCases i j) := by
  unfold CollinearCases
  infer_instance
instance (i j : Fin 14) (r s : ℚ) : Decidable (Distinguished i j r s) := by
  unfold Distinguished
  infer_instance
instance (i j : Fin 14) : Decidable (Check i j) := by
  unfold Check
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem finite_check : ∀ i j : Fin 14, i<j → Check i j := by decide +kernel

private theorem coe_denom (i j : Fin 14) :
    denom (source i) (target i) (source j) (target j) = (δ i j:ℝ) := by
  simp [denom,δ,detQ,subQ,source,target,det,displacement,Rat.cast_mul,Rat.cast_sub]

private theorem coe_numeratorLeft (i j : Fin 14) :
    numeratorLeft (source i) (source j) (target j) = (ξ i j:ℝ) := by
  simp [numeratorLeft,ξ,detQ,subQ,source,target,det,displacement,Rat.cast_mul,Rat.cast_sub]

private theorem coe_numeratorRight (i j : Fin 14) :
    numeratorRight (source i) (target i) (source j) = (η i j:ℝ) := by
  simp [numeratorRight,η,detQ,subQ,source,target,det,displacement,Rat.cast_mul,Rat.cast_sub]

/-- Every pair of the fourteen actual real segments either meets only
at its two endpoints or is the distinguished crossing pair. -/
theorem geometric_pair {i j : Fin 14} (hij : i<j) {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : affine r (source i) (target i)=affine s (source j) (target j)) :
    (End r ∧ End s) ∨ Distinguished i j r s := by
  have hc := finite_check i j hij
  have ⟨hl,hh⟩ := necessary h
  rw [coe_denom,coe_numeratorLeft] at hl
  rw [coe_denom,coe_numeratorRight] at hh
  by_cases hz : δ i j=0
  · simp only [Check,hz,ite_true] at hc
    rcases hc with h0|hc
    · have hL : ξ i j=0 := by exact_mod_cast (show (ξ i j:ℝ)=0 by simpa [hz] using hl)
      exact (h0 hL).elim
    · obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ := hc
      · have he := congrArg Prod.fst h
        norm_num [affine,source,target,segment,table] at he
        exact Or.inl ⟨Or.inl (by linarith only [he,hr,hs]),Or.inl (by linarith only [he,hr,hs])⟩
      · have he := congrArg Prod.fst h
        norm_num [affine,source,target,segment,table] at he
        exact Or.inl ⟨Or.inr (by linarith only [he,hr',hs]),Or.inl (by linarith only [he,hr',hs])⟩
      · have he := congrArg Prod.fst h
        norm_num [affine,source,target,segment,table] at he
        exact False.elim (by linarith only [he,hr,hs])
  · have hZ : (δ i j:ℝ)≠0 := by exact_mod_cast hz
    have hR : ((ξ i j/δ i j:ℚ):ℝ)=r := by rw [Rat.cast_div]; exact (div_eq_iff hZ).mpr hl
    have hS : ((η i j/δ i j:ℚ):ℝ)=s := by rw [Rat.cast_div]; exact (div_eq_iff hZ).mpr hh
    have hCr : Closed (ξ i j/δ i j) := by
      exact ⟨by exact_mod_cast (hR.symm ▸ hr : 0 ≤ ((ξ i j/δ i j:ℚ):ℝ)),
        by exact_mod_cast (hR.symm ▸ hr' : ((ξ i j/δ i j:ℚ):ℝ) ≤ 1)⟩
    have hCs : Closed (η i j/δ i j) := by
      exact ⟨by exact_mod_cast (hS.symm ▸ hs : 0 ≤ ((η i j/δ i j:ℚ):ℝ)),
        by exact_mod_cast (hS.symm ▸ hs' : ((η i j/δ i j:ℚ):ℝ) ≤ 1)⟩
    simp only [Check,hz,ite_false] at hc
    rcases hc ⟨hCr,hCs⟩ with ⟨hL,hRight⟩|⟨hI,hJ,hL,hRight⟩
    · left
      constructor
      · rcases hL with hL|hL
        · exact Or.inl (by rw [hL,Rat.cast_zero] at hR; exact hR.symm)
        · exact Or.inr (by rw [hL,Rat.cast_one] at hR; exact hR.symm)
      · rcases hRight with hRight|hRight
        · exact Or.inl (by rw [hRight,Rat.cast_zero] at hS; exact hS.symm)
        · exact Or.inr (by rw [hRight,Rat.cast_one] at hS; exact hS.symm)
    · right
      rw [hL,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hR
      rw [hRight,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hS
      exact ⟨hI,hJ,hR.symm,hS.symm⟩

theorem crossing_at_origin :
    affine (1/2) (source 1) (target 1)=(0,0) ∧
    affine (1/2) (source 5) (target 5)=(0,0) ∧
    denom (source 1) (target 1) (source 5) (target 5)≠0 := by
  norm_num [affine,source,target,segment,table,denom,det,displacement]

end
end Kuratowski.PL.BaseK5

