
import Kuratowski.PLDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Half-time concatenation of two polygonal arcs. The only possible
contact between the two pieces must be their specified shared port. -/
namespace Kuratowski.PL.Arc
open Classical
noncomputable section

def timeLeft (u : UnitInterval) : UnitInterval := ⟨u.val/2,by
  constructor <;> linarith [u.property.1,u.property.2]⟩

def timeRight (u : UnitInterval) : UnitInterval := ⟨(1+u.val)/2,by
  constructor <;> linarith [u.property.1,u.property.2]⟩

def untimeLeft (u : UnitInterval) : UnitInterval := ⟨min 1 (2*u.val),by
  refine ⟨le_min (by norm_num) (by linarith [u.property.1]),min_le_left _ _⟩⟩

def untimeRight (u : UnitInterval) : UnitInterval := ⟨max 0 (2*u.val-1),by
  refine ⟨le_max_left _ _,max_le (by norm_num) (by linarith [u.property.2])⟩⟩

theorem untimeLeft_val (u : UnitInterval) (h : u.val≤1/2) : (untimeLeft u).val=2*u.val := by
  change min 1 (2*u.val)=_
  rw [min_eq_right (by linarith only [h])]

theorem untimeRight_val (u : UnitInterval) (h : 1/2≤u.val) : (untimeRight u).val=2*u.val-1 := by
  change max 0 (2*u.val-1)=_
  rw [max_eq_right (by linarith only [h])]

theorem timeLeft_le_mid (u : UnitInterval) : (timeLeft u).val≤1/2 := by
  change u.val/2≤1/2
  linarith [u.property.2]

theorem timeRight_ge_mid (u : UnitInterval) : 1/2≤(timeRight u).val := by
  change 1/2≤(1+u.val)/2
  linarith [u.property.1]

theorem timeLeft_untime (u : UnitInterval) (h : u.val≤1/2) :
    timeLeft (untimeLeft u)=u := by
  apply Subtype.ext
  change (untimeLeft u).val/2=u.val
  rw [untimeLeft_val u h]
  ring

theorem timeRight_untime (u : UnitInterval) (h : 1/2≤u.val) :
    timeRight (untimeRight u)=u := by
  apply Subtype.ext
  change (1+(untimeRight u).val)/2=u.val
  rw [untimeRight_val u h]
  ring

theorem untimeLeft_time (u : UnitInterval) : untimeLeft (timeLeft u)=u := by
  apply Subtype.ext
  rw [untimeLeft_val _ (timeLeft_le_mid u)]
  change 2*(u.val/2)=u.val
  ring

theorem untimeRight_time (u : UnitInterval) : untimeRight (timeRight u)=u := by
  apply Subtype.ext
  rw [untimeRight_val _ (timeRight_ge_mid u)]
  change 2*((1+u.val)/2)-1=u.val
  ring

theorem timeLeft_zero : timeLeft zeroT=zeroT := by
  apply Subtype.ext
  change (0:ℝ)/2=0
  norm_num

theorem timeRight_one : timeRight oneT=oneT := by
  apply Subtype.ext
  change (1+(1:ℝ))/2=1
  norm_num

theorem time_mid_join : timeLeft oneT=timeRight zeroT := by
  apply Subtype.ext
  change (1:ℝ)/2=(1+0)/2
  ring

private theorem zero_ne_one : zeroT≠oneT := by
  intro h
  have q := congrArg Subtype.val h
  norm_num [zeroT,oneT] at q

def gluedPoint (A B : Arc) (t : UnitInterval) : Plane :=
  if t.val≤1/2 then A.point (untimeLeft t) else B.point (untimeRight t)

def OnlyJoin (A B : Arc) : Prop :=
  ∀ s t : UnitInterval, A.point s=B.point t → s=oneT ∧ t=zeroT

theorem onlyJoin_of_separation (A B : Arc) (cut : Plane→ℝ) (c : ℝ)
    (hj : A.point oneT=B.point zeroT) (hJ : cut (A.point oneT)=c)
    (hA : ∀ t, t≠oneT → cut (A.point t)<c)
    (hB : ∀ t, t≠zeroT → c<cut (B.point t)) : A.OnlyJoin B := by
  intro s t h
  have he := congrArg cut h
  have hB0 : cut (B.point zeroT)=c := (congrArg cut hj).symm.trans hJ
  by_cases hs : s=oneT
  · subst s
    by_cases ht : t=zeroT
    · exact ⟨rfl,ht⟩
    · exact False.elim ((ne_of_lt (hB t ht)) (hJ.symm.trans he))
  · by_cases ht : t=zeroT
    · subst t
      exact False.elim ((ne_of_lt (hA s hs)) (he.trans hB0))
    · exact False.elim ((ne_of_lt ((hA s hs).trans (hB t ht))) he)

theorem gluedPoint_left (A B : Arc) {t : UnitInterval} (ht : t.val≤1/2) :
    gluedPoint A B t=A.point (untimeLeft t) := by simp only [gluedPoint,ite_eq_left ht]

theorem gluedPoint_right (A B : Arc) (hj : A.point oneT=B.point zeroT)
    {t : UnitInterval} (ht : 1/2≤t.val) :
    gluedPoint A B t=B.point (untimeRight t) := by
  by_cases hv : t.val≤1/2
  · have he := le_antisymm hv ht
    have hl : untimeLeft t=oneT := Subtype.ext (by
      rw [untimeLeft_val t hv,he]
      norm_num [oneT])
    have hr : untimeRight t=zeroT := Subtype.ext (by
      rw [untimeRight_val t ht,he]
      norm_num [zeroT])
    rw [gluedPoint_left A B hv,hl,hr,hj]
  · simp only [gluedPoint,ite_eq_right hv]

theorem gluedPoint_at_left (A B : Arc) (u : UnitInterval) :
    gluedPoint A B (timeLeft u)=A.point u := by
  rw [gluedPoint_left A B (timeLeft_le_mid u),untimeLeft_time]

theorem gluedPoint_at_right (A B : Arc) (hj : A.point oneT=B.point zeroT) (u : UnitInterval) :
    gluedPoint A B (timeRight u)=B.point u := by
  rw [gluedPoint_right A B hj (timeRight_ge_mid u),untimeRight_time]

theorem continuous_untimeLeft : Continuous untimeLeft := by
  have h : Continuous (fun t : UnitInterval => min (1:ℝ) (2*t.val)) :=
     continuous_const.min (continuous_const.mul continuous_subtype_val)
  exact h.subtype_mk _

theorem continuous_untimeRight : Continuous untimeRight := by
  have h : Continuous (fun t : UnitInterval => max (0:ℝ) (2*t.val-1)) :=
     continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  exact h.subtype_mk _

theorem gluedPoint_continuous (A B : Arc) (hj : A.point oneT=B.point zeroT) :
    Continuous (gluedPoint A B) := by
  apply Continuous.if_le (A.continuous.comp continuous_untimeLeft)
    (B.continuous.comp continuous_untimeRight) continuous_subtype_val continuous_const
  intro t h
  have ht : t.val=1/2 := h
  have hL : untimeLeft t=oneT := Subtype.ext (by
    rw [untimeLeft_val t ht.le,ht]; norm_num [oneT])
  have hR : untimeRight t=zeroT := Subtype.ext (by
    rw [untimeRight_val t ht.ge,ht]; norm_num [zeroT])
  change A.point (untimeLeft t)=B.point (untimeRight t)
  rw [hL,hR,hj]

private theorem left_point_injective (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) : Function.Injective A.point := by
  intro s t h
  rcases A.simple s t h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact (zero_ne_one ((hOnly zeroT zeroT (h.trans hj)).1)).elim
  · exact (zero_ne_one ((hOnly zeroT zeroT (h.symm.trans hj)).1)).elim

private theorem right_point_injective (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) : Function.Injective B.point := by
  intro s t h
  rcases B.simple s t h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact (zero_ne_one ((hOnly oneT oneT (hj.trans h)).2).symm).elim
  · exact (zero_ne_one ((hOnly oneT oneT (hj.trans h.symm)).2).symm).elim

theorem gluedPoint_injective (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) : Function.Injective (gluedPoint A B) := by
  intro t u he
  by_cases ht : t.val≤1/2 <;> by_cases hu : u.val≤1/2
  · rw [gluedPoint_left A B ht,gluedPoint_left A B hu] at he
    have hh := congrArg timeLeft (left_point_injective A B hj hOnly he)
    rwa [timeLeft_untime t ht,timeLeft_untime u hu] at hh
  · have hu' := le_of_lt (lt_of_not_ge hu)
    rw [gluedPoint_left A B ht,gluedPoint_right A B hj hu'] at he
    obtain ⟨hL,hR⟩ := hOnly _ _ he
    exact (timeLeft_untime t ht).symm.trans
      ((congrArg timeLeft hL).trans (time_mid_join.trans
        ((congrArg timeRight hR).symm.trans (timeRight_untime u hu'))))
  · have ht' := le_of_lt (lt_of_not_ge ht)
    rw [gluedPoint_right A B hj ht',gluedPoint_left A B hu] at he
    obtain ⟨hL,hR⟩ := hOnly _ _ he.symm
    exact ((timeLeft_untime u hu).symm.trans
      ((congrArg timeLeft hL).trans (time_mid_join.trans
        ((congrArg timeRight hR).symm.trans (timeRight_untime t ht'))))).symm
  · have ht' := le_of_lt (lt_of_not_ge ht)
    have hu' := le_of_lt (lt_of_not_ge hu)
    rw [gluedPoint_right A B hj ht',gluedPoint_right A B hj hu'] at he
    have hh := congrArg timeRight (right_point_injective A B hj hOnly he)
    rwa [timeRight_untime t ht',timeRight_untime u hu'] at hh


abbrev combinedPieces (A B : Arc) := A.pieces+B.pieces

def knotLeftIndex (A B : Arc) (i : Fin (A.pieces+1)) : Fin (combinedPieces A B+1) :=
  ⟨i.val,by have hi := i.isLt; unfold combinedPieces; omega⟩

def knotRightIndex (A B : Arc) (i : Fin (B.pieces+1)) : Fin (combinedPieces A B+1) :=
  ⟨A.pieces+i.val,by have hi := i.isLt; unfold combinedPieces; omega⟩

def pieceLeftIndex (A B : Arc) (i : Fin A.pieces) : Fin (combinedPieces A B) :=
  ⟨i.val,by have hi := i.isLt; unfold combinedPieces; omega⟩

def pieceRightIndex (A B : Arc) (i : Fin B.pieces) : Fin (combinedPieces A B) :=
  ⟨A.pieces+i.val,by have hi := i.isLt; unfold combinedPieces; omega⟩

def gluedKnot (A B : Arc) (i : Fin (combinedPieces A B+1)) : UnitInterval :=
  if h : i.val≤A.pieces then timeLeft (A.knot ⟨i.val,by omega⟩)
  else timeRight (B.knot ⟨i.val-A.pieces,by have hi := i.isLt; unfold combinedPieces at hi; omega⟩)

theorem gluedKnot_left (A B : Arc) (i : Fin (A.pieces+1)) :
    gluedKnot A B (knotLeftIndex A B i)=timeLeft (A.knot i) := by
  have hi := i.isLt
  have h : (knotLeftIndex A B i).val≤A.pieces := by
    change i.val≤A.pieces
    omega
  rw [gluedKnot,dite_eq_left h]
  rfl

theorem gluedKnot_right (A B : Arc) (i : Fin (B.pieces+1)) :
    gluedKnot A B (knotRightIndex A B i)=timeRight (B.knot i) := by
  by_cases hi : i.val=0
  · have h : i=0 := Fin.ext hi
    subst i
    have hh : knotRightIndex A B (0:Fin (B.pieces+1))=
        knotLeftIndex A B (Fin.last A.pieces) := Fin.ext (by
      change A.pieces+0=A.pieces
      omega)
    rw [hh,gluedKnot_left,A.last,B.first,time_mid_join]
  · have h : ¬ (knotRightIndex A B i).val≤A.pieces := by
      change ¬ A.pieces+i.val≤A.pieces
      omega
    rw [gluedKnot,dite_eq_right h]
    congr 2
    exact Fin.ext (by change A.pieces+i.val-A.pieces=i.val; omega)

theorem gluedKnot_leftAt (A B : Arc) (i : Fin (combinedPieces A B+1)) (h : i.val≤A.pieces) :
    gluedKnot A B i=timeLeft (A.knot ⟨i.val,by omega⟩) := by
  rw [gluedKnot,dite_eq_left h]

theorem gluedKnot_rightAt (A B : Arc) (i : Fin (combinedPieces A B+1)) (h : A.pieces ≤ i.val) :
    gluedKnot A B i=timeRight (B.knot ⟨i.val-A.pieces,
      by have hi := i.isLt; unfold combinedPieces at hi; omega⟩) := by
  let j : Fin (B.pieces+1) := ⟨i.val-A.pieces,by have hi := i.isLt; unfold combinedPieces at hi; omega⟩
  have hI : i= knotRightIndex A B j := Fin.ext (by
    change i.val=A.pieces+(i.val-A.pieces)
    omega)
  calc
    _ = gluedKnot A B (knotRightIndex A B j) := congrArg (gluedKnot A B) hI
    _ = _ := gluedKnot_right A B j

theorem gluedKnot_ordered (A B : Arc) : StrictMono (gluedKnot A B) := by
  intro i j hij
  have hij' : i.val<j.val := hij
  by_cases hi : i.val≤A.pieces <;> by_cases hh : j.val≤A.pieces
  · rw [gluedKnot_leftAt A B i hi,gluedKnot_leftAt A B j hh]
    have h := A.ordered (show (⟨i.val,by omega⟩ : Fin (A.pieces+1)) < ⟨j.val,by omega⟩ from hij')
    change (A.knot _).val/2 < (A.knot _).val/2
    exact div_lt_div_of_pos_right h (by norm_num)
  · have hJ : A.pieces ≤ j.val := (lt_of_not_ge hh).le
    rw [gluedKnot_leftAt A B i hi,gluedKnot_rightAt A B j hJ]
    have hj0 : (0 : Fin (B.pieces+1)) < ⟨j.val-A.pieces,
        by have hj:=j.isLt; unfold combinedPieces at hj; omega⟩ := by
      change 0<j.val-A.pieces
      omega
    have hpos := B.ordered hj0
    rw [B.first] at hpos
    have hv := timeLeft_le_mid (A.knot ⟨i.val,by omega⟩)
    have hpos' : 0 < (B.knot ⟨j.val-A.pieces,by have hj:=j.isLt; unfold combinedPieces at hj; omega⟩).val := hpos
    change (timeLeft _).val < (1+ (B.knot _).val)/2
    linarith only [hv,hpos']
  · omega
  · have hI : A.pieces ≤ i.val := (lt_of_not_ge hi).le
    have hJ : A.pieces ≤ j.val := (lt_of_not_ge hh).le
    rw [gluedKnot_rightAt A B i hI,gluedKnot_rightAt A B j hJ]
    have h : (⟨i.val-A.pieces,by have hi:=i.isLt; unfold combinedPieces at hi; omega⟩ : Fin (B.pieces+1))
        < ⟨j.val-A.pieces,by have hj:=j.isLt; unfold combinedPieces at hj; omega⟩ := by
      change i.val-A.pieces<j.val-A.pieces
      omega
    have h' := B.ordered h
    change _ / (2:ℝ) < _ / (2:ℝ)
    apply div_lt_div_of_pos_right _ (by norm_num)
    have h'' : (B.knot _).val < (B.knot _).val := h'
    linarith only [h'']

theorem gluedKnot_first (A B : Arc) : gluedKnot A B 0=zeroT := by
  rw [show (0:Fin (combinedPieces A B+1))=knotLeftIndex A B 0 from Fin.ext rfl,gluedKnot_left,A.first,timeLeft_zero]

theorem gluedKnot_last (A B : Arc) :
    gluedKnot A B (Fin.last (combinedPieces A B))=oneT := by
  rw [show Fin.last (combinedPieces A B)=knotRightIndex A B (Fin.last B.pieces) from Fin.ext rfl,
    gluedKnot_right,B.last,timeRight_one]

theorem leftKnot_cast (A B : Arc) (i : Fin A.pieces) :
    (pieceLeftIndex A B i).castSucc = knotLeftIndex A B i.castSucc := Fin.ext rfl

theorem leftKnot_succ (A B : Arc) (i : Fin A.pieces) :
    (pieceLeftIndex A B i).succ = knotLeftIndex A B i.succ := Fin.ext rfl

theorem rightKnot_cast (A B : Arc) (i : Fin B.pieces) :
    (pieceRightIndex A B i).castSucc = knotRightIndex A B i.castSucc := Fin.ext rfl

theorem rightKnot_succ (A B : Arc) (i : Fin B.pieces) :
    (pieceRightIndex A B i).succ = knotRightIndex A B i.succ := Fin.ext rfl

theorem all_pieces_left_or_right (A B : Arc) (i : Fin (combinedPieces A B)) :
    (∃ j : Fin A.pieces, i=pieceLeftIndex A B j) ∨ (∃ j : Fin B.pieces, i=pieceRightIndex A B j) := by
  by_cases h : i.val<A.pieces
  · exact Or.inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  · refine Or.inr ⟨⟨i.val-A.pieces,by have hi := i.isLt; unfold combinedPieces at hi; omega⟩,
      Fin.ext ?_⟩
    change i.val=A.pieces+(i.val-A.pieces)
    omega


private theorem left_affine_ratio (a b t : ℝ) (ab : a<b) :
    (t-a/2)/(b/2-a/2)=(2*t-a)/(b-a) := by
  have hh : b/2-a/2≠0 := by linarith
  have hb : b-a≠0 := by linarith
  field_simp [hh,hb]

private theorem right_affine_ratio (a b t : ℝ) (ab : a<b) :
    (t-(1+a)/2)/((1+b)/2-(1+a)/2)=(2*t-1-a)/(b-a) := by
  have hh : (1+b)/2-(1+a)/2≠0 := by linarith
  have hb : b-a≠0 := by linarith
  field_simp [hh,hb]
  ring

private theorem glued_left_affine (A B : Arc) (i : Fin A.pieces) (t : UnitInterval)
    (hl : timeLeft (A.knot i.castSucc) ≤ t) (hr : t ≤ timeLeft (A.knot i.succ)) :
    gluedPoint A B t =
      affine ((t.val-(timeLeft (A.knot i.castSucc)).val) /
        ((timeLeft (A.knot i.succ)).val-(timeLeft (A.knot i.castSucc)).val))
        (gluedPoint A B (timeLeft (A.knot i.castSucc)))
        (gluedPoint A B (timeLeft (A.knot i.succ))) := by
  have hv : t.val ≤ (timeLeft (A.knot i.succ)).val := hr
  have ht := hv.trans (timeLeft_le_mid (A.knot i.succ))
  have hl' : A.knot i.castSucc ≤ untimeLeft t := by
    change (A.knot i.castSucc).val ≤ (untimeLeft t).val
    rw [untimeLeft_val t ht]
    change (A.knot i.castSucc).val/2 ≤ t.val at hl
    linarith only [hl]
  have hr' : untimeLeft t ≤ A.knot i.succ := by
    change (untimeLeft t).val ≤ (A.knot i.succ).val
    rw [untimeLeft_val t ht]
    change t.val ≤ (A.knot i.succ).val/2 at hr
    linarith only [hr]
  rw [gluedPoint_left A B ht,gluedPoint_at_left,gluedPoint_at_left]
  rw [A.segment_affine i (untimeLeft t) hl' hr',untimeLeft_val t ht]
  have hOrder : (A.knot i.castSucc).val < (A.knot i.succ).val := A.ordered Fin.castSucc_lt_succ
  change affine ((2*t.val-(A.knot i.castSucc).val) /
       ((A.knot i.succ).val-(A.knot i.castSucc).val)) _ _ =
    affine ((t.val-(A.knot i.castSucc).val/2) /
       ((A.knot i.succ).val/2-(A.knot i.castSucc).val/2)) _ _
  rw [left_affine_ratio _ _ _ hOrder]

private theorem glued_right_affine (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (i : Fin B.pieces) (t : UnitInterval)
    (hl : timeRight (B.knot i.castSucc) ≤ t) (hr : t ≤ timeRight (B.knot i.succ)) :
    gluedPoint A B t =
      affine ((t.val-(timeRight (B.knot i.castSucc)).val) /
        ((timeRight (B.knot i.succ)).val-(timeRight (B.knot i.castSucc)).val))
        (gluedPoint A B (timeRight (B.knot i.castSucc)))
        (gluedPoint A B (timeRight (B.knot i.succ))) := by
  have ht := (timeRight_ge_mid (B.knot i.castSucc)).trans hl
  have hl' : B.knot i.castSucc ≤ untimeRight t := by
    change (B.knot i.castSucc).val ≤ (untimeRight t).val
    rw [untimeRight_val t ht]
    change (1+(B.knot i.castSucc).val)/2 ≤ t.val at hl
    linarith only [hl]
  have hr' : untimeRight t ≤ B.knot i.succ := by
    change (untimeRight t).val ≤ (B.knot i.succ).val
    rw [untimeRight_val t ht]
    change t.val ≤ (1+(B.knot i.succ).val)/2 at hr
    linarith only [hr]
  rw [gluedPoint_right A B hj ht,gluedPoint_at_right A B hj,gluedPoint_at_right A B hj]
  rw [B.segment_affine i (untimeRight t) hl' hr',untimeRight_val t ht]
  have hOrder : (B.knot i.castSucc).val < (B.knot i.succ).val := B.ordered Fin.castSucc_lt_succ
  change affine ((2*t.val-1-(B.knot i.castSucc).val) /
       ((B.knot i.succ).val-(B.knot i.castSucc).val)) _ _ =
    affine ((t.val-(1+(B.knot i.castSucc).val)/2) /
       ((1+(B.knot i.succ).val)/2-(1+(B.knot i.castSucc).val)/2)) _ _
  rw [right_affine_ratio _ _ _ hOrder]

theorem gluedSegment_affine (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (i : Fin (combinedPieces A B)) (t : UnitInterval)
    (hl : gluedKnot A B i.castSucc≤t) (hr : t≤gluedKnot A B i.succ) :
    gluedPoint A B t =
      affine ((t.val-(gluedKnot A B i.castSucc).val) /
        ((gluedKnot A B i.succ).val-(gluedKnot A B i.castSucc).val))
        (gluedPoint A B (gluedKnot A B i.castSucc))
        (gluedPoint A B (gluedKnot A B i.succ)) := by
  rcases all_pieces_left_or_right A B i with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [leftKnot_cast,leftKnot_succ,gluedKnot_left] at hl hr ⊢
    exact glued_left_affine A B j t hl hr
  · simp only [rightKnot_cast,rightKnot_succ,gluedKnot_right] at hl hr ⊢
    exact glued_right_affine A B hj j t hl hr

/-- Concatenation at a common port, provided no other pair of points
of the two component arcs meet. Strict half-plane separation is one
explicit criterion for this premise. -/
def concatSeparated (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) : Arc where
  pieces := combinedPieces A B
  positive := by have hp:=A.positive; unfold combinedPieces; omega
  knot := gluedKnot A B
  ordered := gluedKnot_ordered A B
  first := gluedKnot_first A B
  last := gluedKnot_last A B
  point := gluedPoint A B
  continuous := gluedPoint_continuous A B hj
  segment_affine := gluedSegment_affine A B hj
  simple := fun _ _ h => Or.inl (gluedPoint_injective A B hj hOnly h)

def concatHalfPlanes (A B : Arc) (cut : Plane→ℝ) (c : ℝ)
    (hj : A.point oneT=B.point zeroT) (hJ : cut (A.point oneT)=c)
    (hA : ∀ t, t≠oneT → cut (A.point t)<c)
    (hB : ∀ t, t≠zeroT → c<cut (B.point t)) : Arc :=
  concatSeparated A B hj (onlyJoin_of_separation A B cut c hj hJ hA hB)


@[simp] theorem concatSeparated_first (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) :
    (concatSeparated A B hj hOnly).point zeroT=A.point zeroT := by
  change gluedPoint A B zeroT = A.point zeroT
  exact (congrArg (gluedPoint A B) timeLeft_zero).symm.trans (gluedPoint_at_left A B zeroT)

@[simp] theorem concatSeparated_last (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) :
    (concatSeparated A B hj hOnly).point oneT=B.point oneT := by
  change gluedPoint A B oneT = B.point oneT
  exact (congrArg (gluedPoint A B) timeRight_one).symm.trans (gluedPoint_at_right A B hj oneT)

theorem concatSeparated_trace (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (X : Plane) :
    (∃ t, (concatSeparated A B hj hOnly).point t=X) ↔
      (∃ s, A.point s=X) ∨ ∃ u, B.point u=X := by
  constructor
  · rintro ⟨t,h⟩
    change gluedPoint A B t=X at h
    by_cases ht : t.val≤1/2
    · exact Or.inl ⟨untimeLeft t,(gluedPoint_left A B ht).symm.trans h⟩
    · exact Or.inr ⟨untimeRight t,(gluedPoint_right A B hj (le_of_lt (lt_of_not_ge ht))).symm.trans h⟩
  · rintro (⟨t,h⟩|⟨t,h⟩)
    · exact ⟨timeLeft t,(gluedPoint_at_left A B t).trans h⟩
    · exact ⟨timeRight t,(gluedPoint_at_right A B hj t).trans h⟩

theorem concatSeparated_interior (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (X : Plane) :
    (concatSeparated A B hj hOnly).interiorContains X ↔
      A.interiorContains X ∨ X=A.point oneT ∨ B.interiorContains X := by
  constructor
  · rintro ⟨t,ht,ht',he⟩
    change (0:ℝ)<t.val at ht
    change t.val<1 at ht'
    change gluedPoint A B t=X at he
    rcases lt_trichotomy t.val (1/2:ℝ) with h|h|h
    · refine Or.inl ⟨untimeLeft t,?_,?_,(gluedPoint_left A B h.le).symm.trans he⟩
      · change 0<(untimeLeft t).val
        rw [untimeLeft_val t h.le]
        linarith only [ht]
      · change (untimeLeft t).val<1
        rw [untimeLeft_val t h.le]
        linarith only [h]
    · have hEq : t=timeLeft oneT := Subtype.ext h
      rw [hEq,gluedPoint_at_left] at he
      exact Or.inr (Or.inl he.symm)
    · refine Or.inr (Or.inr ⟨untimeRight t,?_,?_,(gluedPoint_right A B hj h.le).symm.trans he⟩)
      · change 0<(untimeRight t).val
        rw [untimeRight_val t h.le]
        linarith only [h]
      · change (untimeRight t).val<1
        rw [untimeRight_val t h.le]
        linarith only [ht']
  · rintro (⟨t,ht,ht',he⟩|rfl|⟨t,ht,ht',he⟩)
    · have h : (0:ℝ)<t.val := ht
      have h' : t.val<1 := ht'
      exact ⟨timeLeft t,by change 0<t.val/2; linarith,
        by change t.val/2<1; linarith,(gluedPoint_at_left A B t).trans he⟩
    · exact ⟨timeLeft oneT,by change (0:ℝ)<1/2; norm_num,
        by change (1/2:ℝ)<1; norm_num,gluedPoint_at_left A B oneT⟩
    · have h : (0:ℝ)<t.val := ht
      have h' : t.val<1 := ht'
      exact ⟨timeRight t,by change 0<(1+t.val)/2; linarith,
        by change (1+t.val)/2<1; linarith,(gluedPoint_at_right A B hj t).trans he⟩

theorem concatSeparated_left_open (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (i : Fin A.pieces) (X : Plane) :
    (concatSeparated A B hj hOnly).onOpenSegment (pieceLeftIndex A B i) X ↔
      A.onOpenSegment i X := by
  change (∃ t : UnitInterval, gluedKnot A B (pieceLeftIndex A B i).castSucc<t ∧
    t<gluedKnot A B (pieceLeftIndex A B i).succ ∧ gluedPoint A B t=X) ↔ _
  simp only [leftKnot_cast,leftKnot_succ,gluedKnot_left]
  constructor
  · rintro ⟨t,hl,hr,he⟩
    change (timeLeft (A.knot i.castSucc)).val<t.val at hl
    change t.val<(timeLeft (A.knot i.succ)).val at hr
    have ht := hr.le.trans (timeLeft_le_mid (A.knot i.succ))
    refine ⟨untimeLeft t,?_,?_,(gluedPoint_left A B ht).symm.trans he⟩
    · change (A.knot i.castSucc).val<(untimeLeft t).val
      rw [untimeLeft_val t ht]
      change (A.knot i.castSucc).val/2<t.val at hl
      linarith only [hl]
    · change (untimeLeft t).val<(A.knot i.succ).val
      rw [untimeLeft_val t ht]
      change t.val<(A.knot i.succ).val/2 at hr
      linarith only [hr]
  · rintro ⟨t,hl,hr,he⟩
    have hl' : (A.knot i.castSucc).val<t.val := hl
    have hr' : t.val<(A.knot i.succ).val := hr
    exact ⟨timeLeft t,by change (A.knot i.castSucc).val/2<t.val/2; linarith,
      by change t.val/2<(A.knot i.succ).val/2; linarith,(gluedPoint_at_left A B t).trans he⟩

theorem concatSeparated_right_open (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (i : Fin B.pieces) (X : Plane) :
    (concatSeparated A B hj hOnly).onOpenSegment (pieceRightIndex A B i) X ↔
      B.onOpenSegment i X := by
  change (∃ t : UnitInterval, gluedKnot A B (pieceRightIndex A B i).castSucc<t ∧
    t<gluedKnot A B (pieceRightIndex A B i).succ ∧ gluedPoint A B t=X) ↔ _
  simp only [rightKnot_cast,rightKnot_succ,gluedKnot_right]
  constructor
  · rintro ⟨t,hl,hr,he⟩
    change (timeRight (B.knot i.castSucc)).val<t.val at hl
    change t.val<(timeRight (B.knot i.succ)).val at hr
    have ht := (timeRight_ge_mid (B.knot i.castSucc)).trans hl.le
    refine ⟨untimeRight t,?_,?_,(gluedPoint_right A B hj ht).symm.trans he⟩
    · change (B.knot i.castSucc).val<(untimeRight t).val
      rw [untimeRight_val t ht]
      change (1+(B.knot i.castSucc).val)/2<t.val at hl
      linarith only [hl]
    · change (untimeRight t).val<(B.knot i.succ).val
      rw [untimeRight_val t ht]
      change t.val<(1+(B.knot i.succ).val)/2 at hr
      linarith only [hr]
  · rintro ⟨t,hl,hr,he⟩
    have hl' : (B.knot i.castSucc).val<t.val := hl
    have hr' : t.val<(B.knot i.succ).val := hr
    exact ⟨timeRight t,by change (1+(B.knot i.castSucc).val)/2<(1+t.val)/2; linarith,
      by change (1+t.val)/2<(1+(B.knot i.succ).val)/2; linarith,(gluedPoint_at_right A B hj t).trans he⟩

theorem concatSeparated_left_direction (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (i : Fin A.pieces) :
    (concatSeparated A B hj hOnly).direction (pieceLeftIndex A B i)=A.direction i := by
  change displacement (gluedPoint A B (gluedKnot A B (pieceLeftIndex A B i).castSucc))
    (gluedPoint A B (gluedKnot A B (pieceLeftIndex A B i).succ))=_
  rw [leftKnot_cast,leftKnot_succ,gluedKnot_left,gluedKnot_left,gluedPoint_at_left,gluedPoint_at_left]
  rfl

theorem concatSeparated_right_direction (A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (i : Fin B.pieces) :
    (concatSeparated A B hj hOnly).direction (pieceRightIndex A B i)=B.direction i := by
  change displacement (gluedPoint A B (gluedKnot A B (pieceRightIndex A B i).castSucc))
    (gluedPoint A B (gluedKnot A B (pieceRightIndex A B i).succ))=_
  rw [rightKnot_cast,rightKnot_succ,gluedKnot_right,gluedKnot_right,
      gluedPoint_at_right A B hj,gluedPoint_at_right A B hj]
  rfl


/-- Local proper-event predicate used by `CurveSystem.Proper` when the two
arcs come from named graph edges. -/
def ProperBetween (A D : Arc) (X : Plane) : Prop :=
  ∃ (i : Fin A.pieces) (j : Fin D.pieces),
    A.onOpenSegment i X ∧ D.onOpenSegment j X ∧ det (A.direction i) (D.direction j)≠0

theorem properBetween_swap (A D : Arc) (X : Plane) : A.ProperBetween D X ↔ D.ProperBetween A X := by
  have oneWay (P Q : Arc) : P.ProperBetween Q X → Q.ProperBetween P X := by
    rintro ⟨i,j,hP,hQ,hd⟩
    refine ⟨j,i,hQ,hP,?_⟩
    have hh : det (P.direction i) (Q.direction j) = -det (Q.direction j) (P.direction i) := by
      unfold det
      ring
    rw [hh,neg_ne_zero] at hd
    exact hd
  exact ⟨oneWay A D,oneWay D A⟩

theorem concatSeparated_properBetween (A B D : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (X : Plane) :
    (concatSeparated A B hj hOnly).ProperBetween D X ↔ A.ProperBetween D X ∨ B.ProperBetween D X := by
  constructor
  · rintro ⟨i,j,hC,hD,hd⟩
    change Fin (combinedPieces A B) at i
    rcases all_pieces_left_or_right A B i with ⟨k,rfl⟩|⟨k,rfl⟩
    · have hA := (concatSeparated_left_open A B hj hOnly k X).mp hC
      rw [concatSeparated_left_direction] at hd
      exact Or.inl ⟨k,j,hA,hD,hd⟩
    · have hB := (concatSeparated_right_open A B hj hOnly k X).mp hC
      rw [concatSeparated_right_direction] at hd
      exact Or.inr ⟨k,j,hB,hD,hd⟩
  · rintro (⟨i,j,hA,hD,hd⟩|⟨i,j,hB,hD,hd⟩)
    · exact ⟨pieceLeftIndex A B i,j,(concatSeparated_left_open A B hj hOnly i X).mpr hA,hD,
        by rwa [concatSeparated_left_direction]⟩
    · exact ⟨pieceRightIndex A B i,j,(concatSeparated_right_open A B hj hOnly i X).mpr hB,hD,
        by rwa [concatSeparated_right_direction]⟩

theorem properBetween_concatSeparated (D A B : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (X : Plane) :
    D.ProperBetween (concatSeparated A B hj hOnly) X ↔ D.ProperBetween A X ∨ D.ProperBetween B X := by
  rw [properBetween_swap D (concatSeparated A B hj hOnly) X,concatSeparated_properBetween,
    properBetween_swap A D X,properBetween_swap B D X]

theorem onOpenPiece_isInterior (P : Arc) (i : Fin P.pieces) (X : Plane)
    (h : P.onOpenSegment i X) : P.interiorContains X := by
  obtain ⟨t,ht,hu,he⟩ := h
  have hlo : zeroT≤P.knot i.castSucc := (P.knot i.castSucc).property.1
  have hhi : P.knot i.succ≤oneT := (P.knot i.succ).property.2
  exact ⟨t,hlo.trans_lt ht,hu.trans_le hhi,he⟩

theorem onlyJoin_disjoint_interiors (A B : Arc) (hOnly : A.OnlyJoin B) (X : Plane)
    (hA : A.interiorContains X) (hB : B.interiorContains X) : False := by
  obtain ⟨s,_,hs,he⟩ := hA
  obtain ⟨t,_,_,hf⟩ := hB
  exact (ne_of_lt hs) (hOnly s t (he.trans hf.symm)).1

theorem concatSeparated_disjoint_proper_events (A B D : Arc) (hOnly : A.OnlyJoin B) (X : Plane)
    (ha : A.ProperBetween D X) (hb : B.ProperBetween D X) : False := by
  obtain ⟨i,_,hA,_,_⟩ := ha
  obtain ⟨j,_,hB,_,_⟩ := hb
  exact onlyJoin_disjoint_interiors A B hOnly X
    (onOpenPiece_isInterior A i X hA) (onOpenPiece_isInterior B j X hB)

/-- No additional geometric meeting appears if the foreign arc avoids
the shared port. Together with exact proper-event equivalence and pairwise
disjointness this preserves the original two event ledgers without double-counting. -/
theorem concatSeparated_meeting_iff (A B D : Arc) (hj : A.point oneT=B.point zeroT)
    (hOnly : A.OnlyJoin B) (hAvoid : ¬ D.interiorContains (A.point oneT)) (X : Plane) :
    ((concatSeparated A B hj hOnly).interiorContains X ∧ D.interiorContains X) ↔
      (A.interiorContains X ∧ D.interiorContains X) ∨ (B.interiorContains X ∧ D.interiorContains X) := by
  rw [concatSeparated_interior]
  constructor
  · rintro ⟨h,hD⟩
    rcases h with hA|rfl|hB
    · exact Or.inl ⟨hA,hD⟩
    · exact (hAvoid hD).elim
    · exact Or.inr ⟨hB,hD⟩
  · rintro (⟨hA,hD⟩|⟨hB,hD⟩)
    · exact ⟨Or.inl hA,hD⟩
    · exact ⟨Or.inr (Or.inr hB),hD⟩

end
end Kuratowski.PL.Arc
