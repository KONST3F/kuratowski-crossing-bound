
import ConvexRoom
import Kuratowski.PLDrawing

/-! Connect the exact convex-room line calculation to the concrete
one-piece polygonal arcs. This does not realize a whole corridor system. -/
namespace Kuratowski.PL
noncomputable section

def Arc.firstPiece (A : Arc) : Fin A.pieces := ⟨0,A.positive⟩

def twoKnots (i : Fin 2) : UnitInterval := if i=0 then zeroT else oneT

theorem twoKnots_ordered : StrictMono twoKnots := by
  intro i j hij
  have hc : i.val<j.val := hij
  have h1 := i.isLt
  have h2 := j.isLt
  have e0 : i=0 := Fin.ext (by change i.val=0; omega)
  have e1 : j=1 := Fin.ext (by change j.val=1; omega)
  rw [e0,e1]
  change ((0:ℝ) < 1)
  exact zero_lt_one

theorem affine_parameter_injective {p q : Plane} (hpq : p≠q) :
    Function.Injective (fun t : ℝ => affine t p q) := by
  intro a b h
  by_contra hn
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (1-a)*p.1+a*q.1=(1-b)*p.1+b*q.1 at hx
  change (1-a)*p.2+a*q.2=(1-b)*p.2+b*q.2 at hy
  have h₁ : (a-b)*(q.1-p.1)=0 := by nlinarith only [hx]
  have h₂ : (a-b)*(q.2-p.2)=0 := by nlinarith only [hy]
  have hne := sub_ne_zero.mpr hn
  have e₁ : q.1=p.1 := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hne)
  have e₂ : q.2=p.2 := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hne)
  exact hpq (Prod.ext e₁.symm e₂.symm)

def affineArc (p q : Plane) (hpq : p≠q) : Arc where
  pieces := 1
  positive := by decide
  knot := twoKnots
  ordered := twoKnots_ordered
  first := rfl
  last := rfl
  point := fun t => affine t.val p q
  continuous := by
    have hu : Continuous (fun t : UnitInterval=>t.val) := continuous_subtype_val
    have hv : Continuous (fun t : UnitInterval=>(1:ℝ)-t.val) := continuous_const.sub hu
    exact (hv.mul_const p.1 |>.add (hu.mul_const q.1)).prodMk
      (hv.mul_const p.2 |>.add (hu.mul_const q.2))
  segment_affine := by
    intro i t _ _
    have hi := Fin.eq_zero i
    subst i
    change affine t.val p q =
      affine ((t.val-0)/(1-0)) (affine 0 p q) (affine 1 p q)
    rcases p with ⟨px,py⟩
    rcases q with ⟨qx,qy⟩
    simp [affine]
  simple := fun a b h => Or.inl (Subtype.ext (affine_parameter_injective hpq h))

@[simp] theorem affineArc_first (p q : Plane) (hpq : p≠q) :
    (affineArc p q hpq).point zeroT = p := by
  change affine 0 p q = p
  apply Prod.ext <;> simp [affine]

@[simp] theorem affineArc_last (p q : Plane) (hpq : p≠q) :
    (affineArc p q hpq).point oneT = q := by
  change affine 1 p q = q
  apply Prod.ext <;> simp [affine]

theorem arc_open_eq_affine (A : Arc) (i : Fin A.pieces) (X : Plane) :
    A.onOpenSegment i X ↔ ConvexRoom.OpenSegment
      (A.point (A.knot i.castSucc)) (A.point (A.knot i.succ)) X := by
  let l := (A.knot i.castSucc).val
  let h := (A.knot i.succ).val
  have hlh : l<h := A.ordered Fin.castSucc_lt_succ
  constructor
  · rintro ⟨t,htl,hth,he⟩
    change l<t.val at htl
    change t.val<h at hth
    have ht := A.segment_affine i t htl.le hth.le
    refine ⟨(t.val-l)/(h-l),div_pos (sub_pos.mpr htl) (sub_pos.mpr hlh),
      (div_lt_one (sub_pos.mpr hlh)).mpr (by linarith),?_⟩
    exact he.symm.trans ht
  · rintro ⟨u,hu,hu',hX⟩
    let x := l+u*(h-l)
    have hxl : l<x := by
      have hh := mul_pos hu (sub_pos.mpr hlh)
      change l<l+u*(h-l)
      linarith only [hh]
    have hxh : x<h := by
      have hh := mul_pos (sub_pos.mpr hu') (sub_pos.mpr hlh)
      change l+u*(h-l)<h
      nlinarith only [hh]
    have hl := (A.knot i.castSucc).property.1
    have hh := (A.knot i.succ).property.2
    let t : UnitInterval := ⟨x, ⟨hl.trans hxl.le,hxh.le.trans hh⟩⟩
    have ht := A.segment_affine i t hxl.le hxh.le
    have huEq : (x-l)/(h-l) = u := by
      apply (div_eq_iff (ne_of_gt (sub_pos.mpr hlh))).mpr
      unfold x
      ring
    change A.point t =
      affine ((x-l)/(h-l)) (A.point (A.knot i.castSucc)) (A.point (A.knot i.succ)) at ht
    rw [huEq] at ht
    exact ⟨t,hxl,hxh,ht.trans hX.symm⟩

@[simp] theorem affineArc_open (p q : Plane) (hpq : p≠q) (X : Plane) :
    (affineArc p q hpq).onOpenSegment (affineArc p q hpq).firstPiece X ↔ ConvexRoom.OpenSegment p q X := by
  rw [arc_open_eq_affine]
  change ConvexRoom.OpenSegment ((affineArc p q hpq).point zeroT)
        ((affineArc p q hpq).point oneT) X ↔ _
  rw [affineArc_first,affineArc_last]

@[simp] theorem affineArc_dir (p q : Plane) (hpq : p≠q) :
    (affineArc p q hpq).direction (affineArc p q hpq).firstPiece = displacement p q := by
  change displacement ((affineArc p q hpq).point zeroT)
        ((affineArc p q hpq).point oneT) = _
  rw [affineArc_first,affineArc_last]

def parabolaArc (a b : ℝ) (hne : a≠b) : Arc :=
  affineArc (ConvexRoom.parabola a) (ConvexRoom.parabola b)
     (fun h => hne (congrArg Prod.fst h))

theorem parabola_arcs_proper_cross_iff {a b c d : ℝ}
    (hab : a<b) (hcd : c<d) (hac : a≠c) (hbd : b≠d) :
    let A := parabolaArc a b (ne_of_lt hab)
    let B := parabolaArc c d (ne_of_lt hcd)
    (∃ X, A.onOpenSegment A.firstPiece X ∧ B.onOpenSegment B.firstPiece X ∧ det (A.direction A.firstPiece) (B.direction B.firstPiece)≠0)
       ↔ ConvexRoom.Alternate a b c d := by
  dsimp only [parabolaArc]
  simp only [affineArc_open,affineArc_dir]
  exact ConvexRoom.parabola_proper_cross_iff hab hcd hac hbd

/-- Each actual open PL segment stays strictly in the guarded convex room. -/
theorem parabola_arc_internal {l a b r : ℝ} (hla : l<a) (hab : a<b) (hbr : b<r)
    {X : Plane} (hX : (parabolaArc a b (ne_of_lt hab)).onOpenSegment (parabolaArc a b (ne_of_lt hab)).firstPiece X) :
    ConvexRoom.RoomInterior l r X := by
  exact ConvexRoom.internal_chord_within_room hla hab hbr ((affineArc_open _ _ _ _).mp hX)

end
end Kuratowski.PL
