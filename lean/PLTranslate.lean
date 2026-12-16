import Kuratowski.PLDrawing
import Mathlib.Tactic.Ring

namespace Kuratowski.PL
noncomputable section
private def shift (d : ℝ) (p : Plane) : Plane := (p.1+d,p.2)
private theorem shift_inj (d : ℝ) : Function.Injective (shift d) := by
  intro x y h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (show (shift d x).2 = (shift d y).2 from congrArg Prod.snd h)
private theorem shift_inv (d : ℝ) (p : Plane) : shift d (shift (-d) p) = p := by
  rcases p with ⟨x,y⟩
  simp [shift]

def Arc.shiftX (A : Arc) (d : ℝ) : Arc where
  pieces := A.pieces
  positive := A.positive
  knot := A.knot
  ordered := A.ordered
  first := A.first
  last := A.last
  point := shift d ∘ A.point
  continuous := ((continuous_fst.add continuous_const).prodMk continuous_snd).comp A.continuous
  segment_affine := by
    intro i t h0 h1
    change shift d (A.point t) = _
    rw [A.segment_affine i t h0 h1]
    apply Prod.ext
    · simp [shift, affine]; ring
    · rfl
  simple := fun a b h => A.simple a b (shift_inj d h)

private theorem Arc.shift_interior (A : Arc) (d : ℝ) (p : Plane) :
    (A.shiftX d).interiorContains (shift d p) ↔ A.interiorContains p := by
  constructor
  · rintro ⟨t,a,b,h⟩
    exact ⟨t,a,b,shift_inj d h⟩
  · rintro ⟨t,a,b,h⟩
    exact ⟨t,a,b,congrArg (shift d) h⟩

private theorem Arc.shift_open (A : Arc) (d : ℝ) (p : Plane) (i : Fin A.pieces) :
    (A.shiftX d).onOpenSegment i (shift d p) ↔ A.onOpenSegment i p := by
  constructor
  · rintro ⟨t,a,b,h⟩
    exact ⟨t,a,b,shift_inj d h⟩
  · rintro ⟨t,a,b,h⟩
    exact ⟨t,a,b,congrArg (shift d) h⟩

private theorem Arc.shift_direction (A : Arc) (d : ℝ) (i : Fin A.pieces) :
    (A.shiftX d).direction i = A.direction i := by
  simp [Arc.direction, Arc.shiftX, shift, displacement]

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

def CurveSystem.shiftX (D : CurveSystem G F) (d : ℝ) : CurveSystem G F where
  place := ⟨shift d ∘ D.place, (shift_inj d).comp D.place.injective⟩
  arc := fun e => (D.arc e).shiftX d
  begin_at := fun e => congrArg (shift d) (D.begin_at e)
  end_at := fun e => congrArg (shift d) (D.end_at e)
  avoid_vertices := fun e v h => D.avoid_vertices e v ((D.arc e).shift_interior d _ |>.mp h)

private theorem CurveSystem.shift_proper (D : CurveSystem G F) (d : ℝ) (e f : F) (p : Plane) :
    (D.shiftX d).Proper e f (shift d p) ↔ D.Proper e f p := by
  constructor
  · rintro ⟨i,j,hi,hj,hd⟩
    refine ⟨i,j,((D.arc e).shift_open d p i).mp hi,((D.arc f).shift_open d p j).mp hj,?_⟩
    change det (((D.arc e).shiftX d).direction i) (((D.arc f).shiftX d).direction j) ≠ 0 at hd
    exact fun h => hd ((congrArg₂ det (Arc.shift_direction (D.arc e) d i)
      (Arc.shift_direction (D.arc f) d j)).trans h)
  · rintro ⟨i,j,hi,hj,hd⟩
    refine ⟨i,j,((D.arc e).shift_open d p i).mpr hi,((D.arc f).shift_open d p j).mpr hj,?_⟩
    change det (((D.arc e).shiftX d).direction i) (((D.arc f).shiftX d).direction j) ≠ 0
    exact fun h => hd ((congrArg₂ det (Arc.shift_direction (D.arc e) d i)
      (Arc.shift_direction (D.arc f) d j)).symm.trans h)

def Drawing.shiftX (D : Drawing G F) (d : ℝ) : Drawing G F where
  curves := D.curves.shiftX d
  all_meetings_proper := by
    intro e f hef p he hf
    let x := shift (-d) p
    have h : shift d x = p := shift_inv d p
    rw [← h] at he hf ⊢
    exact (D.curves.shift_proper d e f x).mpr (D.all_meetings_proper e f hef x
      (((D.curves.arc e).shift_interior d x).mp he)
      (((D.curves.arc f).shift_interior d x).mp hf))
  no_triple := by
    intro e f g hef hfg hge p he hf hg
    let x := shift (-d) p
    have h : shift d x = p := shift_inv d p
    rw [← h] at he hf hg
    exact D.no_triple e f g hef hfg hge x
      (((D.curves.arc e).shift_interior d x).mp he)
      (((D.curves.arc f).shift_interior d x).mp hf)
      (((D.curves.arc g).shift_interior d x).mp hg)
  crossings := D.crossings
  event := fun i =>
    { first := (D.event i).first
      second := (D.event i).second
      distinct := (D.event i).distinct
      location := shift d (D.event i).location
      proper := (D.curves.shift_proper d _ _ _).mpr (D.event i).proper }
  no_duplicates := fun _ _ h => D.no_duplicates (shift_inj d h)
  all_recorded := by
    intro e f hef p hp
    let x := shift (-d) p
    have h : shift d x = p := shift_inv d p
    rw [← h] at hp ⊢
    obtain ⟨i,hi,ht⟩ := D.all_recorded e f hef x ((D.curves.shift_proper d e f x).mp hp)
    exact ⟨i,congrArg (shift d) hi,ht⟩

@[simp] theorem Drawing.shiftX_events (D : Drawing G F) (d : ℝ) :
    (D.shiftX d).certificate.events = D.certificate.events := rfl

theorem Drawing.shiftX_cost (D : Drawing G F) (d : ℝ) (w : E → ℕ) :
    (D.shiftX d).certificate.cost w = D.certificate.cost w := rfl

@[simp] theorem Arc.shiftX_x (A : Arc) (d : ℝ) (t : UnitInterval) :
    ((A.shiftX d).point t).1 = (A.point t).1 + d := rfl

@[simp] theorem Drawing.shiftX_vertex_x (D : Drawing G F) (d : ℝ) (v : V) :
    ((D.shiftX d).curves.place v).1 = (D.curves.place v).1 + d := rfl

@[simp] theorem Drawing.shiftX_arc_x (D : Drawing G F) (d : ℝ) (e : F) (t : UnitInterval) :
    (((D.shiftX d).curves.arc e).point t).1 = ((D.curves.arc e).point t).1 + d := rfl

theorem Drawing.x_bounds [Finite V] (D : Drawing G F) :
    ∃ a b : ℝ, (∀ v : V, a ≤ (D.curves.place v).1 ∧ (D.curves.place v).1 ≤ b) ∧
      ∀ e : F, ∀ t : UnitInterval,
        a ≤ ((D.curves.arc e).point t).1 ∧ ((D.curves.arc e).point t).1 ≤ b := by
  let S : Set ℝ := Set.range (Prod.fst ∘ D.curves.place) ∪
    ⋃ e : F, Set.range (Prod.fst ∘ (D.curves.arc e).point)
  have hc : IsCompact S := by
    refine IsCompact.union (Set.finite_range _).isCompact (isCompact_iUnion fun e => ?_)
    rw [← Set.image_univ]
    let : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ.image (continuous_fst.comp (D.curves.arc e).continuous)
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  refine ⟨a,b,fun v => ?_,fun e t => ?_⟩
  · have h : (D.curves.place v).1 ∈ S := Or.inl (Set.mem_range_self v)
    exact ⟨ha h,hb h⟩
  · have h : ((D.curves.arc e).point t).1 ∈ S :=
      Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_range_self t⟩)
    exact ⟨ha h,hb h⟩

theorem Drawing.move_right [Finite V] (D : Drawing G F) (x : ℝ) :
    ∃ d : ℝ, (∀ v : V, x < ((D.shiftX d).curves.place v).1) ∧
      ∀ e : F, ∀ t : UnitInterval, x < (((D.shiftX d).curves.arc e).point t).1 := by
  obtain ⟨a,_,hv,he⟩ := D.x_bounds
  refine ⟨x-a+1,fun v => ?_,fun e t => ?_⟩
  · rw [shiftX_vertex_x]
    linarith only [(hv v).1]
  · rw [shiftX_arc_x]
    linarith only [(he e t).1]

theorem Drawing.move_left [Finite V] (D : Drawing G F) (x : ℝ) :
    ∃ d : ℝ, (∀ v : V, ((D.shiftX d).curves.place v).1 < x) ∧
      ∀ e : F, ∀ t : UnitInterval, (((D.shiftX d).curves.arc e).point t).1 < x := by
  obtain ⟨_,b,hv,he⟩ := D.x_bounds
  refine ⟨x-b-1,fun v => ?_,fun e t => ?_⟩
  · rw [shiftX_vertex_x]
    linarith only [(hv v).2]
  · rw [shiftX_arc_x]
    linarith only [(he e t).2]

end
end Kuratowski.PL
#print axioms Kuratowski.PL.Drawing.shiftX

#print axioms Kuratowski.PL.Drawing.move_right
#print axioms Kuratowski.PL.Drawing.move_left
