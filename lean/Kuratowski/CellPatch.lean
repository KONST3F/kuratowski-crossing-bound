import Kuratowski.CellWires
import CrossingReplacement

/-! Convex closed owner cells and their isolated homothetic images under a
single affine fold slab. Each owner spoke exits its own shrunken cell at
exactly its scaled terminal. No topological disk or separation postulate. -/
namespace Kuratowski.BoundaryCodes.Matching.Placed

open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

def ClosedHull (N : ℕ) (x : Plane) : Prop :=
  0≤x.1 ∧ x.1≤N ∧ chain N x.1≤x.2 ∧ x.2≤secant 0 N x.1

def ClosedBody {ι : Type*} (N : ℕ) (cuts : ι→Cut) (σ : ι→Bool) (x : Plane) : Prop :=
  ClosedHull N x ∧ ClosedCell cuts σ x

theorem closedBody_of_region {ι : Type*} {N : ℕ} {cuts : ι→Cut} {σ : ι→Bool} {x : Plane}
    (h : Region N cuts σ x) : ClosedBody N cuts σ x :=
  ⟨⟨h.1.1.le,h.1.2.1.le,h.1.2.2.1.le,h.1.2.2.2.le⟩,fun i => (h.2 i).le⟩

theorem closedHull_blend {N : ℕ} (hN : 0<N) {x y : Plane}
    (hx : ClosedHull N x) (hy : ClosedHull N y) {r : ℝ} (hr : 0≤r) (hr' : r≤1) :
    ClosedHull N (affine r x y) := by
  let z := affine r x y
  have H := sub_nonneg.mpr hr'
  have hL : 0≤z.1 := add_nonneg (mul_nonneg H hx.1) (mul_nonneg hr hy.1)
  have hR : z.1≤N := by
    have H₁ := mul_nonneg H (sub_nonneg.mpr hx.2.1)
    have H₂ := mul_nonneg hr (sub_nonneg.mpr hy.2.1)
    change (1-r)*x.1+r*y.1≤N
    linarith only [H₁,H₂]
  obtain ⟨k,hk,hk'⟩ := index_slab hN hL hR
  refine ⟨hL,hR,?_,?_⟩
  · rw [chain_step_line k.isLt hk hk']
    have A := (chainLine_le_chain hN k hx.1 hx.2.1).trans hx.2.2.1
    have B := (chainLine_le_chain hN k hy.1 hy.2.1).trans hy.2.2.1
    have H₁ := mul_nonneg H (sub_nonneg.mpr A)
    have H₂ := mul_nonneg hr (sub_nonneg.mpr B)
    unfold z chainLine affine at *
    dsimp only at *
    linarith only [H₁,H₂]
  · have H₁ := mul_nonneg H (sub_nonneg.mpr hx.2.2.2)
    have H₂ := mul_nonneg hr (sub_nonneg.mpr hy.2.2.2)
    unfold z secant affine at *
    dsimp only at *
    linarith only [H₁,H₂]

theorem closedBody_blend {ι : Type*} {N : ℕ} (hN : 0<N) {cuts : ι→Cut} {σ : ι→Bool} {x y : Plane}
    (hx : ClosedBody N cuts σ x) (hy : ClosedBody N cuts σ y) {r : ℝ} (hr : 0≤r) (hr' : r≤1) :
    ClosedBody N cuts σ (affine r x y) :=
  ⟨closedHull_blend hN hx.1 hy.1 hr hr',closed_star hx.2 hy.2 hr hr'⟩

theorem interior_blend {ι : Type*} {N : ℕ} (hN : 0<N) {cuts : ι→Cut} {σ : ι→Bool} {x y : Plane}
    (hx : Region N cuts σ x) (hy : ClosedBody N cuts σ y) {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    Region N cuts σ (affine r x y) := by
  have H := sub_pos.mpr hr'
  have hL := add_pos_of_pos_of_nonneg (mul_pos H hx.1.1) (mul_nonneg hr hy.1.1)
  have hR₁ := mul_pos H (sub_pos.mpr hx.1.2.1)
  have hR₂ := mul_nonneg hr (sub_nonneg.mpr hy.1.2.1)
  have hC₁ := mul_pos H (sub_pos.mpr hx.1.2.2.2)
  have hC₂ := mul_nonneg hr (sub_nonneg.mpr hy.1.2.2.2)
  refine ⟨⟨hL,?_,affine_strictly_above hN hx.1.1.le hx.1.2.1.le hy.1.1 hy.1.2.1
    hx.1.2.2.1 hy.1.2.2.1 hr hr',?_⟩,open_star hx.2 hy.2 hr hr'⟩
  · change (1-r)*x.1+r*y.1<N
    linarith only [hR₁,hR₂]
  · unfold affine secant at *
    dsimp only at *
    linarith only [hC₁,hC₂]

variable {n : ℕ} {M : Matching n} (C : M.Placed)

def Body (i : Fin n) : Plane→Prop := ClosedBody (hullSize n) M.cut (M.sign i)

private theorem size_pos : 0<hullSize n := by unfold hullSize; omega

theorem terminal_in_body {i j : Fin n} (h : M.sign j=M.sign i) :
    Body (M:=M) i (M.terminal j) := by
  have H := M.terminal_hull j
  refine ⟨⟨H.1.le,H.2.1.le,H.2.2.1,H.2.2.2.le⟩,?_⟩
  rw [← h]
  exact M.terminal_sign j

private theorem live_support {i : Fin n} (h : M.mate i=i) (Y : Plane)
    (hy : ClosedHull (hullSize n) Y) (r : ℝ)
    (hc : Y=affine r (C.center i) (M.terminal i)) : r≤1 := by
  let k := portIndex i
  have hk : k<hullSize n := (port_interior_indices i).2
  have H := chainLine_le_chain size_pos ⟨k,hk⟩ hy.1 hy.2.1
  have H' := H.trans hy.2.2.1
  have C₁ := ((chainLine_le_chain size_pos ⟨k,hk⟩ (C.region i).1.1.le
    (C.region i).1.2.1.le).trans_lt (C.region i).1.2.2.1)
  have hK : chainLine k (port i).1=(port i).2 := by
    have Hc := chain_step_line hk (le_refl (k:ℝ)) (by linarith : (k:ℝ)≤k+1)
    change chainLine k (k:ℝ)=(port i).2
    exact Hc.symm.trans (chain_at size_pos hk.le)
  rw [hc,M.terminal_live h] at H'
  have Hdiff : 0≤(1-r)*((C.center i).2-chainLine k (C.center i).1) := by
    unfold affine at H'
    unfold chainLine at H' hK ⊢
    dsimp only at H' hK ⊢
    linarith only [H',congrArg (fun x : ℝ => r*x) hK]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left Hdiff (sub_pos.mpr C₁))

theorem beyond_terminal {i : Fin n} {r : ℝ} (h : 1<r) :
    ¬ Body (M:=M) i (affine r (C.center i) (M.terminal i)) := by
  intro hc
  by_cases hI : M.mate i=i
  · exact (not_le_of_gt h) (C.live_support hI _ hc.1 r rfl)
  · let p := M.pairAt i hI
    have hP : (M.cut p).eval (M.terminal i)=0 := by
      rw [terminal,dite_eq_right hI]
      exact M.joinPort_on_separator p
    have hB := hc.2 p
    have hZ : (M.cut p).side (M.sign i p) (M.terminal i)=0 := by simp [Cut.side,hP]
    have hPos := (C.region i).2 p
    rw [Cut.side_affine,hZ,mul_zero,add_zero] at hB
    exact (not_le_of_gt h) (sub_nonneg.mp (nonneg_of_mul_nonneg_left hB hPos))

theorem center_slab (i : Fin n) :
    ∃ k : Fin (hullSize n), (k.val:ℝ)<(C.center i).1 ∧ (C.center i).1<k.val+1 := by
  obtain ⟨k,hk,hk'⟩ := index_slab size_pos (C.region i).1.1.le (C.region i).1.2.1.le
  refine ⟨k,lt_of_le_of_ne hk ?_,lt_of_le_of_ne hk' ?_⟩
  · exact (C.offBreak i k.val k.isLt.le).symm
  · have H := C.offBreak i (k.val+1) k.isLt
    simpa only [Nat.cast_add,Nat.cast_one] using H

structure Patch (i : Fin n) where
  scale : ℝ
  pos : 0<scale
  small : scale<1
  slab : Fin (hullSize n)
  within_slab : ∀ X : Plane, Body (M:=M) i X →
    (slab.val:ℝ)<(affine scale (C.center i) X).1 ∧
      (affine scale (C.center i) X).1<slab.val+1

noncomputable def patch (i : Fin n) : C.Patch i := by
  let k := Classical.choose (C.center_slab i)
  have hk := (Classical.choose_spec (C.center_slab i)).1
  have hk' := (Classical.choose_spec (C.center_slab i)).2
  let z := (C.center i).1
  let N := (hullSize n:ℝ)
  let ε := min (1/2:ℝ) (min (z-k.val) (k.val+1-z)/(2*N))
  have hN : 0<N := by
    change (0:ℝ)<hullSize n
    exact_mod_cast size_pos (n:=n)
  have hε : 0<ε := lt_min (by norm_num) (div_pos (lt_min (sub_pos.mpr hk) (sub_pos.mpr hk'))
    (mul_pos (by norm_num) hN))
  have hεL : ε ≤ 1/2 := min_le_left _ _
  have hεB : ε ≤ min (z-k.val) (k.val+1-z)/(2*N) := min_le_right _ _
  have hB := (le_div_iff₀ (mul_pos (by norm_num) hN)).mp hεB
  have hB₁ := hB.trans (min_le_left (z-k.val) (k.val+1-z))
  have hB₂ := hB.trans (min_le_right (z-k.val) (k.val+1-z))
  refine ⟨ε,hε,(lt_of_le_of_lt hεL (by norm_num)),k,?_⟩
  intro X hx
  have hz0 : 0≤z := (C.region i).1.1.le
  have hzN : z≤N := (C.region i).1.2.1.le
  have hx0 : 0≤X.1 := hx.1.1
  have hxN : X.1≤N := hx.1.2.1
  have H₁ := mul_nonneg hε.le hx0
  have H₂ := mul_nonneg hε.le hz0
  have H₃ := mul_nonneg hε.le (sub_nonneg.mpr hxN)
  have H₄ := mul_nonneg hε.le (sub_nonneg.mpr hzN)
  have H₅ := mul_pos hε hN
  change (k.val:ℝ)<(1-ε)*z+ε*X.1 ∧ (1-ε)*z+ε*X.1<k.val+1
  constructor <;> linarith only [H₁,H₂,H₃,H₄,H₅,hB₁,hB₂]

namespace Patch
variable {C} {i : Fin n} (P : C.Patch i)

def localPoint (X : Plane) : Plane := C.foldPoint (affine P.scale (C.center i) X)

def inside (Y : Plane) : Prop := ∃ X, Body (M:=M) i X ∧ P.localPoint X=Y

theorem local_affine {X Y : Plane} (hx : Body (M:=M) i X) (hy : Body (M:=M) i Y)
    (t : UnitInterval) :
    P.localPoint (affine t X Y)=affine t (P.localPoint X) (P.localPoint Y) := by
  have H₁ := P.within_slab X hx
  have H₂ := P.within_slab Y hy
  unfold localPoint Placed.foldPoint
  have H := reflect_single_slab P.slab.isLt t.property.1 t.property.2 H₁.1.le H₁.2.le H₂.1.le H₂.2.le
  rw [← H]
  congr 1
  apply Prod.ext <;> (simp only [affine]; ring)

theorem convex {X Y : Plane} (t : UnitInterval) (hX : P.inside X) (hY : P.inside Y) :
    P.inside (affine t X Y) := by
  obtain ⟨x,hx,rfl⟩ := hX
  obtain ⟨y,hy,rfl⟩ := hY
  exact ⟨affine t x y,closedBody_blend size_pos hx hy t.property.1 t.property.2, P.local_affine hx hy t⟩

theorem inside_unfolded {X : Plane} (hx : P.inside X) :
    Region (hullSize n) M.cut (M.sign i) (C.foldPoint X) := by
  obtain ⟨u,hu,rfl⟩ := hx
  simpa only [inside,localPoint,Placed.foldPoint,reflect_twice] using
    (interior_blend size_pos (C.region i) hu P.pos.le P.small)

theorem inside_below {X : Plane} (hx : P.inside X) :
    X.2<chain (hullSize n) X.1 := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact (reflect_strict_below_iff _ _).mpr
    (interior_blend size_pos (C.region i) hx P.pos.le P.small).1.2.2.1

theorem inside_offBreak {X : Plane} (hx : P.inside X) :
    OffBreak (hullSize n) X := by
  obtain ⟨u,hu,rfl⟩ := hx
  have H := P.within_slab _ hu
  intro k hk he
  change (affine P.scale (C.center i) u).1=(k:ℝ) at he
  rw [he] at H
  have H₁ : P.slab.val<k := by exact_mod_cast H.1
  have H₂ : k < P.slab.val+1 := by exact_mod_cast H.2
  omega

theorem distinct_cells_disjoint {j : Fin n} (Q : C.Patch j) (hne : M.sign i≠M.sign j)
    {X : Plane} (he : P.inside X) (hf : Q.inside X) : False :=
  different_cells_no_open_closed hne (P.inside_unfolded he).2 (fun p => ((Q.inside_unfolded hf).2 p).le)

theorem foreign_spoke_outside {j : Fin n} {r : ℝ} (hne : M.sign i≠M.sign j)
    (hr : 0≤r) (hr' : r≤1) :
    ¬ P.inside (C.foldPoint (affine r (C.center j) (M.terminal j))) := by
  intro h
  have H := P.inside_unfolded h
  have H' : Region (hullSize n) M.cut (M.sign i) (affine r (C.center j) (M.terminal j)) := by
    simpa only [Placed.foldPoint,reflect_twice] using H
  exact different_cells_no_open_closed hne H'.2
    (closed_star (fun p => ((C.region j).2 p).le) (M.terminal_sign j) hr hr')

theorem exit_after_scale {j : Fin n} {r : ℝ} (h : M.sign j=M.sign i) (hr : P.scale<r) :
    ¬ P.inside (C.foldPoint (affine r (C.center j) (M.terminal j))) := by
  rintro ⟨X,hX,hx⟩
  have hc := C.coherent _ _ h
  have hB : Body (M:=M) j X := ⟨hX.1,h.symm ▸ hX.2⟩
  have hPoint : X=affine (r/P.scale) (C.center j) (M.terminal j) := by
    have H := reflect_injective _ hx
    change affine P.scale (C.center i) X=affine r (C.center j) (M.terminal j) at H
    rw [← hc] at H
    have he : affine P.scale (C.center j) (affine (r/P.scale) (C.center j) (M.terminal j)) =
        affine r (C.center j) (M.terminal j) := by
      apply Prod.ext <;> (simp only [affine]; field_simp [P.pos.ne']; ring)
    have injective : Function.Injective (affine P.scale (C.center j)) := by
      intro A B h
      have hF := congrArg Prod.fst h
      have hG := congrArg Prod.snd h
      apply Prod.ext
      · change (1-P.scale)*(C.center j).1+P.scale*A.1 =
          (1-P.scale)*(C.center j).1+P.scale*B.1 at hF
        exact mul_left_cancel₀ P.pos.ne' (add_left_cancel hF)
      · change (1-P.scale)*(C.center j).2+P.scale*A.2 =
          (1-P.scale)*(C.center j).2+P.scale*B.2 at hG
        exact mul_left_cancel₀ P.pos.ne' (add_left_cancel hG)
    exact injective (H.trans he.symm)
  exact C.beyond_terminal ((lt_div_iff₀ P.pos).mpr (by simpa only [one_mul] using hr)) (hPoint ▸ hB)

theorem local_orientation {x y z : Plane}
    (hx : Body (M:=M) i x) (hy : Body (M:=M) i y) (hz : Body (M:=M) i z) :
    ConvexPorts.orientation (P.localPoint x) (P.localPoint y) (P.localPoint z) =
      -(P.scale*P.scale)*ConvexPorts.orientation x y z := by
  have Hx := P.within_slab x hx
  have Hy := P.within_slab y hy
  have Hz := P.within_slab z hz
  change det (displacement (P.localPoint x) (P.localPoint y))
    (displacement (P.localPoint x) (P.localPoint z)) =
    -(P.scale*P.scale)*det (displacement x y) (displacement x z)
  unfold localPoint Placed.foldPoint
  rw [reflect_displacement P.slab.isLt Hx.1.le Hx.2.le Hy.1.le Hy.2.le,
    reflect_displacement P.slab.isLt Hx.1.le Hx.2.le Hz.1.le Hz.2.le,det_linearFold]
  have H (X Y : Plane) : displacement (affine P.scale (C.center i) X) (affine P.scale (C.center i) Y) =
      Fold.scale P.scale (displacement X Y) := by
    apply Prod.ext <;> (simp only [displacement,affine,Fold.scale]; ring)
  rw [H,H,det_scale]
  ring

end Patch
end
end Kuratowski.BoundaryCodes.Matching.Placed

namespace Kuratowski.BoundaryCodes.Matching
open Kuratowski.PL Kuratowski.PL.Fold Kuratowski.PL.FoldCells
open Classical
noncomputable section

variable {n : ℕ} (M : Matching n)

def terminal2 (i : Fin n) : ℤ×ℤ :=
  if h : M.mate i=i then (2*portIndex i,2*(portIndex i:ℤ)^2)
  else
    let j := (M.pairAt i h).val
    let k := M.mate j
    ((portIndex j:ℤ)+portIndex k,(portIndex j:ℤ)^2+(portIndex k:ℤ)^2)

theorem terminal2_cast (i : Fin n) :
    (((M.terminal2 i).1:ℝ),((M.terminal2 i).2:ℝ))=Fold.scale 2 (M.terminal i) := by
  unfold terminal2 terminal
  split
  next _ =>
    simp [Fold.scale,port,Spokes.parabola]
  next _ =>
    apply Prod.ext <;> (simp [joinPort,Fold.scale,port,Spokes.parabola,affine]; ring)

def orientation2 (a b c : Fin n) : ℤ :=
  let A := M.terminal2 a
  let B := M.terminal2 b
  let C := M.terminal2 c
  (B.1-A.1)*(C.2-A.2)-(B.2-A.2)*(C.1-A.1)

theorem orientation2_cast (a b c : Fin n) :
    (M.orientation2 a b c:ℝ)=4*ConvexPorts.orientation (M.terminal a) (M.terminal b) (M.terminal c) := by
  unfold orientation2
  push_cast
  let cast (p : ℤ×ℤ) : Plane := (p.1,p.2)
  change det (displacement (cast (M.terminal2 a)) (cast (M.terminal2 b)))
    (displacement (cast (M.terminal2 a)) (cast (M.terminal2 c))) = _
  have H (i : Fin n) : cast (M.terminal2 i)=Fold.scale 2 (M.terminal i) := M.terminal2_cast i
  rw [H,H,H]
  unfold ConvexPorts.orientation ConvexRoom.det ConvexRoom.displacement
  simp only [displacement,det,Fold.scale]
  ring

theorem orientation2_pos (a b c : Fin n) (h : 0<M.orientation2 a b c) :
    0<ConvexPorts.orientation (M.terminal a) (M.terminal b) (M.terminal c) := by
  have H : (0:ℝ)<(M.orientation2 a b c:ℝ) := by exact_mod_cast h
  rw [M.orientation2_cast] at H
  linarith only [H]

/-- Every check here uses only integers and the finite retained slot data.
The opposite wires must be (a,c), (b,d). -/
structure AlternatingFour (i : Fin n) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  asgn : M.sign a=M.sign i
  bsgn : M.sign b=M.sign i
  csgn : M.sign c=M.sign i
  dsgn : M.sign d=M.sign i
  abc : 0<M.orientation2 a b c
  abd : 0<M.orientation2 a b d
  acd : 0<M.orientation2 a c d
  bcd : 0<M.orientation2 b c d

namespace Placed.Patch
variable {M} {C : M.Placed} {i : Fin n} (P : C.Patch i) (Q : M.AlternatingFour i)

def localPort (j : Fin n) : Plane := P.localPoint (M.terminal j)

theorem localPort_inside {j : Fin n} (h : M.sign j=M.sign i) :
    P.inside (P.localPort j) := ⟨_,terminal_in_body h,rfl⟩

theorem localPort_orientation {a b c : Fin n}
    (ha : M.sign a=M.sign i) (hb : M.sign b=M.sign i) (hc : M.sign c=M.sign i)
    (h : 0<M.orientation2 a b c) :
    ConvexPorts.orientation (P.localPort a) (P.localPort b) (P.localPort c)<0 := by
  unfold localPort
  rw [P.local_orientation (terminal_in_body ha) (terminal_in_body hb) (terminal_in_body hc)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos P.pos P.pos)) (M.orientation2_pos _ _ _ h)

/-- The slab fold reverses the order of the four convex positions.
The resulting opposite pairs are still (a,c) and (d,b). -/
def fourPorts : ConvexPorts.Ports ℝ where
  a := P.localPort Q.a
  b := P.localPort Q.d
  c := P.localPort Q.c
  d := P.localPort Q.b
  abc := by
    rw [ConvexPorts.orientation_flip]
    exact neg_pos.mpr (P.localPort_orientation Q.asgn Q.csgn Q.dsgn Q.acd)
  abd := by
    rw [ConvexPorts.orientation_flip]
    exact neg_pos.mpr (P.localPort_orientation Q.asgn Q.bsgn Q.dsgn Q.abd)
  acd := by
    rw [ConvexPorts.orientation_flip]
    exact neg_pos.mpr (P.localPort_orientation Q.asgn Q.bsgn Q.csgn Q.abc)
  bcd := by
    rw [← ConvexPorts.orientation_cycle,ConvexPorts.orientation_flip]
    exact neg_pos.mpr (P.localPort_orientation Q.csgn Q.dsgn Q.bsgn (by
      have hh := M.orientation2_pos _ _ _ Q.bcd
      have H : (M.orientation2 Q.c Q.d Q.b:ℝ)>0 := by
        rw [M.orientation2_cast,ConvexPorts.orientation_cycle
          (M.terminal Q.b) (M.terminal Q.c) (M.terminal Q.d)]
        exact mul_pos (by norm_num) hh
      exact_mod_cast H))

def isolated : CrossingReplacement.IsolatedCell (P.fourPorts Q) where
  inside := P.inside
  convex := P.convex
  a_in := P.localPort_inside Q.asgn
  b_in := P.localPort_inside Q.dsgn
  c_in := P.localPort_inside Q.csgn
  d_in := P.localPort_inside Q.bsgn

def openingEvent : Plane := (P.fourPorts Q).intersection

theorem openingEvent_inside : P.inside (P.openingEvent Q) := by
  let F := P.fourPorts Q
  have H := F.firstParameter_between
  exact P.convex ⟨F.firstParameter,H.1.le,H.2.le⟩ (P.localPort_inside Q.asgn) (P.localPort_inside Q.csgn)

theorem openingEvent_offBreak : OffBreak (hullSize n) (P.openingEvent Q) :=
  P.inside_offBreak (P.openingEvent_inside Q)

theorem openingEvent_unique (X : Plane) :
    (CrossingReplacement.firstCenter (P.fourPorts Q)).ProperBetween
      (CrossingReplacement.secondCenter (P.fourPorts Q)) X ↔ X=P.openingEvent Q :=
  CrossingReplacement.centers_proper_iff _ _

end Placed.Patch
end
end Kuratowski.BoundaryCodes.Matching

#print axioms Kuratowski.BoundaryCodes.Matching.Placed.patch
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Patch.exit_after_scale
#print axioms Kuratowski.BoundaryCodes.Matching.orientation2_cast
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Patch.isolated
#print axioms Kuratowski.BoundaryCodes.Matching.Placed.Patch.openingEvent_unique

