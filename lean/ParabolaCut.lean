
import RoomCut
import Mathlib.Data.Fintype.Pi
import GenericRoom

/-! Convex parabola cap with actual chords between selected parabola points.
This is a geometry model for exact sign-cell counts, not a PL rendering. -/
namespace Kuratowski.ParabolaCut

open RoomCut RoomSignGeometry

abbrev Plane := ℝ×ℝ

def room (H : ℝ) : Set Plane := {p | p.1^2 < p.2 ∧ p.2 < H}

theorem room_open (H : ℝ) : IsOpen (room H) :=
  (isOpen_lt (continuous_fst.pow 2) continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)

theorem weighted_sq (a b x y : ℝ) (ha : 0≤a) (hb : 0≤b) (h : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  calc
    _ = (a+b)*(a*x^2+b*y^2) - (a*b)*(x-y)^2 := by ring
    _ ≤ _ := by
      rw [h,one_mul]
      exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem weighted_lt (a b x y X Y : ℝ) (ha : 0≤a) (hb : 0≤b) (h : a+b=1)
    (hx : x<X) (hy : y<Y) : a*x+b*y < a*X+b*Y := by
  by_cases he : a=0
  · have hb' : b=1 := by linarith
    simp [he,hb',hy]
  · have H := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm he))
    exact add_lt_add_of_lt_of_le H (mul_le_mul_of_nonneg_left hy.le hb)

theorem room_convex (H : ℝ) : Convex ℝ (room H) := by
  intro p hp q hq a b ha hb hab
  change p.1^2 < p.2 ∧ p.2 < H at hp
  change q.1^2 < q.2 ∧ q.2 < H at hq
  change (a*p.1+b*q.1)^2 < a*p.2+b*q.2 ∧ a*p.2+b*q.2<H
  constructor
  · exact lt_of_le_of_lt (weighted_sq a b p.1 q.1 ha hb hab)
      (weighted_lt a b _ _ _ _ ha hb hab hp.1 hq.1)
  · have K := weighted_lt a b _ _ H H ha hb hab hp.2 hq.2
    have H' : a*H+b*H = H := by calc
      _ = (a+b)*H := by ring
      _ = _ := by rw [hab,one_mul]
    exact H' ▸ K

structure Chord (H : ℝ) where
  left : ℝ
  right : ℝ
  proper : left < right
  leftBelow : left^2 < H
  rightBelow : right^2 < H

noncomputable def Chord.line {H : ℝ} (p : Chord H) : AffineScalar Plane where
  linear := ContinuousLinearMap.snd ℝ ℝ ℝ -
    (p.left+p.right) • ContinuousLinearMap.fst ℝ ℝ ℝ
  offset := p.left*p.right

def Chord.point {H : ℝ} (p : Chord H) (t : ℝ) : Plane :=
  (t,(p.left+p.right)*t-p.left*p.right)

theorem Chord.line_value {H : ℝ} (p : Chord H) (x : Plane) :
    p.line.value x=x.2-(p.left+p.right)*x.1+p.left*p.right := by
  simp [Chord.line,AffineScalar.value]

theorem Chord.vertical_pos {H : ℝ} (p : Chord H) : 0 < p.line.linear (0,1) := by
  simp [Chord.line]

theorem Chord.point_value {H : ℝ} (p : Chord H) (t : ℝ) : p.line.value (p.point t)=0 := by
  rw [p.line_value]
  simp [Chord.point]

theorem Chord.at_endpoint_left {H : ℝ} (p : Chord H) : p.point p.left=(p.left,p.left^2) := by
  simp only [Chord.point,Prod.mk.injEq,true_and]
  ring

theorem Chord.at_endpoint_right {H : ℝ} (p : Chord H) : p.point p.right=(p.right,p.right^2) := by
  simp only [Chord.point,Prod.mk.injEq,true_and]
  ring

theorem Chord.point_mixture {H : ℝ} (p : Chord H) (t : ℝ) :
    p.point t=(0,-p.left*p.right)+t • (1,p.left+p.right) := by
  apply Prod.ext
  · simp [Chord.point]
  · simp only [Chord.point,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem Chord.point_inside {H : ℝ} (p : Chord H) (t : ℝ)
    (ha : p.left<t) (hb : t<p.right) : p.point t ∈ room H := by
  change t^2 < (p.left+p.right)*t-p.left*p.right ∧
    (p.left+p.right)*t-p.left*p.right < H
  constructor
  · have K := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
    nlinarith
  · have K : 0<p.left+p.right ∨ p.left+p.right≤0 :=
      lt_or_ge _ _
    obtain (h | h) := K
    · have h' := mul_lt_mul_of_pos_left hb h
      linarith [p.rightBelow]
    · have h' := mul_le_mul_of_nonpos_left ha.le h
      linarith [p.leftBelow]

theorem Chord.inside_zero_parameter {H : ℝ} (p : Chord H) (x : Plane)
    (hx : x∈room H) (hz : p.line.value x=0) :
    p.left<x.1 ∧ x.1<p.right ∧ x=p.point x.1 := by
  rw [p.line_value] at hz
  change x.1^2<x.2 ∧ x.2<H at hx
  have ProdPos : 0 < (x.1-p.left)*(p.right-x.1) := by nlinarith [hx.1]
  obtain (⟨hp,hq⟩ | ⟨hp,hq⟩) := mul_pos_iff.mp ProdPos
  · refine ⟨sub_pos.mp hp,sub_pos.mp hq,Prod.ext rfl ?_⟩
    change x.2=(p.left+p.right)*x.1-p.left*p.right
    linarith
  · have K₁ := sub_neg.mp hp
    have K₂ := sub_neg.mp hq
    exact (lt_asymm p.proper (lt_trans K₂ K₁)).elim

theorem Chord.other_port_not_zero {H : ℝ} (p : Chord H) (t : ℝ)
    (ha : t≠p.left) (hb : t≠p.right) : p.line.value (t,t^2)≠0 := by
  have HE : p.line.value (t,t^2) = (t-p.left)*(t-p.right) := by
    rw [p.line_value]
    ring
  rw [HE]
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

variable {I : Type}

noncomputable def Chord.geometry {H : ℝ} (current : Chord H) (old : I → Chord H)
    (hPort : ∀ i, current.left ≠ (old i).left ∧ current.left ≠ (old i).right) :
    Geometry Plane I where
  room := room H
  roomOpen := room_open H
  roomConvex := room_convex H
  oldLine := fun i => (old i).line
  newLine := current.line
  transversal := (0,1)
  transversalPos := current.vertical_pos
  origin := (0,-current.left*current.right)
  along := (1,current.left+current.right)
  lo := current.left
  hi := current.right
  proper := current.proper
  outsideZeroAtLo := by
    intro i he
    have k := (old i).line.step (0,-current.left*current.right) (1,current.left+current.right)
      current.left
    rw [← current.point_mixture,current.at_endpoint_left] at k
    exact (old i).other_port_not_zero current.left (hPort i).1 (hPort i).2 (by linarith)
  through := by
    intro t h₁ h₂
    rw [← current.point_mixture]
    exact ⟨current.point_inside t h₁ h₂,current.point_value t⟩
  fullChord := by
    intro x hx hz
    obtain ⟨hl,hr,he⟩ := current.inside_zero_parameter x hx hz
    exact ⟨x.1,hl,hr,he.trans (current.point_mixture x.1)⟩

theorem Chord.both_open_segments_at_event {H : ℝ} (current : Chord H) (old : I → Chord H)
    (hPort : ∀ i, current.left ≠ (old i).left ∧ current.left ≠ (old i).right) (i : I)
    (he : (current.geometry old hPort).event i) :
    let t := (current.geometry old hPort).root i
    current.left<t ∧ t<current.right ∧
      (old i).left<t ∧ t<(old i).right ∧ current.point t=(old i).point t := by
  let d := current.geometry old hPort
  let t := d.root i
  have hl := he.2.1
  have hr := he.2.2
  have H := (d.zero_iff_inside_root i hl hr).mpr ⟨he,rfl⟩
  change (old i).line.value ((0,-current.left*current.right) +
    t • (1,current.left+current.right)) = 0 at H
  rw [← current.point_mixture] at H
  have a := (old i).inside_zero_parameter (current.point t)
      (current.point_inside t hl hr) H
  exact ⟨hl,hr,a⟩


/-- The parameter model represents exactly the original open chord of the
GenericRoom placement. This does not move any endpoints or crossings. -/
theorem Chord.on_original {H : ℝ} (p : Chord H) (t : ℝ)
    (hl : p.left<t) (hr : t<p.right) :
    Kuratowski.ConvexRoom.OpenSegment (Kuratowski.ConvexRoom.parabola p.left)
      (Kuratowski.ConvexRoom.parabola p.right) (p.point t) :=
  (Kuratowski.ConvexRoom.openSegment_parabola_iff p.proper _).mpr ⟨hl,hr,rfl⟩

noncomputable def ofGeneric {n : Nat} {p : Fin n → ℝ} (hP : StrictMono p)
    (H : ℝ) (high : ∀ i, (p i)^2<H) (e : GenericRoom.Chord n) : Chord H :=
  ⟨p e.1.1,p e.1.2,hP e.2,high e.1.1,high e.1.2⟩

/-- Distinct old chord events in a triple-free placed room never share a
root. Two coincident roots would be precisely one forbidden simultaneous
interior intersection with the new chord, by the already proved OpenSegment
membership and *without* assuming disjoint ranges of their parameters. -/
theorem generic_roots_separate {n : Nat} {p : Fin n → ℝ} (hP : StrictMono p)
    (hTriple : GenericRoom.NoTriple p) (H : ℝ) (high : ∀ i, (p i)^2<H)
    (e : GenericRoom.Chord n) (old : I → GenericRoom.Chord n)
    (hinj : Function.Injective old)
    (hPorts : ∀ i, e.1.1 ≠ (old i).1.1 ∧ e.1.1 ≠ (old i).1.2) :
    let a := ofGeneric hP H high e
    let b := fun i => ofGeneric hP H high (old i)
    let d := a.geometry b (fun i => ⟨fun h => (hPorts i).1 (hP.injective h),
      fun h => (hPorts i).2 (hP.injective h)⟩)
    ∀ i j, i ≠ j → d.event i → d.event j → d.root i ≠ d.root j := by
  intro a b d i j hij hi hj eq
  have H1 := a.both_open_segments_at_event b _ i hi
  have H2 := a.both_open_segments_at_event b _ j hj
  have E1 : GenericRoom.OnChord p e (a.point (d.root i)) := a.on_original _ H1.1 H1.2.1
  have E2 : GenericRoom.OnChord p (old i) (a.point (d.root i)) := by
    have R := (b i).on_original _ H1.2.2.1 H1.2.2.2.1
    exact H1.2.2.2.2.symm ▸ R
  have E3 : GenericRoom.OnChord p (old j) (a.point (d.root i)) := by
    have R := (b j).on_original _ H2.2.2.1 H2.2.2.2.1
    rw [eq]
    exact H2.2.2.2.2.symm ▸ R
  have hE (i : I) : e ≠ old i := fun hs => (hPorts i).1 (congrArg (fun c : GenericRoom.Chord n => c.1.1) hs)
  exact hTriple e (old i) (old j) (hE i) (fun h => hij (hinj h)) (hE j).symm _ E1 E2 E3


theorem ordered_events_exists (want : I → Prop) (key : I → ℝ)
    (enumeration : List I) (hn : enumeration.Nodup) (hFull : ∀ i, i ∈ enumeration)
    (hSep : ∀ i j, i ≠ j → want i → want j → key i ≠ key j) :
    ∃ events : List I, events.Nodup ∧ (∀ i, i∈events ↔ want i) ∧
      events.Pairwise (fun i j => key i<key j) := by
  classical
  let input := enumeration.filter (fun i => decide (want i))
  let cmp := fun a b => decide (key a ≤ key b)
  let output := input.mergeSort cmp
  have P : output.Perm input := List.mergeSort_perm _ _
  have N : output.Nodup := P.symm.nodup (List.filter_sublist.nodup hn)
  have mem (i : I) : i∈output ↔ want i := by
    rw [P.mem_iff]
    simp [input,hFull]
  have sort : output.Pairwise (fun a b => key a ≤ key b) := by
    simpa [output,cmp] using List.pairwise_mergeSort (le:=cmp)
      (fun a b c hab hbc => by
        simp only [cmp,decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
        exact le_total (key a) (key b)) input
  refine ⟨output,N,mem,List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  have hLe := List.pairwise_iff_getElem.mp sort i j hi hj hij
  have ne : output[i] ≠ output[j] := fun he => (ne_of_lt hij) ((List.Nodup.getElem_inj N).mp he)
  exact lt_of_le_of_ne hLe (hSep _ _ ne ((mem _).mp (List.getElem_mem hi)) ((mem _).mp (List.getElem_mem hj)))

/-- The actual, fixed, triple-free room gives the exact affine geometric
input and the literal list of crossing events. The no-triple guarantee is
the constructive GenericRoom no-triple property, not a count premise. -/
theorem generic_cut_geometry {n m : Nat} {p : Fin n → ℝ} (hP : StrictMono p)
    (hTriple : GenericRoom.NoTriple p) (H : ℝ) (high : ∀ i, (p i)^2<H)
    (e : GenericRoom.Chord n) (old : Fin m → GenericRoom.Chord n)
    (hinj : Function.Injective old)
    (hPorts : ∀ i, e.1.1 ≠ (old i).1.1 ∧ e.1.1 ≠ (old i).1.2) :
    let a := ofGeneric hP H high e
    let b := fun i => ofGeneric hP H high (old i)
    let d := a.geometry b (fun i => ⟨fun h => (hPorts i).1 (hP.injective h),
      fun h => (hPorts i).2 (hP.injective h)⟩)
    ∃ events : List (Fin m), events.Nodup ∧ (∀ i, i∈events ↔ d.event i) ∧
      events.Pairwise (fun i j => d.root i < d.root j) := by
  intro a b d
  exact ordered_events_exists d.event d.root (List.finRange m) (List.nodup_finRange _) List.mem_finRange
    (generic_roots_separate hP hTriple H high e old hinj hPorts)

end Kuratowski.ParabolaCut
#print axioms Kuratowski.ParabolaCut.Chord.geometry
#print axioms Kuratowski.ParabolaCut.Chord.both_open_segments_at_event

#print axioms Kuratowski.ParabolaCut.generic_roots_separate

#print axioms Kuratowski.ParabolaCut.generic_cut_geometry
