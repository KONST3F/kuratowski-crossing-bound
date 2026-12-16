
import ParabolaCut

/-! Half-space signs of actual boundary portions in a chord insertion.
The sign is read from the midpoint of each noncut oriented segment; it is
not an assigned face flag. Open edge segments cut at every old-line
intersection, so along a boundary run only the reserved cut slots can
separate distinct signs. -/
namespace Kuratowski.DartSignRun

open RoomSignGeometry
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Segment (E : Type) where
  start : E
  finish : E

def Segment.at (e : Segment E) (t : ℝ) : E :=
  (1-t) • e.start + t • e.finish

noncomputable def Segment.mid (e : Segment E) : E := e.at (1/2)

def Segment.openOff (g : AffineScalar E) (e : Segment E) : Prop :=
  ∀ t : ℝ, 0<t → t<1 → g.value (e.at t) ≠ 0

noncomputable def sign (g : AffineScalar E) (x : E) : Bool :=
  decide (0<g.value x)

noncomputable def Segment.midSign (g : AffineScalar E) (e : Segment E) : Bool :=
  sign g e.mid

theorem Segment.value_at (g : AffineScalar E) (e : Segment E) (t : ℝ) :
    g.value (e.at t)=(1-t)*g.value e.start+t*g.value e.finish :=
  g.mixture e.start e.finish (1-t) t (by ring)

theorem Segment.open_cross_of_opposite (g : AffineScalar E) (e : Segment E)
    (hs : g.value e.start < 0) (hf : 0 < g.value e.finish) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ g.value (e.at t)=0 := by
  let t := -(g.value e.start)/(g.value e.finish-g.value e.start)
  have hD : 0<g.value e.finish-g.value e.start := by linarith
  have ht : 0<t := div_pos (by linarith) hD
  have hu : t<1 := (div_lt_one hD).mpr (by linarith)
  refine ⟨t,ht,hu,?_⟩
  have H : t*(g.value e.finish-g.value e.start) = -g.value e.start :=
    div_mul_cancel₀ _ (ne_of_gt hD)
  rw [e.value_at]
  nlinarith

theorem Segment.open_cross_of_reverse (g : AffineScalar E) (e : Segment E)
    (hs : 0 < g.value e.start) (hf : g.value e.finish < 0) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ g.value (e.at t)=0 := by
  obtain ⟨t,ht,hu,h⟩ := (Segment.mk e.finish e.start).open_cross_of_opposite g hf hs
  refine ⟨1-t,by linarith,by linarith,?_⟩
  rw [Segment.value_at] at h ⊢
  change (1-t)*g.value e.finish+t*g.value e.start=0 at h
  nlinarith

theorem Segment.same_sign_if_no_event (g : AffineScalar E) (e : Segment E) (ho : e.openOff g)
    (hs : g.value e.start≠0) (hf : g.value e.finish≠0) :
    sign g e.start = sign g e.finish := by
  obtain (h1 | h1) := lt_or_gt_of_ne hs <;> obtain (h2 | h2) := lt_or_gt_of_ne hf
  · simp [sign,not_lt_of_gt h1,not_lt_of_gt h2]
  · obtain ⟨t,ht,hu,h⟩ := e.open_cross_of_opposite g h1 h2
    exact (ho _ ht hu h).elim
  · obtain ⟨t,ht,hu,h⟩ := e.open_cross_of_reverse g h1 h2
    exact (ho _ ht hu h).elim
  · simp [sign,h1,h2]

noncomputable def Segment.initialHalf (e : Segment E) : Segment E := ⟨e.start,e.mid⟩

noncomputable def Segment.finalHalf (e : Segment E) : Segment E := ⟨e.mid,e.finish⟩

theorem Segment.initialHalf_openOff (g : AffineScalar E) (e : Segment E)
    (ho : e.openOff g) : (e.initialHalf).openOff g := by
  intro t ht hu
  have H := ho (t/2) (by linarith) (by linarith)
  rw [Segment.value_at] at H ⊢
  change (1-t)*g.value e.start+t*g.value (e.at (1/2)) ≠ 0
  rw [Segment.value_at]
  intro hz
  apply H
  nlinarith

theorem Segment.finalHalf_openOff (g : AffineScalar E) (e : Segment E)
    (ho : e.openOff g) : (e.finalHalf).openOff g := by
  intro t ht hu
  have H := ho ((1+t)/2) (by linarith) (by linarith)
  rw [Segment.value_at] at H ⊢
  change (1-t)*g.value (e.at (1/2))+t*g.value e.finish ≠ 0
  rw [Segment.value_at]
  intro hz
  apply H
  nlinarith

theorem Segment.mid_nonzero (g : AffineScalar E) (e : Segment E) (ho : e.openOff g) :
    g.value e.mid ≠ 0 := ho _ (by norm_num) (by norm_num)

/-- A segment joined to an already known, nonzero vertex inherits its sign.
The other endpoint can be exactly on the cut, e.g. a reserved chord dart. -/
theorem Segment.mid_sign_from_start (g : AffineScalar E) (e : Segment E) (ho : e.openOff g)
    (h : g.value e.start≠0) : e.midSign g=sign g e.start :=
  ((e.initialHalf).same_sign_if_no_event g (e.initialHalf_openOff g ho) h (e.mid_nonzero g ho)).symm

theorem Segment.mid_sign_from_end (g : AffineScalar E) (e : Segment E) (ho : e.openOff g)
    (h : g.value e.finish≠0) : e.midSign g=sign g e.finish :=
  (e.finalHalf).same_sign_if_no_event g (e.finalHalf_openOff g ho) (e.mid_nonzero g ho) h

/-- Propagate the same half-space bit around an actual boundary run until
the next reserved chord slot. This theorem uses no sign-equality premise
on successive darts: it follows from the actual endpoints and zero
exclusion on open subdivided physical edges. -/
theorem Segment.propagate_midSigns (g : AffineScalar E) (physical : D → Segment E)
    (root : D) (tail : List D)
    (hOpen : ∀ d ∈ root::tail, (physical d).openOff g)
    (hChain : (root::tail).IsChain (fun a b =>
      (physical a).finish = (physical b).start ∧ g.value (physical a).finish ≠ 0)) :
    ∀ d ∈ root::tail, (physical d).midSign g = (physical root).midSign g := by
  induction tail generalizing root with
  | nil =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    rfl
  | cons u us ih =>
    have H := List.isChain_cons_cons.mp hChain
    intro d hd
    obtain (rfl | htail) := List.mem_cons.mp hd
    · rfl
    · have hJ : g.value (physical u).start ≠0 := H.1.1 ▸ H.1.2
      have hU := (physical u).mid_sign_from_start g (hOpen u (List.mem_cons_of_mem _ List.mem_cons_self)) hJ
      have hR := (physical root).mid_sign_from_end g (hOpen _ List.mem_cons_self) H.1.2
      exact (ih u (fun d hd => hOpen _ (List.mem_cons_of_mem _ hd)) H.2 d htail).trans
        (hU.trans ((congrArg (sign g) H.1.1).symm.trans hR.symm))

section Plane
open ParabolaCut

def det (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

theorem det_swap (u v : Plane) : det u v= -det v u := by unfold det; ring

theorem det_smul_right (u v : Plane) (δ : ℝ) : det u (δ • v)=δ*det u v := by
  simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem det_along (p : Chord H) (u : Plane) :
    det (1,p.left+p.right) u=p.line.linear u := by
  simp [det,Chord.line]

/-- At the terminal cut slot B, the incoming chord portion B−δv lies
inside the old cell, on the left of the old CCW edge u. Therefore the
first outgoing boundary portion on the following arc is on the positive
side of the oriented new chord. -/
theorem positive_seed_from_actual_turn (p : Chord H) (u B : Plane)
    (δ t : ℝ) (hd : 0<δ) (ht : 0<t) (hB : p.line.value B=0)
    (hInside : 0<det u ((-δ) • (1,p.left+p.right))) :
    0 < p.line.value (B+t • u) := by
  rw [det_smul_right,det_swap u,det_along p u] at hInside
  have H : 0 < p.line.linear u := by
    have H1 : 0 < δ * p.line.linear u := by nlinarith
    exact pos_of_mul_pos_right H1 hd.le
  rw [p.line.step,hB,zero_add]
  exact mul_pos ht H

/-- At the initial cut slot A, the outgoing chord portion A+δv lies
inside the old cell, on the left of the old CCW edge u. The first
outgoing boundary portion on the opposite arc is negative. -/
theorem negative_seed_from_actual_turn (p : Chord H) (u A : Plane)
    (δ t : ℝ) (hd : 0<δ) (ht : 0<t) (hA : p.line.value A=0)
    (hInside : 0<det u (δ • (1,p.left+p.right))) :
    p.line.value (A+t • u) < 0 := by
  rw [det_smul_right,det_swap u,det_along p u] at hInside
  have H : 0 < -p.line.linear u := pos_of_mul_pos_right hInside hd.le
  rw [p.line.step,hA,zero_add]
  exact mul_neg_of_pos_of_neg ht (neg_pos.mp H)

end Plane
end Kuratowski.DartSignRun

#print axioms Kuratowski.DartSignRun.Segment.propagate_midSigns
#print axioms Kuratowski.DartSignRun.positive_seed_from_actual_turn
#print axioms Kuratowski.DartSignRun.negative_seed_from_actual_turn
