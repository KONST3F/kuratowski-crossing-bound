
import DartSignRun

/-! Literal subdivision at the unique interior zero of the new line on
each old directed segment. In particular open-edge zero exclusion after
subdivision is a theorem, not an incidence condition supplied by the
rotation certificate. -/
namespace Kuratowski.AffineSubdivision

open RoomSignGeometry DartSignRun

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev opposite (a b : ℝ) : Prop := (a<0 ∧ 0<b) ∨ (0<a ∧ b<0)

theorem weighted_zero_opposite (a b t : ℝ) (ht : 0<t) (hu : t<1)
    (hN : a≠0 ∨ b≠0) (hz : (1-t)*a+t*b=0) :
    opposite a b := by
  have HL : 0<1-t := by linarith
  by_cases ha : a<0
  · have hb : 0<b := by
      by_contra hb
      have H1 := mul_neg_of_pos_of_neg HL ha
      have H2 := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hb)
      linarith
    exact Or.inl ⟨ha,hb⟩
  · by_cases hb : b<0
    · have ha' : 0<a := by
        by_contra h
        have H1 := mul_nonpos_of_nonneg_of_nonpos HL.le (le_of_not_gt h)
        have H2 := mul_neg_of_pos_of_neg ht hb
        linarith
      exact Or.inr ⟨ha',hb⟩
    · have HA : 0≤a := le_of_not_gt ha
      have HB : 0≤b := le_of_not_gt hb
      have H1 := mul_nonneg HL.le HA
      have H2 := mul_nonneg ht.le HB
      obtain (hn | hn) := hN
      · have P := mul_pos HL (lt_of_le_of_ne HA hn.symm)
        linarith
      · have P := mul_pos ht (lt_of_le_of_ne HB hn.symm)
        linarith

noncomputable def root (g : AffineScalar E) (e : Segment E) : ℝ :=
  -g.value e.start/(g.value e.finish-g.value e.start)

theorem root_eq (g : AffineScalar E) (e : Segment E) (t : ℝ)
    (h : g.value e.finish≠g.value e.start) (hz : g.value (e.at t)=0) :
    t=root g e := by
  rw [e.value_at] at hz
  rw [root]
  apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
  nlinarith

theorem root_inside (g : AffineScalar E) (e : Segment E)
    (h : opposite (g.value e.start) (g.value e.finish)) :
    0<root g e ∧ root g e<1 ∧ g.value (e.at (root g e))=0 := by
  have hn : g.value e.finish≠g.value e.start := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> intro hx <;> linarith
  obtain ⟨t,ht,hu,hz⟩ : ∃ t, 0<t ∧ t<1 ∧ g.value (e.at t)=0 := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact e.open_cross_of_opposite g h1 h2
    · exact e.open_cross_of_reverse g h1 h2
  have he := root_eq g e t hn hz
  exact he ▸ ⟨ht,hu,hz⟩

def takeFirst (e : Segment E) (t : ℝ) : Segment E := ⟨e.start,e.at t⟩
def takeLast (e : Segment E) (t : ℝ) : Segment E := ⟨e.at t,e.finish⟩

theorem takeFirst_openOff (g : AffineScalar E) (e : Segment E) (t : ℝ)
    (hs : g.value e.start≠0) (hz : g.value (e.at t)=0) :
    (takeFirst e t).openOff g := by
  intro u hu hi he
  rw [Segment.value_at] at he
  change (1-u)*g.value e.start+u*g.value (e.at t)=0 at he
  simp only [hz,mul_zero,add_zero] at he
  exact (mul_ne_zero (ne_of_gt (by linarith)) hs) he

theorem takeLast_openOff (g : AffineScalar E) (e : Segment E) (t : ℝ)
    (he : g.value e.finish≠0) (hz : g.value (e.at t)=0) :
    (takeLast e t).openOff g := by
  intro u hu hi hz'
  rw [Segment.value_at] at hz'
  change (1-u)*g.value (e.at t)+u*g.value e.finish=0 at hz'
  simp only [hz,mul_zero,zero_add] at hz'
  exact (mul_ne_zero (ne_of_gt hu) he) hz'

noncomputable def subdivide (g : AffineScalar E) (e : Segment E) : List (Segment E) :=
  if opposite (g.value e.start) (g.value e.finish) then
    [takeFirst e (root g e),takeLast e (root g e)] else [e]

/-- Every piece of an old edge is honest: its parameter interior has no
remaining cut zero. The only excluded case is supporting the new line
itself (both old endpoint values are zero). -/
theorem subdivision_openOff (g : AffineScalar E) (e : Segment E)
    (h : g.value e.start≠0 ∨ g.value e.finish≠0) :
    ∀ f∈subdivide g e, f.openOff g := by
  intro f hf
  by_cases hs : opposite (g.value e.start) (g.value e.finish)
  · have hz := (root_inside g e hs).2.2
    have Hs : g.value e.start≠0 := by
      rcases hs with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact ne_of_lt h1
      · exact ne_of_gt h1
    have Hf : g.value e.finish≠0 := by
      rcases hs with ⟨_,h2⟩ | ⟨_,h2⟩
      · exact ne_of_gt h2
      · exact ne_of_lt h2
    simp only [subdivide,hs,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at hf
    obtain (rfl | rfl) := hf
    · exact takeFirst_openOff g e _ Hs hz
    · exact takeLast_openOff g e _ Hf hz
  · simp only [subdivide,hs,ite_false,List.mem_singleton] at hf
    subst f
    intro t ht hu hz
    rw [Segment.value_at] at hz
    exact hs (weighted_zero_opposite _ _ _ ht hu h hz)

theorem exists_internal_root_iff_split (g : AffineScalar E) (e : Segment E)
    (h : g.value e.start≠0 ∨ g.value e.finish≠0) :
    (∃ t:ℝ, 0<t ∧ t<1 ∧ g.value (e.at t)=0) ↔
      opposite (g.value e.start) (g.value e.finish) := by
  constructor
  · rintro ⟨t,ht,hu,hz⟩
    rw [Segment.value_at] at hz
    exact weighted_zero_opposite _ _ _ ht hu h hz
  · intro hs
    exact ⟨_,root_inside g e hs⟩

noncomputable def splitEdges (g : AffineScalar E) (es : List (Segment E)) : List (Segment E) :=
  es.filter (fun e => decide (opposite (g.value e.start) (g.value e.finish)))

theorem subdivided_edge_count (g : AffineScalar E) (es : List (Segment E)) :
    (es.flatMap (subdivide g)).length = es.length + (splitEdges g es).length := by
  induction es with
  | nil => rfl
  | cons e rs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    by_cases h : opposite (g.value e.start) (g.value e.finish)
    · simp [subdivide,splitEdges,h]; omega
    · simp [subdivide,splitEdges,h]; omega

/-- Stable endpoint connectivity before inserting any new dart at a joint. -/
theorem subdivision_starts (g : AffineScalar E) (e : Segment E) :
    ((subdivide g e).head?).map Segment.start=some e.start := by
  by_cases h : opposite (g.value e.start) (g.value e.finish) <;> simp [subdivide,h,takeFirst]

theorem subdivision_ends (g : AffineScalar E) (e : Segment E) :
    ((subdivide g e).getLast?).map Segment.finish=some e.finish := by
  by_cases h : opposite (g.value e.start) (g.value e.finish) <;> simp [subdivide,h,takeLast]

end Kuratowski.AffineSubdivision

#print axioms Kuratowski.AffineSubdivision.subdivision_openOff
#print axioms Kuratowski.AffineSubdivision.subdivided_edge_count
