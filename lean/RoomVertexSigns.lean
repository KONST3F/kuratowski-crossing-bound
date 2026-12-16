
import ParabolaCut

/-! Local certificate identifying the two newly reserved crossing darts
with actual adjacent convex sign cells. Together with the finite
crossing-turn word, it fixes the physical side of each reserved slot. -/
namespace Kuratowski.RoomVertexSigns

open RoomEuler RoomSignGeometry RoomCut

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I] [DecidableEq I]

noncomputable def plusSign (old : I → AffineScalar E) (x v : E) (i : I) (j : I) : Bool :=
  if j=i then decide (0<(old i).linear v) else decide (0<(old j).value x)

def relaxedCell (P : Set E) (old : I → AffineScalar E) (i : I)
    (s : I → Bool) : Set E :=
  P ∩ ⋂ j, if j=i then Set.univ else side (old j) (s j)

theorem relaxedCell_open (P : Set E) (hP : IsOpen P) (old : I → AffineScalar E)
    (i : I) (s : I → Bool) : IsOpen (relaxedCell P old i s) := by
  apply hP.inter
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : j=i
  · simp [h]
  · simpa only [h,ite_false] using side_open (old j) (s j)

theorem strictSideSign (g : AffineScalar E) (x : E) (hn : g.value x ≠ 0) :
    x ∈ side g (decide (0<g.value x)) := by
  by_cases h : 0<g.value x
  · simp [side,h]
  · have H : g.value x<0 := lt_of_le_of_ne (le_of_not_gt h) hn
    simp [side,h,H]

omit [Finite I] in
theorem relaxedCell_at_crossing (P : Set E) (old : I→AffineScalar E)
    (x v : E) (hx : x∈P) (i : I) (hn : ∀ j, j≠i → (old j).value x ≠ 0) :
    x ∈ relaxedCell P old i (plusSign old x v i) := by
  refine ⟨hx,Set.mem_iInter.mpr ?_⟩
  intro j
  by_cases h : j=i
  · simp [h]
  · simpa only [h,ite_false,plusSign] using strictSideSign (old j) x (hn j h)

theorem local_crossing_sign_cells (P : Set E) (hP : IsOpen P) (old : I→AffineScalar E)
    (x v : E) (hx : x∈P) (i : I)
    (hi : (old i).value x=0) (hTrans : (old i).linear v ≠ 0)
    (hn : ∀ j, j≠i → (old j).value x ≠ 0) :
    ∃ eps : ℝ, 0<eps ∧ ∀ t : ℝ, 0<t → t<eps →
      x + t • v ∈ cell P old (plusSign old x v i) ∧
      x + (-t) • v ∈ cell P old (flip (plusSign old x v i) i) := by
  let S := plusSign old x v i
  have H := relaxedCell_at_crossing P old x v hx i hn
  obtain ⟨eps,he,hSmall⟩ := open_has_small_step _ (relaxedCell_open P hP old i S) H v
  refine ⟨eps,he,fun t ht hT => ?_⟩
  have Hpos : x+t • v ∈ relaxedCell P old i S := hSmall _ (by rw [abs_of_pos ht]; exact hT)
  have Hneg : x+(-t) • v ∈ relaxedCell P old i S := hSmall _ (by rw [abs_neg,abs_of_pos ht]; exact hT)
  have evalP : (old i).value (x+t • v)=t*(old i).linear v := by rw [(old i).step,hi,zero_add]
  have evalN : (old i).value (x+(-(t • v)))=(-t)*(old i).linear v := by
    rw [← neg_smul,(old i).step,hi,zero_add]
  constructor
  · refine ⟨Hpos.1,Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hj : j=i
    · subst j
      obtain (hn | hp) := lt_or_gt_of_ne hTrans
      · have K := mul_neg_of_pos_of_neg ht hn
        simp [plusSign,side,not_lt_of_gt hn,evalP,K]
      · have K := mul_pos ht hp
        simp [plusSign,side,hp,evalP,K]
    · have hJ := Set.mem_iInter.mp Hpos.2 j
      simpa only [hj,ite_false] using hJ
  · refine ⟨Hneg.1,Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hj : j=i
    · subst j
      obtain (hn | hp) := lt_or_gt_of_ne hTrans
      · have K := mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hn
        have he' : flip (plusSign old x v i) i i = true := by simp [plusSign,not_lt_of_gt hn]
        rw [he',side_true_iff,neg_smul,evalN]
        exact K
      · have K := mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hp
        have he' : flip (plusSign old x v i) i i = false := by simp [plusSign,hp]
        rw [he',side_false_iff,neg_smul,evalN]
        exact K
    · have hJ := Set.mem_iInter.mp Hneg.2 j
      change x+(-t) • v ∈ side (old j) (flip S i j)
      simpa only [hj,ite_false,flip_else S hj] using hJ

/-- Apply the local certificate at an actual interior root of the new chord.
Distinct event roots entail off-line conditions for *every* other old
affine constraint, including non-crossed lines. -/
theorem actual_crossing_sign_cells (d : Geometry E I) (i : I) (he : d.event i)
    (hSep : ∀ j, j≠i → d.event j → d.root j ≠ d.root i) :
    let x := d.origin + (d.root i) • d.along
    let s := plusSign d.oldLine x d.along i
    ∃ eps : ℝ, 0<eps ∧ ∀ t : ℝ, 0<t → t<eps →
      x+t • d.along ∈ cell d.room d.oldLine s ∧
      x+(-t) • d.along ∈ cell d.room d.oldLine (flip s i) := by
  intro x s
  have hx := (d.through (d.root i) he.2.1 he.2.2).1
  have hi := (d.zero_iff_inside_root i he.2.1 he.2.2).mpr ⟨he,rfl⟩
  apply local_crossing_sign_cells d.room d.roomOpen d.oldLine x d.along hx i hi he.1
  intro j hn hz
  have K := (d.zero_iff_inside_root j he.2.1 he.2.2).mp hz
  exact hSep j hn K.1 K.2.symm

/-- For actual parabola chords directed in increasing horizontal coordinate,
the sign of the old line on the new tangent is exactly its oriented
two-dimensional determinant. This ties the sign certificate to the
clockwise/counterclockwise choice of the rotation, not an arbitrary label. -/
theorem parabola_det_sign {H : ℝ} (old current : ParabolaCut.Chord H) :
    old.line.linear (1,current.left+current.right) =
      (1:ℝ)*(current.left+current.right)-(old.left+old.right)*1 := by
  simp [ParabolaCut.Chord.line]

end Kuratowski.RoomVertexSigns
#print axioms Kuratowski.RoomVertexSigns.actual_crossing_sign_cells
#print axioms Kuratowski.RoomVertexSigns.parabola_det_sign
