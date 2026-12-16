
import DartOwnership
import AffineSubdivision

/-! A geometric induction invariant: each stored oriented boundary dart
supports its open cell on its strict left. It yields the actual turn
conditions at new chord slots from membership of a nearby point of the
same chord piece. The invariant is preserved by real subdivisions and by
the signed insertion output. -/
namespace Kuratowski.DartInterior

open DartSignRun ParabolaCut SignedRoom RoomSignGeometry SignCutAssembly

def leftOf (e : Segment Plane) (x : Plane) : Prop :=
  0<det (e.finish-e.start) (x-e.start)

noncomputable def Segment.restrictBetween (e : Segment Plane) (a b : ℝ) : Segment Plane :=
  ⟨e.at a,e.at b⟩

theorem Segment.restrict_det (e : Segment Plane) (a b : ℝ) (x : Plane) :
    det ((e.at b)-(e.at a)) (x-e.at a) =
      (b-a)*det (e.finish-e.start) (x-e.start) := by
  simp only [det,Segment.at,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Segment.restrict_left_iff (e : Segment Plane) (a b : ℝ) (h : a<b) (x : Plane) :
    leftOf (Segment.restrictBetween e a b) x ↔ leftOf e x := by
  change 0<det (e.at b-e.at a) (x-e.at a) ↔ _
  rw [Segment.restrict_det]
  exact ⟨fun h₀ => pos_of_mul_pos_right h₀ (sub_pos.mpr h).le,
    fun h₁ => mul_pos (sub_pos.mpr h) h₁⟩

theorem Chord.point_translate {H : ℝ} (p : Chord H) (a b : ℝ) :
    p.point b=p.point a+(b-a) • (1,p.left+p.right) := by
  apply Prod.ext
  · simp [Chord.point]
  · simp only [Chord.point,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem Chord.segment_det {H : ℝ} (p : Chord H) (a b : ℝ) (x : Plane) :
    det (p.point b-p.point a) (x-p.point a) = (b-a)*p.line.value x := by
  rw [p.line_value]
  simp only [det,Chord.point,Prod.fst_sub,Prod.snd_sub]
  ring

theorem Chord.forward_support {H : ℝ} (p : Chord H) (a b : ℝ) (h : a<b) (x : Plane) :
    leftOf ⟨p.point a,p.point b⟩ x ↔ 0<p.line.value x := by
  change 0<det (p.point b-p.point a) (x-p.point a) ↔ _
  rw [Chord.segment_det]
  exact ⟨fun h₀ => pos_of_mul_pos_right h₀ (sub_pos.mpr h).le,
    fun h₁ => mul_pos (sub_pos.mpr h) h₁⟩

theorem Chord.backward_support {H : ℝ} (p : Chord H) (a b : ℝ) (h : b<a) (x : Plane) :
    leftOf ⟨p.point a,p.point b⟩ x ↔ p.line.value x<0 := by
  change 0<det (p.point b-p.point a) (x-p.point a) ↔ _
  rw [Chord.segment_det]
  constructor
  · intro hx
    obtain (⟨ha,hb⟩ | ⟨ha,hb⟩) := mul_pos_iff.mp hx
    · exfalso
      linarith
    · exact hb
  · intro hx
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) hx

/-- At the actual right boundary event on an open segment of the new line,
a prior point of that same chord piece is an interior-left witness. -/
theorem inside_turn_right_of_chord_sample {H : ℝ} (p : Chord H) (e : Segment Plane)
    (a b : ℝ) (ha : a<b) (hB : e.start=p.point b)
    (hOld : leftOf e (p.point a)) : InsideTurn p e true := by
  refine ⟨hB.symm ▸ p.point_value b,b-a,sub_pos.mpr ha,?_⟩
  have K : p.point a-e.start = (-(b-a)) • (1,p.left+p.right) := by
    rw [hB,Chord.point_translate p b a]
    rw [add_sub_cancel_left,neg_sub]
  simpa only [ite_true,K,leftOf] using hOld

/-- At the actual left boundary event the later point of the new chord
provides the interior-left witness. -/
theorem inside_turn_left_of_chord_sample {H : ℝ} (p : Chord H) (e : Segment Plane)
    (a b : ℝ) (ha : a<b) (hA : e.start=p.point a)
    (hOld : leftOf e (p.point b)) : InsideTurn p e false := by
  refine ⟨hA.symm ▸ p.point_value a,b-a,sub_pos.mpr ha,?_⟩
  have K : p.point b-e.start = (b-a) • (1,p.left+p.right) := by
    rw [hA,Chord.point_translate p a b]
    rw [add_sub_cancel_left]
  simpa only [Bool.false_eq_true,ite_false,K,leftOf] using hOld

variable {D S : Type}

/-- Ordinary inherited dart: the actual oriented physical subsegment
of one original dart, not merely a parallel vector or an old edge label. -/
def OrientedRestriction (small large : Segment Plane) : Prop :=
  ∃ a b : ℝ, a<b ∧ small=Segment.restrictBetween large a b

theorem OrientedRestriction.left_iff {small large : Segment Plane}
    (h : OrientedRestriction small large) (x : Plane) : leftOf small x ↔ leftOf large x := by
  obtain ⟨a,b,ha,rfl⟩ := h
  exact Segment.restrict_left_iff large a b ha x

/-- All pieces produced by the actual affine subdivider have the original
orientation, and each occurs on the original straight segment. -/
theorem affine_subpieces_restrict (g : AffineScalar Plane) (e : Segment Plane)
    (f : Segment Plane) (hf : f∈AffineSubdivision.subdivide g e) :
    OrientedRestriction f e := by
  by_cases h : AffineSubdivision.opposite (g.value e.start) (g.value e.finish)
  · have H := AffineSubdivision.root_inside g e h
    simp only [AffineSubdivision.subdivide,h,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at hf
    obtain (rfl | rfl) := hf
    · refine ⟨0,_,H.1,?_⟩
      simp [Segment.restrictBetween,AffineSubdivision.takeFirst,Segment.at]
    · refine ⟨_,1,H.2.1,?_⟩
      simp [Segment.restrictBetween,AffineSubdivision.takeLast,Segment.at]
  · simp only [AffineSubdivision.subdivide,h,ite_false,List.mem_singleton] at hf
    subst f
    refine ⟨0,1,by norm_num,?_⟩
    simp [Segment.restrictBetween,Segment.at]

def SupportBook (shape : S→Set Plane) (physical : D→Segment Plane)
    (faces : List (S×List D)) : Prop :=
  ∀ s w, (s,w)∈faces → ∀ d∈w, ∀ x∈shape s, leftOf (physical d) x

def restrictionMap (oldPhysical current : D→Segment Plane) (parent : D→D) (d : D) : Prop :=
  OrientedRestriction (current d) (oldPhysical (parent d))

/-- Preserve support on every oriented subedge by direct geometry, with
computed old face words used unchanged. This allows multiple reservations
on one adjacent face but never claims an inserted pending half-edge is an
ordinary old boundary segment. -/
theorem inherited_edge_support
    (shape : S→Set Plane) (physOld phys : D→Segment Plane)
    (faces : List (S×List D)) (h : SupportBook shape physOld faces)
    {s : S} {w : List D} (hw : (s,w)∈faces)
    (oldDart : D) (ho : oldDart∈w) (d : D)
    (hd : OrientedRestriction (phys d) (physOld oldDart)) {x : Plane} (hx : x∈shape s) :
    leftOf (phys d) x :=
  (hd.left_iff x).mpr (h _ _ hw oldDart ho x hx)

noncomputable def refinedShape {H : ℝ} (p : Chord H) (shape : S→Set Plane) (s : S×Bool) : Set Plane :=
  shape s.1 ∩ side p.line s.2

/-- The newly emitted boundary words carry genuine supporting darts. Each
ordinary emitted dart is an oriented subdivision of its original side;
each new dart is the actual between-parameters chord segment in the
orientation specified by its new signed face. Neither output support nor
dart adjacency is assumed. -/
theorem support_after_insert {H : ℝ} (p : Chord H) (shape : S→Set Plane)
    (physOld phys : D→Segment Plane)
    (oldFaces : List (S×List D)) (edits : List (Clip D S))
    (hOld : SupportBook shape physOld oldFaces)
    [DecidableEq D] (hN : (words (inputSigned edits)).flatten.Nodup)
    (hProv : ∀ e∈edits, ∀ d∈e.raw.before,
      (∀ bit, ¬ e.newOriented d bit) →
      ∃ (w : List D) (old : D), (e.oldLabel,w)∈oldFaces ∧ old∈w ∧
        OrientedRestriction (phys d) (physOld old))
    (hNew : ∀ e∈edits, ∀ d bit, e.newOriented d bit →
      ∃ a b : ℝ, phys d = ⟨p.point a,p.point b⟩ ∧ (if bit then a<b else b<a)) :
    SupportBook (refinedShape p shape) phys (outputSigned p phys edits) := by
  intro s w hw d hd x hx
  obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hw
  have H := e.old_label_retained p phys (s,w) hf
  by_cases hN : ∃ bit, e.newOriented d bit
  · obtain ⟨bit,hb⟩ := hN
    have hTag : (d,bit)∈DartOwnership.allTags edits :=
      List.mem_flatMap.mpr ⟨e,he,(DartOwnership.clipTag_iff e d bit).mpr hb⟩
    obtain ⟨eFace,hEF,hD,hBit⟩ := DartOwnership.allTags_reserve_has_output p phys edits d bit hTag
    have HN : (words (outputSigned p phys edits)).flatten.Nodup := by
      rw [erase_input] at hN
      rw [erase_output]
      exact (RoomBoundary.book_darts (edits.map Clip.raw)).nodup hN
    have eqFace : eFace=(s,w) := DartOwnership.owner_unique_face _ HN hEF hw d hD hd
    have Hbit : bit=s.2 := hBit.symm.trans (congrArg (fun q => q.1.2) eqFace)
    have hb' : e.newOriented d s.2 := Hbit ▸ hb
    obtain ⟨a,b,heq,ho⟩ := hNew e he d s.2 hb'
    rw [heq]
    have K := hx.2
    cases hs : s.2
    · exact (Chord.backward_support p a b (by simpa only [hs,Bool.false_eq_true,ite_false] using ho) x).mpr
        (by rwa [hs,RoomCut.side_false_iff] at K)
    · exact (Chord.forward_support p a b (by simpa only [hs,ite_true] using ho) x).mpr
        (by rwa [hs,RoomCut.side_true_iff] at K)
  · obtain ⟨ww,old,hw₀,hm,ho⟩ := hProv e he d (H.2 d hd)
      (fun bit hh => hN ⟨bit,hh⟩)
    exact inherited_edge_support shape physOld phys oldFaces hOld hw₀ old hm d ho
      (H.1.symm ▸ hx.1)

end Kuratowski.DartInterior

#print axioms Kuratowski.DartInterior.affine_subpieces_restrict
#print axioms Kuratowski.DartInterior.support_after_insert
