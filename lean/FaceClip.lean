
import ClipCyclic

/-! A real signed clip preserves frontier-by-directed-darts, rather than
assuming a fresh polygon or a fresh hull after cutting. Ordinary outputs are
the literal emitted pieces; the new side is the real segment between the
two supporting contacts. -/
namespace Kuratowski.FaceClip

open DartSignRun DartInterior ParabolaCut BoundaryEmitter RoomSignGeometry
open ClipFrontier ClipRetain SignedRoom FaceHull AffineSubdivision
variable {D S : Type}

def coversBy (physical : D→Segment Plane) (w : List D) (x : Plane) : Prop :=
  ∃ d∈w, ∃ t : ℝ, 0≤t ∧ t≤1 ∧ x=(physical d).at t

theorem coversBy_hull (physical : D→Segment Plane) (w : List D)
    (hC : DartContactCount.Cyclic (ClipCyclic.linked physical) w) {x : Plane}
    (h : coversBy physical w x) : x∈convexHull ℝ (vertexCloud physical w) := by
  obtain ⟨d,hd,t,ht,hT,rfl⟩ := h
  obtain ⟨q,hq,he⟩ := ClipCyclic.frontier_piece_end_is_vertex physical w hC d hd
  have P₁ : (physical d).start∈vertexCloud physical w := ⟨d,hd,rfl⟩
  have P₂ : (physical d).finish∈vertexCloud physical w := ⟨q,hq,he.symm⟩
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ P₁) (subset_convexHull ℝ _ P₂)
    (by linarith : 0≤1-t) ht (by ring : 1-t+t=1)

theorem chord_point_on_forward {H : ℝ} (p : Chord H) (a b t : ℝ) (h : a<b)
    (ht : a≤t) (hT : t≤b) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ p.point t=(Segment.mk (p.point a) (p.point b)).at r := by
  let r := (t-a)/(b-a)
  have hD := sub_pos.mpr h
  have HR : r*(b-a)=t-a := div_mul_cancel₀ _ (ne_of_gt hD)
  have M : (1-r)*a+r*b=t := by nlinarith
  refine ⟨r,div_nonneg (sub_nonneg.mpr ht) hD.le,(div_le_one hD).mpr (by linarith),?_⟩
  apply Prod.ext
  · exact M.symm
  · simp only [Chord.point,Segment.at,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    rw [← M]
    ring

theorem chord_point_on_backward {H : ℝ} (p : Chord H) (a b t : ℝ) (h : a<b)
    (ht : a≤t) (hT : t≤b) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ p.point t=(Segment.mk (p.point b) (p.point a)).at r := by
  obtain ⟨r,hR,hU,hE⟩ := chord_point_on_forward p a b t h ht hT
  refine ⟨1-r,by linarith,by linarith,?_⟩
  rw [hE]
  have H' : (1-(1-r):ℝ)=r := by ring
  simp only [Segment.at,H',add_comm]

theorem Clip.output_unique_by_bit {H : ℝ} (p : Chord H) (phys : D→Segment Plane)
    (e : Clip D S) (f g : ((S×Bool)×List D))
    (hf : f∈e.newSigned p phys) (hg : g∈e.newSigned p phys) (h : f.1.2=g.1.2) : f=g := by
  cases e with
  | keep s a t =>
    exact (List.mem_singleton.mp hf).trans (List.mem_singleton.mp hg).symm
  | cut s a b l ls r rs =>
    obtain (hF | hF) := List.mem_cons.mp hf <;> obtain (hG | hG) := List.mem_cons.mp hg
    · exact hF.trans hG.symm
    · rw [hF,List.mem_singleton.mp hG] at h
      contradiction
    · rw [List.mem_singleton.mp hF,hG] at h
      contradiction
    · exact (List.mem_singleton.mp hF).trans (List.mem_singleton.mp hG).symm

/-- This is the actual substitution rule for strict old boundary points.
Their emitted oriented subpieces go into the one stored output face with
the correct computed sign, not just into some future geometric polygon. -/
theorem literal_retained_boundary
    {H : ℝ} (p : Chord H) (oldPhys phys : D→Segment Plane) (oldWord : List D)
    (e : Clip D S) (hGeom : e.geometric p phys)
    (hNoOverlap : ∀ d∈oldWord, p.line.value (oldPhys d).start≠0 ∨ p.line.value (oldPhys d).finish≠0)
    (hEmit : ∀ old∈oldWord, ∀ ss∈subdivide p.line (oldPhys old), ∃ d∈e.raw.before,
      phys d=ss ∧ (∀ b, ¬ e.newOriented d b))
    (f : ((S×Bool)×List D)) (hf : f∈e.newSigned p phys) {x : Plane}
    (hX : coversBy oldPhys oldWord x) (hSide : x∈side p.line f.1.2) :
    coversBy phys f.2 x := by
  obtain ⟨old,ho,t,ht,hT,rfl⟩ := hX
  have hValue : p.line.value ((oldPhys old).at t) ≠ 0 := by
    cases hp : f.1.2
    · rw [hp,RoomCut.side_false_iff] at hSide
      exact ne_of_lt hSide
    · rw [hp,RoomCut.side_true_iff] at hSide
      exact ne_of_gt hSide
  obtain ⟨ss,hs,u,hu,hU,hAt,hBit⟩ := strict_point_retained p.line (oldPhys old)
    (hNoOverlap old ho) ht hT hValue
  obtain ⟨d,hd,hdEq,hOrd⟩ := hEmit old ho ss hs
  obtain ⟨f',hf',hD,_,hBit'⟩ := ordinary_dart_appears p phys e hGeom d hd hOrd
  have he : f'.1.2=f.1.2 := by
    rw [hBit',hdEq,hBit]
    cases hp : f.1.2
    · rw [hp,RoomCut.side_false_iff] at hSide
      simp [sign,not_lt_of_gt hSide]
    · rw [hp,RoomCut.side_true_iff] at hSide
      simp [sign,hSide]
  have eq : f'=f := Clip.output_unique_by_bit p phys e f' f hf' hf he
  refine ⟨d,eq ▸ hD,u,hu,hU,?_⟩
  rw [hdEq,hAt]

/-- For either genuine signed cut child, the old retained frontier and the
new contact segment together cover every point of the actual new frontier.
The support conditions are on the *old* closed polygon and follow from its
weak-left invariant. -/
theorem literal_cut_frontier {H : ℝ} (p : Chord H) (C : Set Plane) (hC : IsClosed C)
    (oldPhys phys : D→Segment Plane) (oldWord : List D) (e : Clip D S)
    (hGeom : e.geometric p phys)
    (hNoOverlap : ∀ d∈oldWord, p.line.value (oldPhys d).start≠0 ∨ p.line.value (oldPhys d).finish≠0)
    (hEmit : ∀ old∈oldWord, ∀ ss∈subdivide p.line (oldPhys old), ∃ d∈e.raw.before,
      phys d=ss ∧ (∀ b, ¬ e.newOriented d b))
    (hOld : ∀ x∈frontier C, coversBy oldPhys oldWord x)
    (f : ((S×Bool)×List D)) (hf : f∈e.newSigned p phys)
    (L R : Segment Plane) (a b sample : ℝ) (hAB : a<b)
    (ha : det (L.finish-L.start) (p.point a-L.start)=0)
    (hb : det (R.finish-R.start) (p.point b-R.start)=0)
    (h₁ : 0≤det (L.finish-L.start) (p.point b-L.start))
    (h₂ : 0≤det (R.finish-R.start) (p.point a-R.start))
    (hS₁ : leftOf L (p.point sample)) (hS₂ : leftOf R (p.point sample))
    (hW₁ : ∀ x∈C, 0≤det (L.finish-L.start) (x-L.start))
    (hW₂ : ∀ x∈C, 0≤det (R.finish-R.start) (x-R.start))
    (newDart : D) (hNewDart : newDart∈f.2)
    (hNewGeom : phys newDart =
      if f.1.2 then ⟨p.point a,p.point b⟩ else ⟨p.point b,p.point a⟩) :
    ∀ x∈frontier (C ∩ weak p.line f.1.2), coversBy phys f.2 x := by
  have on (x : Plane) (hx : x∈C) (hZero : p.line.value x=0) :
      coversBy phys f.2 x := by
    let t := x.1
    have eq : x=p.point t := on_line_is_point p hZero
    have hl := hW₁ x hx
    have hr := hW₂ x hx
    rw [eq] at hl hr
    have hT := contact_span p L R a b sample t hAB ha hb h₁ h₂ hS₁ hS₂ hl hr
    cases hs : f.1.2 with
    | false =>
      obtain ⟨u,hu,hU,he⟩ := chord_point_on_backward p a b t hAB hT.1 hT.2
      refine ⟨newDart,hNewDart,u,hu,hU,?_⟩
      rw [hNewGeom,hs,eq,he]
      rfl
    | true =>
      obtain ⟨u,hu,hU,he⟩ := chord_point_on_forward p a b t hAB hT.1 hT.2
      refine ⟨newDart,hNewDart,u,hu,hU,?_⟩
      rw [hNewGeom,hs,eq,he]
      rfl
  intro x hx
  have HH := frontier_inter_subset C (weak p.line f.1.2) hx
  rw [hC.closure_eq,(weak_closed _ _).closure_eq] at HH
  obtain (h | h) := HH
  · obtain (hs | hz) := weak_strict_or_zero _ _ h.2
    · exact literal_retained_boundary p oldPhys phys oldWord e hGeom hNoOverlap hEmit f hf (hOld x h.1) hs
    · exact on x (hC.closure_eq ▸ h.1.1) hz
  · exact on x h.1 (frontier_weak_zero _ _ h.2)

end Kuratowski.FaceClip

#print axioms Kuratowski.FaceClip.literal_cut_frontier
