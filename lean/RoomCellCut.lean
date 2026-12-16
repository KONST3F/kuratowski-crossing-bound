import PLCellClosure

/-! Recover the exact two tags and the physical signed result from actual
geometry. For a chamber cut by a chord, the two marker count and the order
of its sample between contacts are consequences, not drawing inputs. -/
namespace Kuratowski.RoomCellCut

open RoomTape RoomTapeClip RoomSignGeometry DartSignRun ParabolaCut DartInterior
open AffineSubdivision BoundaryEmitter DartContact DartContactAssembly DartContactCount
open ClipFrontier SignedRoom PLCellClosure

variable {D S : Type}

theorem reserve_segment (g : AffineScalar Plane) (phys : D→Segment Plane)
    (w : List D) {d : D} {x : Plane} (hm : Atom.reserve d x∈emitBoundary g phys w) :
    d∈w ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ x=(phys d).at t := by
  obtain ⟨d',hd',H⟩ := List.mem_flatMap.mp hm
  let e := phys d'
  change Atom.reserve d x∈emit g d' e at H
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h] at H
    have HH : d=d' ∧ x=e.at (root g e) := by simpa using H
    obtain ⟨rfl,rfl⟩ := HH
    obtain ⟨h0,h1,_⟩ := root_inside g e h
    exact ⟨hd',_,h0.le,h1.le,rfl⟩
  · rw [emit,ite_eq_right h] at H
    by_cases hz : g.value e.start=0
    · rw [ite_eq_left hz] at H
      have hh : d=d' ∧ x=e.start := by simpa using H
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨hd',0,le_rfl,zero_le_one,by simp [e,Segment.at]⟩
    · rw [ite_eq_right hz] at H
      contradiction

theorem mark_in_closed (g : AffineScalar Plane) (phys : D→Segment Plane) (w : List D)
    {C : Set Plane}
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t ∈ C)
    {d : D} {x : Plane} (hm : Atom.reserve d x∈emitBoundary g phys w) : x∈C := by
  obtain ⟨hd,t,ht,hT,rfl⟩ := reserve_segment g phys w hm
  exact onBoundary d hd t ht hT

theorem included_contacts {H : ℝ} (t : Tape D) (p : Chord H) (phys : D→Segment Plane)
    (w : List D) (hRot : RotationOf (emitBoundary p.line phys w) (t.word p)) :
    Atom.reserve t.a (p.point t.left)∈emitBoundary p.line phys w ∧
      Atom.reserve t.b (p.point t.right)∈emitBoundary p.line phys w :=
  ⟨hRot.perm.mem_iff.mpr (by simp [Tape.word]),hRot.perm.mem_iff.mpr (by simp [Tape.word])⟩

theorem sample_between {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D)
    (hRot : RotationOf (emitBoundary p.line phys w) (t.word p))
    (sample : ℝ) (strict : ∀ d∈w,leftOf (phys d) (p.point sample))
    (weakly : ∀ d∈w, ∀ z : ℝ, (Atom.reserve t.a (p.point z)∈emitBoundary p.line phys w ∨
      Atom.reserve t.b (p.point z)∈emitBoundary p.line phys w) →
      0≤det ((phys d).finish-(phys d).start) (p.point z-(phys d).start)) :
    t.left<sample ∧ sample<t.right := by
  obtain ⟨hA,hB⟩ := included_contacts t p phys w hRot
  obtain ⟨ha,hAZ⟩ := reserve_supported_by_old_edge p.line phys w hA
  obtain ⟨hb,hBZ⟩ := reserve_supported_by_old_edge p.line phys w hB
  have P := contact_span p (phys t.a) (phys t.b) t.left t.right sample sample t.proper hAZ hBZ
    (weakly _ ha _ (Or.inr hB)) (weakly _ hb _ (Or.inl hA))
    (strict _ ha) (strict _ hb) (strict _ ha).le (strict _ hb).le
  refine ⟨lt_of_le_of_ne P.1 ?_,lt_of_le_of_ne P.2 ?_⟩
  · intro E
    have HH := strict _ ha
    rw [← E] at HH
    exact (ne_of_gt HH) hAZ
  · intro E
    have HH := strict _ hb
    rw [E] at HH
    exact (ne_of_gt HH) hBZ

structure CutResult {H : ℝ} (p : Chord H) (phys : D→Segment Plane) (w : List D)
    (label : S) (sample : ℝ) where
  tape : Tape D
  rotation : RotationOf (emitBoundary p.line phys w) (tape.word p)
  leftRoot : Atom D Plane
  leftTail : List (Atom D Plane)
  rightRoot : Atom D Plane
  rightTail : List (Atom D Plane)
  lrun : tape.lrun=leftRoot::leftTail
  rrun : tape.rrun=rightRoot::rightTail
  leftSample : tape.left<sample
  rightSample : sample<tape.right
  geometry : (Clip.cut label (Atom.reserve tape.a (p.point tape.left))
    (Atom.reserve tape.b (p.point tape.right)) leftRoot leftTail rightRoot rightTail).geometric p
      (Tape.physical tape p)

def CutResult.edit {H : ℝ} {p : Chord H} {phys : D→Segment Plane} {w : List D}
    {label : S} {sample : ℝ} (r : CutResult p phys w label sample) :
    Clip (Atom D Plane) S :=
  .cut label (Atom.reserve r.tape.a (p.point r.tape.left))
    (Atom.reserve r.tape.b (p.point r.tape.right)) r.leftRoot r.leftTail r.rightRoot r.rightTail

theorem CutResult.raw_word {H : ℝ} {p : Chord H} {phys : D→Segment Plane} {w : List D}
    {label : S} {sample : ℝ} (r : CutResult p phys w label sample) :
    r.edit.raw.before=r.tape.word p := by
  rw [Tape.word,r.lrun,r.rrun]
  rfl

theorem CutResult.physical_cycles {H : ℝ} {p : Chord H} {phys : D→Segment Plane} {w : List D}
    {label : S} {sample : ℝ} (r : CutResult p phys w label sample)
    (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w) :
    ∀ q∈r.edit.raw.after,Cyclic (ClipCyclic.linked (Tape.physical r.tape p)) q := by
  have C := r.rotation.cyclic (emitBoundary_cyclic p.line phys w hOld)
  have K := actual_cycles r.tape p r.lrun r.rrun C
  intro q hq
  change q∈[Atom.reserve r.tape.a (p.point r.tape.left)::r.rightRoot::r.rightTail,
    Atom.reserve r.tape.b (p.point r.tape.right)::r.leftRoot::r.leftTail] at hq
  rcases List.mem_cons.mp hq with (rfl|hq)
  · exact K.1
  · exact (List.mem_singleton.mp hq).symm ▸ K.2

theorem build_cut {H : ℝ} (p : Chord H) (phys : D→Segment Plane) (w : List D)
    (label : S) (sample : ℝ) (C : Set Plane) (hC : IsClosed C) (M : ℝ)
    (bound : ∀ x∈C,-M≤x.1 ∧ x.1≤M)
    (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (distinct : (parameters (emitBoundary p.line phys w)).Nodup)
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t ∈ C)
    (hWeak : ∀ d∈w, ∀ x∈C, 0≤det ((phys d).finish-(phys d).start) (x-(phys d).start))
    (hStrict : ∀ d∈w,leftOf (phys d) (p.point sample))
    (cover : ∀ x∈frontier C, FaceClip.coversBy phys w x)
    {x y : Plane} (hx : x∈C) (hy : y∈C) (hNeg : p.line.value x<0) (hPos : 0<p.line.value y) :
    Nonempty (CutResult p phys w label sample) := by
  have geometry_weak : ∀ d∈w, ∀ t∈parameters (emitBoundary p.line phys w),
      0≤det ((phys d).finish-(phys d).start) (p.point t-(phys d).start) := by
    intro d hd t ht
    obtain ⟨q,hq⟩ := parametrized_contacts_are_actual p phys w t ht
    exact hWeak d hd _ (mark_in_closed p.line phys w onBoundary hq)
  have hull_cover : frontier C ⊆ convexHull ℝ (FaceHull.vertexCloud phys w) :=
    fun z hz => FaceClip.coversBy_hull phys w hOld (cover z hz)
  have count := FaceHull.exactly_two_contacts_from_hull p phys w hOld hne distinct sample
    geometry_weak hStrict C hC M bound hull_cover hx hy hNeg hPos
  obtain ⟨t,hRot⟩ := normalized_actual_tape p phys w count distinct
  have between := sample_between t p phys w hRot sample hStrict (by
    intro d hd z hz
    rcases hz with h|h
    · exact hWeak d hd _ (mark_in_closed p.line phys w onBoundary h)
    · exact hWeak d hd _ (mark_in_closed p.line phys w onBoundary h))
  obtain ⟨l,ls,r,rs,hl,hr,G⟩ :=
    exact_actual_clip t p phys w label hOld hne hRot sample between.1 between.2 hStrict
  exact ⟨⟨t,hRot,l,ls,r,rs,hl,hr,between.1,between.2,G⟩⟩

end Kuratowski.RoomCellCut

#print axioms Kuratowski.RoomCellCut.build_cut
#print axioms Kuratowski.RoomCellCut.CutResult.physical_cycles
