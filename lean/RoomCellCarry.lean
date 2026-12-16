import RoomCellCut

/-! The computed physical clip supplies the next geometric boundary invariant:
frontier coverage, exact original supporting edge for each inherited atom,
and strict left support on both resulting signed cells. -/
namespace Kuratowski.RoomCellCarry

open RoomCellCut RoomTape RoomTapeClip RoomSignGeometry DartSignRun ParabolaCut DartInterior
open AffineSubdivision BoundaryEmitter DartContact DartContactAssembly DartContactCount
open ClipFrontier SignedRoom PLCellClosure

variable {D S : Type}

theorem emit_edge_exact (g : AffineScalar Plane) (d₀ d : D) (e f : Segment Plane) :
    Atom.edge d f∈emit g d₀ e ↔ d=d₀ ∧ f∈subdivide g e := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · simp [emit,subdivide,h]
    tauto
  · simp only [emit,subdivide,h,ite_false]
    by_cases hz : g.value e.start=0 <;> simp [hz]

theorem emits_fragment_exact (g : AffineScalar Plane) (phys : D→Segment Plane)
    (w : List D) (d : D) (f : Segment Plane) :
    Atom.edge d f∈emitBoundary g phys w ↔ d∈w ∧ f∈subdivide g (phys d) := by
  constructor
  · intro hm
    obtain ⟨d₀,hd₀,hF⟩ := List.mem_flatMap.mp hm
    obtain ⟨rfl,hF⟩ := (emit_edge_exact g d₀ d (phys d₀) f).mp hF
    exact ⟨hd₀,hF⟩
  · rintro ⟨hd,hF⟩
    exact List.mem_flatMap.mpr ⟨d,hd,(emit_edge_exact g d d (phys d) f).mpr ⟨rfl,hF⟩⟩

theorem CutResult.raw_fragment {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (r : CutResult p phys w label sample)
    (d : D) (f : Segment Plane) :
    Atom.edge d f∈r.edit.raw.before ↔ d∈w ∧ f∈subdivide p.line (phys d) := by
  rw [r.raw_word,← r.rotation.perm.mem_iff]
  exact emits_fragment_exact p.line phys w d f

theorem CutResult.ordinary_fragment {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (r : CutResult p phys w label sample)
    {d : Atom D Plane} (hd : d∈r.edit.raw.before)
    (plain : ∀ b, ¬r.edit.newOriented d b) :
    ∃ (d₀ : D) (f : Segment Plane), d=Atom.edge d₀ f ∧ d₀∈w ∧ f∈subdivide p.line (phys d₀) := by
  have E : EdgeOnly (r.leftRoot::r.leftTail) := r.lrun ▸ r.tape.leftEdges
  have F : EdgeOnly (r.rightRoot::r.rightTail) := r.rrun ▸ r.tape.rightEdges
  change d∈Atom.reserve r.tape.a (p.point r.tape.left)::
    ((r.leftRoot::r.leftTail)++Atom.reserve r.tape.b (p.point r.tape.right)::r.rightRoot::r.rightTail) at hd
  have hEdge : d.isEdge := by
    rcases List.mem_cons.mp hd with (rfl|hd)
    · exact (plain true (Or.inl ⟨rfl,rfl⟩)).elim
    · rcases List.mem_append.mp hd with (h|h)
      · exact E _ h
      · rcases List.mem_cons.mp h with (rfl|h)
        · exact (plain false (Or.inr ⟨rfl,rfl⟩)).elim
        · exact F _ h
  cases d with
  | reserve => contradiction
  | edge d₀ f => exact ⟨d₀,f,rfl,(CutResult.raw_fragment r d₀ f).mp hd⟩

theorem CutResult.new_support {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (r : CutResult p phys w label sample)
    {Q : Set Plane} (support : ∀ d∈w, ∀ x∈Q,leftOf (phys d) x)
    {f : (S×Bool)×List (Atom D Plane)}
    (hf : f∈r.edit.newSigned p (Tape.physical r.tape p)) :
    ∀ d∈f.2, ∀ x∈Q∩side p.line f.1.2, leftOf (Tape.physical r.tape p d) x := by
  let a := Atom.reserve r.tape.a (p.point r.tape.left)
  let b := Atom.reserve r.tape.b (p.point r.tape.right)
  have old := r.edit.old_label_retained p (Tape.physical r.tape p) f hf
  change f∈[((label,true),a::r.rightRoot::r.rightTail),((label,false),b::r.leftRoot::r.leftTail)] at hf
  intro d hd x hx
  rcases List.mem_cons.mp hf with (rfl|hf)
  · rcases List.mem_cons.mp hd with (rfl|hd')
    · rw [show a=Atom.reserve r.tape.a (p.point r.tape.left) from rfl,physical_left]
      exact (Chord.forward_support p _ _ r.tape.proper x).mpr hx.2
    · have hEdge := (r.rrun ▸ r.tape.rightEdges) d hd'
      exact emitted_left r.tape p phys (r.rotation.perm.mem_iff.mpr (r.raw_word ▸ old.2 d hd))
        hEdge (fun e he => support e he x hx.1)
  · obtain rfl := List.mem_singleton.mp hf
    rcases List.mem_cons.mp hd with (rfl|hd')
    · rw [show b=Atom.reserve r.tape.b (p.point r.tape.right) from rfl,physical_right]
      exact (Chord.backward_support p _ _ r.tape.proper x).mpr hx.2
    · have hEdge := (r.lrun ▸ r.tape.leftEdges) d hd'
      exact emitted_left r.tape p phys (r.rotation.perm.mem_iff.mpr (r.raw_word ▸ old.2 d hd))
        hEdge (fun e he => support e he x hx.1)

theorem CutResult.new_frontier {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (r : CutResult p phys w label sample)
    (C : Set Plane) (hC : IsClosed C)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t∈C)
    (hWeak : ∀ d∈w, ∀ x∈C, 0≤det ((phys d).finish-(phys d).start) (x-(phys d).start))
    (hStrict : ∀ d∈w,leftOf (phys d) (p.point sample))
    (cover : ∀ x∈frontier C, FaceClip.coversBy phys w x)
    {f : (S×Bool)×List (Atom D Plane)}
    (hf : f∈r.edit.newSigned p (Tape.physical r.tape p)) :
    ∀ x∈frontier (C∩weak p.line f.1.2),FaceClip.coversBy (Tape.physical r.tape p) f.2 x := by
  let oldWord := w.map (fun d => Atom.edge d (phys d))
  have hne' : ∀ d∈oldWord,p.line.value (stationary d).start≠0 ∨ p.line.value (stationary d).finish≠0 := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact hne _ he
  have hEmit : ∀ old∈oldWord, ∀ ss∈subdivide p.line (stationary old),
      ∃ d∈r.edit.raw.before, Tape.physical r.tape p d=ss ∧ (∀ b, ¬r.edit.newOriented d b) := by
    intro old ho ss hs
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ho
    refine ⟨Atom.edge d ss,(CutResult.raw_fragment r d ss).mpr ⟨hd,hs⟩,rfl,?_⟩
    intro b
    simp [CutResult.edit,Clip.newOriented]
  have hCover : ∀ x∈frontier C,FaceClip.coversBy stationary oldWord x := by
    intro x hx
    obtain ⟨d,hd,t,ht,hT,h⟩ := cover x hx
    exact ⟨Atom.edge d (phys d),List.mem_map.mpr ⟨d,hd,rfl⟩,t,ht,hT,h⟩
  obtain ⟨hA,hB⟩ := included_contacts r.tape p phys w r.rotation
  obtain ⟨hAold,hAZ⟩ := reserve_supported_by_old_edge p.line phys w hA
  obtain ⟨hBold,hBZ⟩ := reserve_supported_by_old_edge p.line phys w hB
  have ca := mark_in_closed p.line phys w onBoundary hA
  have cb := mark_in_closed p.line phys w onBoundary hB
  have newDart : ∃ nd∈f.2, Tape.physical r.tape p nd =
      if f.1.2 then ⟨p.point r.tape.left,p.point r.tape.right⟩
      else ⟨p.point r.tape.right,p.point r.tape.left⟩ := by
    change f∈[((label,true),Atom.reserve r.tape.a (p.point r.tape.left)::r.rightRoot::r.rightTail),
      ((label,false),Atom.reserve r.tape.b (p.point r.tape.right)::r.leftRoot::r.leftTail)] at hf
    rcases List.mem_cons.mp hf with (rfl|hf)
    · exact ⟨_,List.mem_cons_self,physical_left _ _⟩
    · obtain rfl := List.mem_singleton.mp hf
      exact ⟨_,List.mem_cons_self,physical_right _ _⟩
  obtain ⟨nd,hNd,ndGeom⟩ := newDart
  exact FaceClip.literal_cut_frontier p C hC stationary (Tape.physical r.tape p) oldWord r.edit
    r.geometry hne' hEmit hCover f hf (phys r.tape.a) (phys r.tape.b) r.tape.left r.tape.right sample
    r.tape.proper hAZ hBZ (hWeak _ hAold _ cb) (hWeak _ hBold _ ca) (hStrict _ hAold)
    (hStrict _ hBold) (hWeak _ hAold) (hWeak _ hBold) nd hNd ndGeom

end Kuratowski.RoomCellCarry

#print axioms Kuratowski.RoomCellCarry.CutResult.new_support
#print axioms Kuratowski.RoomCellCarry.CutResult.new_frontier
