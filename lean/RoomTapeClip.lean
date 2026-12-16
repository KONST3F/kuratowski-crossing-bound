import RoomTape

/-! A normalized real marker tape turns into the exact signed geometric
clip: ordinary edges are literal affine subpieces and the active tags
have the two opposite physical directions along the new chord. -/
namespace Kuratowski.RoomTapeClip

open RoomTape BoundaryEmitter DartContactCount DartContactAssembly PLRoomEvents
open DartSignRun ParabolaCut DartInterior SignedRoom RoomSignGeometry
open AffineSubdivision

variable {D S : Type}

noncomputable def Tape.physical {H : ℝ} (t : Tape D) (p : Chord H) :
    Atom D Plane→Segment Plane := by
  classical
  exact fun a => match a with
    | .edge _ e => e
    | .reserve _ x =>
      if x=p.point t.left then ⟨x,p.point t.right⟩ else ⟨x,p.point t.left⟩

@[simp] theorem physical_edge {H : ℝ} (t : Tape D) (p : Chord H) (d : D) (e : Segment Plane) :
    Tape.physical t p (Atom.edge d e)=e := rfl

theorem point_ne {H : ℝ} (t : Tape D) (p : Chord H) :
    p.point t.left≠p.point t.right :=
  fun h => t.proper.ne (congrArg Prod.fst h)

@[simp] theorem physical_left {H : ℝ} (t : Tape D) (p : Chord H) :
    Tape.physical t p (Atom.reserve t.a (p.point t.left)) =
      (⟨p.point t.left,p.point t.right⟩ : Segment Plane) := by
  simp [Tape.physical]

@[simp] theorem physical_right {H : ℝ} (t : Tape D) (p : Chord H) :
    Tape.physical t p (Atom.reserve t.b (p.point t.right)) =
      (⟨p.point t.right,p.point t.left⟩ : Segment Plane) := by
  simp [Tape.physical,(point_ne t p).symm]

theorem sides_nonempty {H : ℝ} (t : Tape D) (p : Chord H)
    (h : Cyclic (Near p.line) (t.word p)) :
    t.lrun≠[] ∧ t.rrun≠[] := by
  constructor
  · intro hn
    have H := h.chain
    simp only [Tape.word,hn,List.nil_append] at H
    exact point_ne t p (List.isChain_cons_cons.mp H).1.1
  · intro hn
    have H : Cyclic (Near p.line)
        ((Atom.reserve t.a (p.point t.left)::t.lrun) ++ [Atom.reserve t.b (p.point t.right)]) := by
      simpa only [Tape.word,hn,List.cons_append] using h
    have C := (RoomTape.Cyclic.rotate _ _ H).chain
    exact (point_ne t p).symm (List.isChain_cons_cons.mp C).1.1

theorem edge_near {H : ℝ} (t : Tape D) (p : Chord H) {a b : Atom D Plane}
    (h : Near p.line a b) (ha : a.isEdge) (hb : b.isEdge) :
    (Tape.physical t p a).finish=(Tape.physical t p b).start ∧
      p.line.value (Tape.physical t p a).finish≠0 := by
  cases a with
  | reserve => contradiction
  | edge da ea =>
    cases b with
    | reserve => contradiction
    | edge db eb => exact ⟨h.1,h.2 ha hb⟩

theorem literal_open_run {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (r : Atom D Plane) (rs : List (Atom D Plane))
    (hSub : ∀ a∈r::rs,a∈emitBoundary p.line phys w)
    (hEdge : EdgeOnly (r::rs))
    (hChain : (r::rs).IsChain (Near p.line)) : Run p (Tape.physical t p) r rs := by
  refine ⟨?_,?_⟩
  · intro a ha
    have A := hEdge a ha
    cases a with
    | reserve => contradiction
    | edge d e => exact (emitted_boundary_valid p.line phys w hne).1 _ _ (hSub _ ha)
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have H := List.isChain_iff_getElem.mp hChain i hi
    exact edge_near t p H (hEdge _ (List.getElem_mem _)) (hEdge _ (List.getElem_mem _))

theorem physical_start_near {H : ℝ} (t : Tape D) (p : Chord H)
    {d : D} {x : Plane} {a : Atom D Plane}
    (h : Near p.line (Atom.reserve d x) a) (ha : a.isEdge) :
    (Tape.physical t p a).start=x := by
  cases a with
  | reserve => contradiction
  | edge d' e => exact h.1.symm

theorem emitted_left {H : ℝ} (t : Tape D) (p : Chord H) (phys : D→Segment Plane)
    {w : List D} {x : Plane} {a : Atom D Plane}
    (ha : a∈emitBoundary p.line phys w) (hE : a.isEdge)
    (hOld : ∀ d∈w,leftOf (phys d) x) : leftOf (Tape.physical t p a) x := by
  cases a with
  | reserve => contradiction
  | edge d e =>
    obtain ⟨d',hd',H⟩ := List.mem_flatMap.mp ha
    have HP : e∈(emit p.line d' (phys d')).filterMap Atom.piece? :=
      List.mem_filterMap.mpr ⟨Atom.edge d e,H,rfl⟩
    rw [emit_keeps_physical] at HP
    exact ((affine_subpieces_restrict p.line _ e HP).left_iff x).mpr (hOld d' hd')

/-- The output is a genuine clip and uses the exact two slots of the normal
form, active directions included. Nothing asserts the midpoint signs as
hypotheses; they result from a real open chord sample on each CCW subedge. -/
theorem exact_actual_clip {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D) (label : S)
    (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (hRot : RotationOf (emitBoundary p.line phys w) (t.word p))
    (sample : ℝ) (hl : t.left<sample) (hr : sample<t.right)
    (support : ∀ d∈w,leftOf (phys d) (p.point sample)) :
    ∃ l ls r rs, t.lrun=l::ls ∧ t.rrun=r::rs ∧
      (Clip.cut label (Atom.reserve t.a (p.point t.left)) (Atom.reserve t.b (p.point t.right))
        l ls r rs).geometric p (Tape.physical t p) := by
  have HC := hRot.cyclic (emitBoundary_cyclic p.line phys w hOld)
  have ⟨hL,hR⟩ := sides_nonempty t p HC
  obtain ⟨l,ls,hlr⟩ : ∃ l ls, t.lrun=l::ls := by
    cases he : t.lrun with
    | nil => exact (hL he).elim
    | cons l ls => exact ⟨l,ls,rfl⟩
  obtain ⟨r,rs,hrr⟩ : ∃ r rs, t.rrun=r::rs := by
    cases he : t.rrun with
    | nil => exact (hR he).elim
    | cons r rs => exact ⟨r,rs,rfl⟩
  let a := Atom.reserve t.a (p.point t.left)
  let b := Atom.reserve t.b (p.point t.right)
  have he : t.word p=a::((l::ls)++b::r::rs) := by rw [Tape.word,hlr,hrr]
  have C : (a::((l::ls)++b::r::rs)).IsChain (Near p.line) := he ▸ HC.chain
  have C₁ := List.isChain_cons_cons.mp C
  have C₂ := List.isChain_append.mp C.tail
  have C₃ := List.isChain_cons_cons.mp C₂.2.1
  have LE : EdgeOnly (l::ls) := hlr ▸ t.leftEdges
  have RE : EdgeOnly (r::rs) := hrr ▸ t.rightEdges
  have subL : ∀ c∈l::ls,c∈emitBoundary p.line phys w := by
    intro d hd
    apply hRot.perm.mem_iff.mpr
    rw [he]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)
  have subR : ∀ c∈r::rs,c∈emitBoundary p.line phys w := by
    intro d hd
    apply hRot.perm.mem_iff.mpr
    rw [he]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
  refine ⟨l,ls,r,rs,hlr,hrr,?_,?_,?_,?_⟩
  · exact literal_open_run t p phys w hne l ls subL LE C₂.1
  · exact literal_open_run t p phys w hne r rs subR RE C₃.2
  · exact inside_turn_left_of_chord_sample p _ _ _ hl
      (physical_start_near t p C₁.1 (LE _ List.mem_cons_self))
      (emitted_left t p phys (subL _ List.mem_cons_self) (LE _ List.mem_cons_self) support)
  · exact inside_turn_right_of_chord_sample p _ _ _ hr
      (physical_start_near t p C₃.1 (RE _ List.mem_cons_self))
      (emitted_left t p phys (subR _ List.mem_cons_self) (RE _ List.mem_cons_self) support)


theorem actual_clip {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D) (label : S)
    (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (hRot : RotationOf (emitBoundary p.line phys w) (t.word p))
    (sample : ℝ) (hl : t.left<sample) (hr : sample<t.right)
    (support : ∀ d∈w,leftOf (phys d) (p.point sample)) :
    ∃ c : Clip (Atom D Plane) S, c.oldLabel=label ∧ c.raw.before=t.word p ∧
      c.geometric p (Tape.physical t p) := by
  obtain ⟨l,ls,r,rs,hlr,hrr,hC⟩ := exact_actual_clip t p phys w label hOld hne hRot sample hl hr support
  exact ⟨Clip.cut _ _ _ l ls r rs,rfl,by rw [Tape.word,hlr,hrr]; rfl,hC⟩

def stationary (a : Atom D Plane) : Segment Plane :=
  match a with
  | .edge _ e => e
  | .reserve _ x => ⟨x,x⟩

theorem stationary_near {H : ℝ} (p : Chord H) (a b : Atom D Plane) (h : Near p.line a b) :
    ClipCyclic.linked stationary a b := by
  cases a <;> cases b <;> exact h.1

theorem stationary_cyclic {H : ℝ} (p : Chord H) {l : List (Atom D Plane)}
    (h : Cyclic (Near p.line) l) : Cyclic (ClipCyclic.linked stationary) l :=
  ⟨h.chain.imp (fun a b => stationary_near p a b),fun a ha b hb => (stationary_near p a b (h.back a ha b hb))⟩

/-- After activation the two stored words are real coherent CCW segment
cycles, not just abstract permutations of side tags. -/
theorem actual_cycles {H : ℝ} (t : Tape D) (p : Chord H)
    {l ls r rs} (hlr : t.lrun=l::ls) (hrr : t.rrun=r::rs)
    (h : Cyclic (Near p.line) (t.word p)) :
    let a := Atom.reserve t.a (p.point t.left)
    let b := Atom.reserve t.b (p.point t.right)
    Cyclic (ClipCyclic.linked (Tape.physical t p)) (a::r::rs) ∧
      Cyclic (ClipCyclic.linked (Tape.physical t p)) (b::l::ls) := by
  intro a b
  have he : t.word p=a::((l::ls)++b::r::rs) := by rw [Tape.word,hlr,hrr]
  have C := stationary_cyclic p h
  rw [he] at C
  apply ClipCyclic.cyclic_after_cut stationary _ _ _ _ _ _ _ C rfl rfl
  · rw [show a=Atom.reserve t.a (p.point t.left) from rfl,physical_left]; rfl
  · rw [show a=Atom.reserve t.a (p.point t.left) from rfl,physical_left]; rfl
  · rw [show b=Atom.reserve t.b (p.point t.right) from rfl,physical_right]; rfl
  · rw [show b=Atom.reserve t.b (p.point t.right) from rfl,physical_right]; rfl
  · intro d hd
    have H := (t.leftEdges.append t.rightEdges)
    rw [hlr,hrr] at H
    have hD := H d hd
    cases d with
    | reserve => contradiction
    | edge => rfl

theorem actual_keep {H : ℝ} (p : Chord H) (phys : D→Segment Plane) (w : List D)
    (label : S) (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w)
    (hne : ∀ d∈w,p.line.value (phys d).start≠0 ∨ p.line.value (phys d).finish≠0)
    (hMarks : (emitBoundary p.line phys w).filterMap Atom.reserve?=[])
    (hNonempty : emitBoundary p.line phys w≠[]) :
    ∃ r rs, emitBoundary p.line phys w=r::rs ∧
      (Clip.keep label r rs).geometric p stationary := by
  obtain ⟨r,rs,hr⟩ : ∃ r rs, emitBoundary p.line phys w=r::rs := by
    cases he : emitBoundary p.line phys w with
    | nil => exact (hNonempty he).elim
    | cons r rs => exact ⟨r,rs,rfl⟩
  have H := (edges_nil _).mp hMarks
  have C := (emitBoundary_cyclic p.line phys w hOld).chain
  refine ⟨r,rs,hr,?_,?_⟩
  · intro a ha
    rw [← hr] at ha
    have hE := H a ha
    cases a with
    | reserve => contradiction
    | edge d e => exact (emitted_boundary_valid p.line phys w hne).1 _ _ ha
  · rw [hr] at C H
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hN := List.isChain_iff_getElem.mp C i hi
    have hx : ((r::rs)[i]).isEdge := H _ (List.getElem_mem _)
    have hy : ((r::rs)[i+1]).isEdge := H _ (List.getElem_mem _)
    exact ⟨stationary_near p _ _ hN,by
      generalize hX : (r::rs)[i] = a at hN hx ⊢
      generalize hY : (r::rs)[i+1] = b at hN hy ⊢
      cases a with
      | reserve => contradiction
      | edge d e => exact hN.2 hx hy⟩

end Kuratowski.RoomTapeClip

#print axioms Kuratowski.RoomTapeClip.actual_clip

#print axioms Kuratowski.RoomTapeClip.actual_cycles
#print axioms Kuratowski.RoomTapeClip.actual_keep
