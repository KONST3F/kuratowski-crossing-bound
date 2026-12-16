import RoomSimpleRefine

/-! Half-open side simplicity really survives the actual computed clip.
The only new side lies on the new chord. Its open part misses the old
boundary by strict support, and its initial contact belongs to the
discarded boundary run's first outgoing ordinary atom. -/
namespace Kuratowski.RoomSimpleCarry

open RoomSimpleRefine RoomMarkerUnique RoomCellCut RoomCellCarry RoomTapeClip RoomTape RoomSignGeometry
open ParabolaCut DartSignRun DartInterior BoundaryEmitter AffineSubdivision DartContactAssembly
open DartContactCount DartContact ClipFrontier SignedRoom

variable {D S : Type}

theorem atom_ordinary_unique {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D) (simple : SimpleSideWord phys w)
    (nondegenerate : ∀ d∈w,(phys d).start≠(phys d).finish)
    (a b : Atom D Plane) (hA : a.isEdge) (hB : b.isEdge)
    (ha : a∈emitBoundary p.line phys w) (hb : b∈emitBoundary p.line phys w) (x : Plane)
    (hx : halfOpenHas (Tape.physical t p a) x) (hy : halfOpenHas (Tape.physical t p b) x) : a=b := by
  cases a with
  | reserve => contradiction
  | edge d a =>
    cases b with
    | reserve => contradiction
    | edge e b =>
      obtain ⟨rfl,rfl⟩ :=
        ordinary_halfOpen_unique p.line phys w simple nondegenerate ha hb hx hy
      rfl

theorem affine_positive_window (m c a b sample x : ℝ)
    (ha : 0≤m*a+c) (hb : 0≤m*b+c) (hs : 0<m*sample+c)
    (hl : a<sample) (hr : sample<b) (hx : a<x) (hX : x<b) : 0<m*x+c := by
  by_cases h : x≤sample
  · have E : (sample-a)*(m*x+c)=(sample-x)*(m*a+c)+(x-a)*(m*sample+c) := by ring
    have H := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h) ha)
      (mul_pos (sub_pos.mpr hx) hs)
    rw [← E] at H
    exact pos_of_mul_pos_right H (sub_nonneg.mpr hl.le)
  · have E : (b-sample)*(m*x+c)=(b-x)*(m*sample+c)+(x-sample)*(m*b+c) := by ring
    have H := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hX) hs)
      (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hb)
    rw [← E] at H
    exact pos_of_mul_pos_right H (sub_nonneg.mpr hr.le)

theorem strictly_left_window {H : ℝ} (p : Chord H) (e : Segment Plane)
    (a b sample x : ℝ) (hl : a<sample) (hr : sample<b) (hx : a<x) (hX : x<b)
    (ha : 0≤det (e.finish-e.start) (p.point a-e.start))
    (hb : 0≤det (e.finish-e.start) (p.point b-e.start))
    (hs : leftOf e (p.point sample)) : leftOf e (p.point x) := by
  unfold leftOf at hs ⊢
  simp only [determinant_parameter] at ha hb hs ⊢
  exact affine_positive_window _ _ _ _ _ _ ha hb hs hl hr hx hX

theorem at_chord {H : ℝ} (p : Chord H) (a b u : ℝ) :
    (⟨p.point a,p.point b⟩ : Segment Plane).at u=p.point (a+u*(b-a)) := by
  apply Prod.ext <;> simp only [Chord.point,Segment.at,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem det_along_own (e : Segment Plane) (u : ℝ) :
    det (e.finish-e.start) (e.at u-e.start)=0 := by
  simp only [DartSignRun.det,Segment.at,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem halfOpen_forward {H : ℝ} (p : Chord H) {a b : ℝ} (hab : a<b)
    {x : Plane} (h : halfOpenHas ⟨p.point a,p.point b⟩ x) :
    x=p.point a ∨ ∃ u, a<u ∧ u<b ∧ x=p.point u := by
  obtain ⟨u,h0,h1,he⟩ := h
  rw [at_chord p a b] at he
  by_cases hz : u=0
  · left; simpa [hz] using he
  · right
    have hP := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (sub_pos.mpr hab)
    have hQ := mul_lt_mul_of_pos_right h1 (sub_pos.mpr hab)
    exact ⟨_,by linarith,by linarith,he⟩

theorem halfOpen_reverse {H : ℝ} (p : Chord H) {a b : ℝ} (hab : a<b)
    {x : Plane} (h : halfOpenHas ⟨p.point b,p.point a⟩ x) :
    x=p.point b ∨ ∃ u, a<u ∧ u<b ∧ x=p.point u := by
  obtain ⟨u,h0,h1,he⟩ := h
  rw [at_chord p b a] at he
  by_cases hz : u=0
  · left; simpa [hz] using he
  · right
    have hP := mul_neg_of_pos_of_neg (lt_of_le_of_ne h0 (Ne.symm hz)) (sub_neg.mpr hab)
    have hQ := mul_lt_mul_of_neg_right h1 (sub_neg.mpr hab)
    exact ⟨_,by linarith,by linarith,he⟩

theorem one_face_simple {H : ℝ} (t : Tape D) (p : Chord H)
    (phys : D→Segment Plane) (w : List D) (simple : SimpleSideWord phys w)
    (nondegenerate : ∀ d∈w,(phys d).start≠(phys d).finish)
    (active exit : Atom D Plane) (run : List (Atom D Plane))
    (nd : (active::run).Nodup) (runEdges : EdgeOnly run)
    (old : ∀ d∈run,d∈emitBoundary p.line phys w)
    (hExit : exit∈emitBoundary p.line phys w) (exitEdge : exit.isEdge)
    (exitNotHere : exit∉run)
    (exitStart : (Tape.physical t p exit).start=(Tape.physical t p active).start)
    (avoidInterior : ∀ x, halfOpenHas (Tape.physical t p active) x →
      x≠(Tape.physical t p active).start →
      ∀ d∈run, ¬halfOpenHas (Tape.physical t p d) x) :
    SimpleSideWord (Tape.physical t p) (active::run) := by
  have avoid : ∀ d∈run, ∀ x, halfOpenHas (Tape.physical t p active) x →
      ¬halfOpenHas (Tape.physical t p d) x := by
    intro d hd x hx hx'
    by_cases h : x=(Tape.physical t p active).start
    · have hX : halfOpenHas (Tape.physical t p exit) x :=
        ⟨0,le_rfl,zero_lt_one,by simp [Segment.at,h,exitStart]⟩
      have E := atom_ordinary_unique t p phys w simple nondegenerate exit d
        exitEdge (runEdges d hd) hExit (old d hd) x hX hx'
      exact exitNotHere (E.symm ▸ hd)
    · exact avoidInterior x hx h d hd hx'
  refine ⟨nd,?_⟩
  intro a ha b hb ne u v hu hU hv hV he
  let x := (Tape.physical t p a).at u
  have A : halfOpenHas (Tape.physical t p a) x := ⟨u,hu,hU,rfl⟩
  have B : halfOpenHas (Tape.physical t p b) x := ⟨v,hv,hV,he⟩
  rcases List.mem_cons.mp ha with (hac|ha) <;> rcases List.mem_cons.mp hb with (hbc|hb)
  · exact ne (hac.trans hbc.symm)
  · subst a
    exact avoid b hb x A B
  · subst b
    exact avoid a ha x B A
  · exact ne (atom_ordinary_unique t p phys w simple nondegenerate a b
      (runEdges _ ha) (runEdges _ hb) (old _ ha) (old _ hb) x A B)

theorem CutResult.kept_subruns {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (R : CutResult p phys w label sample)
    (simple : SimpleSideWord phys w) (nondegenerate : ∀ d∈w,(phys d).start≠(phys d).finish) :
    (R.edit.raw.before).Nodup ∧
      ((R.leftRoot::R.leftTail)++(R.rightRoot::R.rightTail)).Nodup ∧
      R.leftRoot∉R.rightRoot::R.rightTail ∧ R.rightRoot∉R.leftRoot::R.leftTail := by
  have nd := R.rotation.perm.nodup (emit_boundary_nodup p.line phys w simple.uniqueDart nondegenerate)
  rw [← R.raw_word] at nd
  have A : ((R.leftRoot::R.leftTail)++
        Atom.reserve R.tape.b (p.point R.tape.right)::R.rightRoot::R.rightTail).Nodup :=
    (List.nodup_cons.mp nd).2
  have sub : List.Sublist ((R.leftRoot::R.leftTail)++(R.rightRoot::R.rightTail))
      ((R.leftRoot::R.leftTail)++Atom.reserve R.tape.b (p.point R.tape.right)::R.rightRoot::R.rightTail) :=
    (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
  have N := sub.nodup A
  have H := (List.nodup_append.mp N).2.2
  exact ⟨nd,N,fun h => H _ List.mem_cons_self _ h rfl,fun h => H _ h _ List.mem_cons_self rfl⟩

theorem CutResult.ordinary_misses_window {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (R : CutResult p phys w label sample)
    (C : Set Plane)
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t∈C)
    (hWeak : ∀ d∈w, ∀ x∈C, 0≤det ((phys d).finish-(phys d).start) (x-(phys d).start))
    (hStrict : ∀ d∈w,leftOf (phys d) (p.point sample))
    {a : Atom D Plane} (ha : a∈R.edit.raw.before) (hA : a.isEdge)
    {x : ℝ} (hx : R.tape.left<x) (hX : x<R.tape.right) :
    ¬halfOpenHas (Tape.physical R.tape p a) (p.point x) := by
  obtain ⟨hAmark,hBmark⟩ := included_contacts R.tape p phys w R.rotation
  have hCa := mark_in_closed p.line phys w onBoundary hAmark
  have hCb := mark_in_closed p.line phys w onBoundary hBmark
  cases a with
  | reserve => contradiction
  | edge d e =>
    obtain ⟨hd,hE⟩ := (RoomCellCarry.CutResult.raw_fragment R d e).mp ha
    have L := strictly_left_window p (phys d) _ _ _ _ R.leftSample R.rightSample hx hX
      (hWeak d hd _ hCa) (hWeak d hd _ hCb) (hStrict d hd)
    have P := (affine_subpieces_restrict p.line (phys d) e hE).left_iff (p.point x)
    intro F
    obtain ⟨u,_,_,U⟩ := F
    have K := P.mpr L
    rw [U] at K
    exact (ne_of_gt K) (det_along_own e u)


theorem CutResult.new_simple {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (R : CutResult p phys w label sample)
    (hOld : Cyclic (fun a b => (phys a).finish=(phys b).start) w)
    (simple : SimpleSideWord phys w)
    (nondegenerate : ∀ d∈w,(phys d).start≠(phys d).finish)
    (C : Set Plane)
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t∈C)
    (hWeak : ∀ d∈w, ∀ x∈C, 0≤det ((phys d).finish-(phys d).start) (x-(phys d).start))
    (hStrict : ∀ d∈w,leftOf (phys d) (p.point sample)) :
    ∀ q∈R.edit.raw.after, SimpleSideWord (Tape.physical R.tape p) q := by
  let a := Atom.reserve R.tape.a (p.point R.tape.left)
  let b := Atom.reserve R.tape.b (p.point R.tape.right)
  let lr := R.leftRoot::R.leftTail
  let rr := R.rightRoot::R.rightTail
  have E : R.edit.raw.before=a::(lr++b::rr) := rfl
  have F : R.edit.raw.after=[a::rr,b::lr] := rfl
  have G : R.tape.word p=a::(lr++b::rr) := R.raw_word.symm
  have ⟨nd,_,notL,notR⟩ := CutResult.kept_subruns R simple nondegenerate
  have ndFaces := R.edit.raw.uses_same_darts.nodup nd
  rw [F,List.flatten_cons,List.flatten_cons,List.flatten_nil,List.append_nil] at ndFaces
  have nA := (List.nodup_append.mp ndFaces).1
  have nB := (List.nodup_append.mp ndFaces).2.1
  have LE : EdgeOnly lr := by
    change EdgeOnly (R.leftRoot::R.leftTail)
    rw [← R.lrun]
    exact R.tape.leftEdges
  have RE : EdgeOnly rr := by
    change EdgeOnly (R.rightRoot::R.rightTail)
    rw [← R.rrun]
    exact R.tape.rightEdges
  have hC := (R.rotation.cyclic (emitBoundary_cyclic p.line phys w hOld)).chain
  rw [G] at hC
  have hNearL : Near p.line a R.leftRoot := (List.isChain_cons_cons.mp hC).1
  have hNearR : Near p.line b R.rightRoot :=
    (List.isChain_cons_cons.mp (List.isChain_append.mp hC.tail).2.1).1
  have oldL : ∀ z∈lr,z∈R.edit.raw.before :=
    fun z hz => E.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hz)
  have oldR : ∀ z∈rr,z∈R.edit.raw.before :=
    fun z hz => E.symm ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  have fromOld : ∀ z∈R.edit.raw.before,z∈emitBoundary p.line phys w := by
    intro z hz
    exact R.rotation.perm.mem_iff.mpr (R.raw_word ▸ hz)
  have hS₁ : (Tape.physical R.tape p R.leftRoot).start=(Tape.physical R.tape p a).start :=
    (physical_start_near R.tape p hNearL (LE _ List.mem_cons_self)).trans
      (congrArg Segment.start (physical_left R.tape p)).symm
  have hS₂ : (Tape.physical R.tape p R.rightRoot).start=(Tape.physical R.tape p b).start :=
    (physical_start_near R.tape p hNearR (RE _ List.mem_cons_self)).trans
      (congrArg Segment.start (physical_right R.tape p)).symm
  have avoidA : ∀ x, halfOpenHas (Tape.physical R.tape p a) x →
      x≠(Tape.physical R.tape p a).start →
      ∀ d∈rr, ¬halfOpenHas (Tape.physical R.tape p d) x := by
    have H := physical_left R.tape p
    change Tape.physical R.tape p a=⟨p.point R.tape.left,p.point R.tape.right⟩ at H
    intro x hx hn d hd
    rw [H] at hx hn
    obtain (h|⟨z,hz,hZ,rfl⟩) := halfOpen_forward p R.tape.proper hx
    · exact (hn h).elim
    · exact CutResult.ordinary_misses_window R C onBoundary hWeak hStrict (oldR _ hd) (RE _ hd) hz hZ
  have avoidB : ∀ x, halfOpenHas (Tape.physical R.tape p b) x →
      x≠(Tape.physical R.tape p b).start →
      ∀ d∈lr, ¬halfOpenHas (Tape.physical R.tape p d) x := by
    have H := physical_right R.tape p
    change Tape.physical R.tape p b=⟨p.point R.tape.right,p.point R.tape.left⟩ at H
    intro x hx hn d hd
    rw [H] at hx hn
    obtain (h|⟨z,hz,hZ,rfl⟩) := halfOpen_reverse p R.tape.proper hx
    · exact (hn h).elim
    · exact CutResult.ordinary_misses_window R C onBoundary hWeak hStrict (oldL _ hd) (LE _ hd) hz hZ
  rw [F]
  intro q hq
  rcases List.mem_cons.mp hq with (rfl|hq)
  · exact one_face_simple R.tape p phys w simple nondegenerate a R.leftRoot rr nA RE
      (fun z hz => fromOld z (oldR z hz)) (fromOld _ (oldL _ List.mem_cons_self))
      (LE _ List.mem_cons_self) notL hS₁ avoidA
  · obtain rfl := List.mem_singleton.mp hq
    exact one_face_simple R.tape p phys w simple nondegenerate b R.rightRoot lr nB LE
      (fun z hz => fromOld z (oldL z hz)) (fromOld _ (oldR _ List.mem_cons_self))
      (RE _ List.mem_cons_self) notR hS₂ avoidB


end Kuratowski.RoomSimpleCarry

#print axioms Kuratowski.RoomSimpleCarry.one_face_simple
#print axioms Kuratowski.RoomSimpleCarry.CutResult.ordinary_misses_window

#print axioms Kuratowski.RoomSimpleCarry.CutResult.new_simple
