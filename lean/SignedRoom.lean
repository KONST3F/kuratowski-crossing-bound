
import DartSignRun
import RoomSplice

/-! A signed face update for one actual chord insertion. Original sign
labels are preserved through the reserved-slot expansion. The new label is
computed from the actual physical midpoint/turn on each boundary run;
unaffected faces choose the bit of their first real dart. -/
namespace Kuratowski.SignedRoom

open Rotation RoomBoundary RoomSplice DartSignRun ParabolaCut SignCutAssembly

variable {D S : Type}
variable {H : ℝ} (p : Chord H) (physical : D → Segment Plane)

structure Run (root : D) (tail : List D) : Prop where
  openOff : ∀ d ∈ root::tail, (physical d).openOff p.line
  chained : (root::tail).IsChain (fun a b =>
    (physical a).finish = (physical b).start ∧ p.line.value (physical a).finish ≠ 0)

theorem Run.bits {root : D} {tail : List D} (h : Run p physical root tail) :
    ∀ d ∈ root::tail, (physical d).midSign p.line = (physical root).midSign p.line :=
  Segment.propagate_midSigns p.line physical root tail h.openOff h.chained

/-- Incoming/outgoing here are relative to the increasing scalar parameter
of the new chord. At a stop on the right, a short backwards portion of the
chord lies strictly on the interior-left of the first following old segment;
the opposite condition applies on the left. -/
def InsideTurn (p : Chord H) (edge : Segment Plane) (atRight : Bool) : Prop :=
  p.line.value edge.start=0 ∧
  ∃ delta : ℝ, 0<delta ∧
    0 < det (edge.finish-edge.start)
      ((if atRight then -delta else delta) • (1,p.left+p.right))

theorem mid_eq_start_plus (e : Segment Plane) :
    e.mid = e.start + (1/2:ℝ) • (e.finish-e.start) := by
  apply Prod.ext
  · simp only [Segment.mid,Segment.at,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    ring
  · simp only [Segment.mid,Segment.at,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
    ring

theorem signed_positive_seed (p : Chord H) (e : Segment Plane) (h : InsideTurn p e true) :
    e.midSign p.line=true := by
  obtain ⟨hz,δ,hd,hI⟩ := h
  have K := positive_seed_from_actual_turn p (e.finish-e.start) e.start δ (1/2)
    hd (by norm_num) hz hI
  simpa only [Segment.midSign,DartSignRun.sign,decide_eq_true_eq,mid_eq_start_plus] using K

theorem signed_negative_seed (p : Chord H) (e : Segment Plane) (h : InsideTurn p e false) :
    e.midSign p.line=false := by
  obtain ⟨hz,δ,hd,hI⟩ := h
  have K := negative_seed_from_actual_turn p (e.finish-e.start) e.start δ (1/2)
    hd (by norm_num) hz hI
  simpa only [Segment.midSign,DartSignRun.sign,decide_eq_false_iff_not,mid_eq_start_plus] using not_lt_of_gt K

/-- Every clip entry stores a specific old sign label and the actual
ordered darts of the face. The new chord's oriented darts a+ and a− are
never treated as ordinary edges for midpoint signs. -/
inductive Clip (D S : Type)
  | keep (label : S) (first : D) (tail : List D)
  | cut (label : S) (aPlus aMinus : D)
      (leftRoot : D) (leftTail : List D) (rightRoot : D) (rightTail : List D)

def Clip.oldLabel : Clip D S → S
  | .keep s _ _ => s
  | .cut s _ _ _ _ _ _ => s

def Clip.raw : Clip D S → CellEdit D
  | .keep _ root tail => .keep (root::tail)
  | .cut _ a b l ls r rs => .cut a b (l::ls) (r::rs)

/-- Every ordinary segment on each open boundary run has already been
subdivided at the actual crossing points. The end-vertex conditions are
geometric half-plane tests, not desired new sign claims. -/
def Clip.geometric (p : Chord H) (physical : D → Segment Plane) : Clip D S → Prop
  | .keep _ root tail => Run p physical root tail
  | .cut _ _ _ l ls r rs =>
      Run p physical l ls ∧ Run p physical r rs ∧
      InsideTurn p (physical l) false ∧ InsideTurn p (physical r) true

def Clip.oldSigned (e : Clip D S) : S × List D := (e.oldLabel,e.raw.before)

noncomputable def Clip.newSigned (p : Chord H) (physical : D → Segment Plane) :
    Clip D S → List ((S×Bool)×List D)
  | .keep s root tail => [((s,(physical root).midSign p.line),root::tail)]
  | .cut s a b l ls r rs => [((s,true),a::r::rs),((s,false),b::l::ls)]

theorem Clip.new_forgets_label (p : Chord H) (physical : D → Segment Plane)
    (e : Clip D S) : (e.newSigned p physical).map Prod.snd = e.raw.after := by
  cases e <;> rfl

theorem Clip.old_label_retained (p : Chord H) (physical : D → Segment Plane) (e : Clip D S)
    (f : (S×Bool)×List D) (hf : f∈e.newSigned p physical) :
    f.1.1=e.oldLabel ∧ ∀ d ∈ f.2, d∈e.raw.before := by
  cases e with
  | keep s root tail =>
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨rfl,fun _ hd => hd⟩
  | cut s a b l ls r rs =>
    obtain (h | h) := List.mem_cons.mp hf
    · subst f
      constructor
      · rfl
      · intro d hd
        obtain (rfl | hd) := List.mem_cons.mp hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
    · obtain rfl := List.mem_singleton.mp h
      constructor
      · rfl
      · intro d hd
        obtain (rfl | hd) := List.mem_cons.mp hd
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)

/-- The only darts with sign read as an oriented new half-edge, rather than
segment midpoint, are the two just activated ends. Which orientation is
used comes from the actual increasing parameter of that chord. -/
def Clip.newOriented (e : Clip D S) (d : D) (sgn : Bool) : Prop :=
  match e with
  | .keep _ _ _ => False
  | .cut _ a b _ _ _ _ => (d=a ∧ sgn=true) ∨ (d=b ∧ sgn=false)

theorem Clip.new_bit_correct (p : Chord H) (physical : D → Segment Plane) (e : Clip D S)
    (hGeom : e.geometric p physical) (f : (S×Bool)×List D)
    (hf : f∈e.newSigned p physical) (d : D) (hd : d∈f.2) :
    e.newOriented d f.1.2 ∨ (physical d).midSign p.line=f.1.2 := by
  cases e with
  | keep s root tail =>
    obtain rfl := List.mem_singleton.mp hf
    exact Or.inr (Run.bits p physical (hGeom : Run p physical root tail) d hd)
  | cut s a b l ls r rs =>
    obtain (h | h) := List.mem_cons.mp hf
    · subst f
      obtain (rfl | hd) := List.mem_cons.mp hd
      · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr ((Run.bits p physical hGeom.2.1 d hd).trans
          (signed_positive_seed p (physical r) hGeom.2.2.2))
    · obtain rfl := List.mem_singleton.mp h
      obtain (rfl | hd) := List.mem_cons.mp hd
      · exact Or.inl (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inr ((Run.bits p physical hGeom.1 d hd).trans (signed_negative_seed p (physical l) hGeom.2.2.1))

def Owner (label : D→S) (faces : List (S×List D)) : Prop :=
  ∀ s w, (s,w)∈faces → ∀ d∈w, label d=s

/-- Existing labels physically inherited across a subdivision are
preserved, and an independent expandBook computation keeps the old
geometric face decomposition exact. This is the inductive source side,
before the freshly reserved darts are activated. -/
theorem owner_splice (oldLabel newLabel : D→S) (add : D→List D)
    (faces : List (S×List D)) (h : Owner oldLabel faces)
    (same : ∀ d, newLabel d=oldLabel d)
    (inherit : ∀ a d, d∈add a → newLabel d=oldLabel a) :
    Owner newLabel (signedExpand add faces) := by
  intro s w hw d hd
  obtain ⟨⟨t,old⟩,ho,e⟩ := List.mem_map.mp hw
  change (t,expandWord add old)=(s,w) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨a,hal,he⟩ := (mem_expandWord _ _ _).mp hd
  obtain (hd' | he) := he
  · subst d
    exact (same a).trans (h _ _ ho a hal)
  · exact (inherit a d he).trans (h _ _ ho a hal)

def inputSigned (edits : List (Clip D S)) : List (S×List D) :=
  edits.map Clip.oldSigned

noncomputable def outputSigned (p : Chord H) (physical : D → Segment Plane)
    (edits : List (Clip D S)) : List ((S×Bool)×List D) :=
  edits.flatMap (Clip.newSigned p physical)

theorem erase_input (edits : List (Clip D S)) :
    words (inputSigned edits) = inputBook (edits.map Clip.raw) := by
  simp [words,inputSigned,inputBook,List.map_map,Function.comp_def,Clip.oldSigned]

theorem erase_output (p : Chord H) (physical : D → Segment Plane) (edits : List (Clip D S)) :
    words (outputSigned p physical edits) = outputBook (edits.map Clip.raw) := by
  simp [words,outputSigned,outputBook,List.map_flatMap,List.flatMap_map,
    Clip.new_forgets_label]

/-- The output retains the original halfspace owner of every stored old dart
and simultaneously certifies its **new** bit from the true chain geometry
or the actually orientated new half-edge. -/
theorem successor_signed_owner
    (p : Chord H) (physical : D → Segment Plane) (edits : List (Clip D S))
    (oldLabel : D→S) (hOld : Owner oldLabel (inputSigned edits))
    (hGeom : ∀ e∈edits, e.geometric p physical) :
    ∀ f ∈ outputSigned p physical edits, ∀ d ∈ f.2,
      oldLabel d=f.1.1 ∧
        ((∃ e∈edits, f∈e.newSigned p physical ∧ e.newOriented d f.1.2) ∨
          (physical d).midSign p.line=f.1.2) := by
  intro f hf d hd
  obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hf
  have HH := e.old_label_retained p physical f hf
  have ha := hOld e.oldLabel e.raw.before (List.mem_map.mpr ⟨e,he,rfl⟩) d (HH.2 d hd)
  refine ⟨ha.trans HH.1.symm,?_⟩
  rcases e.new_bit_correct p physical (hGeom e he) f hf d hd with hk | hk
  · exact Or.inl ⟨e,he,hf,hk⟩
  · exact Or.inr hk

variable [DecidableEq D]

theorem signed_boundary_insert
    (p : Chord H) (physical : D → Segment Plane) (edits : List (Clip D S))
    (oldLabel : D→S) (hOld : Owner oldLabel (inputSigned edits))
    (hN : (words (inputSigned edits)).flatten.Nodup)
    (hGeom : ∀ e∈edits, e.geometric p physical) :
    let fs := outputSigned p physical edits
    let paired := actualSegments (edits.map Clip.raw)
    (weave paired (faceArcs (words (inputSigned edits)))).Perm (faceArcs (words fs)) ∧
    (words fs).length=(words (inputSigned edits)).length+paired.length ∧
    (∀ f∈fs, ∀ d∈f.2, oldLabel d=f.1.1 ∧
      ((∃ e∈edits, f∈e.newSigned p physical ∧ e.newOriented d f.1.2) ∨
        (physical d).midSign p.line=f.1.2)) := by
  intro fs paired
  rw [erase_input] at hN
  have HH := chord_boundary_step (edits.map Clip.raw) hN
  refine ⟨?_,?_,successor_signed_owner p physical edits oldLabel hOld hGeom⟩
  · dsimp [fs,paired]
    rw [erase_input,erase_output]
    exact HH.1
  · dsimp [fs,paired]
    rw [erase_input,erase_output]
    exact HH.2.2

end Kuratowski.SignedRoom

#print axioms Kuratowski.SignedRoom.owner_splice
#print axioms Kuratowski.SignedRoom.signed_boundary_insert
