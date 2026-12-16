
import AffineSubdivision

/-! Literal oriented edge emission with actual reserved contact slots. An
interior root creates an old left piece, a fresh reserve point, and an old
right piece. A pre-existing endpoint on the cut reserves a slot before its
outgoing edge. No additional slots or unresolved interior roots remain in
the resulting book. -/
namespace Kuratowski.BoundaryEmitter
open AffineSubdivision RoomSignGeometry DartSignRun
variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Atom (D E : Type)
  | edge : D → Segment E → Atom D E
  | reserve : D → E → Atom D E

def Atom.start : Atom D E → E
  | .edge _ e => e.start
  | .reserve _ x => x

def Atom.finish : Atom D E → E
  | .edge _ e => e.finish
  | .reserve _ x => x

def Atom.isEdge : Atom D E → Prop
  | .edge _ _ => True
  | .reserve _ _ => False

def Atom.piece? : Atom D E → Option (Segment E)
  | .edge _ e => some e
  | .reserve _ _ => none

def Atom.reserve? : Atom D E → Option E
  | .edge _ _ => none
  | .reserve _ x => some x

noncomputable def emit (g : AffineScalar E) (tag : D) (e : Segment E) : List (Atom D E) :=
  if opposite (g.value e.start) (g.value e.finish) then
    [.edge tag (takeFirst e (root g e)),.reserve tag (e.at (root g e)),
      .edge tag (takeLast e (root g e))]
  else if g.value e.start=0 then [.reserve tag e.start,.edge tag e]
  else [.edge tag e]

def Near (g : AffineScalar E) (a b : Atom D E) : Prop :=
  a.finish=b.start ∧ (a.isEdge → b.isEdge → g.value a.finish≠0)

theorem emit_keeps_physical (g : AffineScalar E) (d : D) (e : Segment E) :
    (emit g d e).filterMap Atom.piece? = subdivide g e := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,subdivide,ite_eq_left h,ite_eq_left h]
    rfl
  · rw [emit,subdivide,ite_eq_right h,ite_eq_right h]
    by_cases hZ : g.value e.start=0
    · rw [ite_eq_left hZ]
      rfl
    · rw [ite_eq_right hZ]
      rfl

theorem emit_open_off (g : AffineScalar E) (d : D) (e : Segment E)
    (hN : g.value e.start ≠ 0 ∨ g.value e.finish ≠ 0) {f : Segment E}
    (hf : Atom.edge d f∈emit g d e) :
    f.openOff g := by
  have H : f∈(emit g d e).filterMap Atom.piece? := List.mem_filterMap.mpr ⟨Atom.edge d f,hf,rfl⟩
  rw [emit_keeps_physical] at H
  exact subdivision_openOff g e hN _ H

theorem emit_reserve_zero (g : AffineScalar E) (d : D) (e : Segment E) {x : E}
    {d' : D} (hx : Atom.reserve d' x∈emit g d e) : g.value x=0 := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h] at hx
    have H : x=e.at (root g e) := by simpa using And.right (by simpa using hx : d'=d ∧ x=e.at (root g e))
    rw [H]
    exact (root_inside g e h).2.2
  · rw [emit,ite_eq_right h] at hx
    by_cases hZ : g.value e.start=0
    · rw [ite_eq_left hZ] at hx
      have H : d'=d ∧ x=e.start := by simpa using hx
      exact H.2.symm ▸ hZ
    · rw [ite_eq_right hZ] at hx
      contradiction

theorem emit_chain (g : AffineScalar E) (d : D) (e : Segment E) :
    (emit g d e).IsChain (Near g) := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h]
    refine List.isChain_cons_cons.mpr ⟨⟨rfl,fun _ x=>False.elim x⟩,?_⟩
    exact List.isChain_cons_cons.mpr ⟨⟨rfl,fun x _=>False.elim x⟩,List.isChain_singleton _⟩
  · by_cases hZ : g.value e.start=0
    · rw [emit,ite_eq_right h,ite_eq_left hZ]
      exact List.isChain_cons_cons.mpr ⟨⟨rfl,fun x _=>False.elim x⟩,List.isChain_singleton _⟩
    · rw [emit,ite_eq_right h,ite_eq_right hZ]
      exact List.isChain_singleton _

theorem emit_head (g : AffineScalar E) (d : D) (e : Segment E)
    (x : Atom D E) (hx : x∈(emit g d e).head?) :
    x.start=e.start ∧ (x.isEdge → g.value e.start≠0) := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h] at hx
    have H : Atom.edge d (takeFirst e (root g e))=x := by simpa using hx
    subst x
    exact ⟨rfl,fun _ => by
      rcases h with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact ne_of_lt h1
      · exact ne_of_gt h1⟩
  · by_cases hZ : g.value e.start=0
    · rw [emit,ite_eq_right h,ite_eq_left hZ] at hx
      have H : Atom.reserve d e.start=x := by simpa using hx
      subst x
      exact ⟨rfl,False.elim⟩
    · rw [emit,ite_eq_right h,ite_eq_right hZ] at hx
      have H : Atom.edge d e=x := by simpa using hx
      subst x
      exact ⟨rfl,fun _ => hZ⟩

theorem emit_last (g : AffineScalar E) (d : D) (e : Segment E)
    (x : Atom D E) (hx : x∈(emit g d e).getLast?) : x.finish=e.finish := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h] at hx
    have H : Atom.edge d (takeLast e (root g e))=x := by simpa using hx
    subst x
    rfl
  · by_cases hZ : g.value e.start=0
    · rw [emit,ite_eq_right h,ite_eq_left hZ] at hx
      have H : Atom.edge d e=x := by simpa using hx
      subst x
      rfl
    · rw [emit,ite_eq_right h,ite_eq_right hZ] at hx
      have H : Atom.edge d e=x := by simpa using hx
      subst x
      rfl

theorem emit_nonempty (g : AffineScalar E) (d : D) (e : Segment E) :
    emit g d e≠[] := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h]
    simp
  · rw [emit,ite_eq_right h]
    by_cases hZ : g.value e.start=0
    · rw [ite_eq_left hZ]; simp
    · rw [ite_eq_right hZ]; simp

noncomputable def emitBoundary (g : AffineScalar E) (physical : D→Segment E) (w : List D) :
    List (Atom D E) := w.flatMap (fun d => emit g d (physical d))

theorem emitBoundary_head_cons (g : AffineScalar E) (physical : D→Segment E) (d : D) (ws : List D) :
    (emitBoundary g physical (d::ws)).head? = (emit g d (physical d)).head? := by
  rw [emitBoundary,List.flatMap_cons,List.head?_append]
  cases h : (emit g d (physical d)).head? with
  | none => exact (emit_nonempty g d (physical d) (List.head?_eq_none_iff.mp h)).elim
  | some a => rfl

theorem emitBoundary_chain (g : AffineScalar E) (physical : D→Segment E) (w : List D)
    (h : w.IsChain (fun d e => (physical d).finish=(physical e).start)) :
    (emitBoundary g physical w).IsChain (Near g) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons d ds ih =>
    rw [emitBoundary,List.flatMap_cons]
    apply (emit_chain g d (physical d)).append (ih h.tail)
    intro x hx y hy
    cases ds with
    | nil => simp [emitBoundary] at hy
    | cons e es =>
      have H := (List.isChain_cons_cons.mp h).1
      change y∈(emitBoundary g physical (e::es)).head? at hy
      rw [emitBoundary_head_cons] at hy
      have EX := emit_last g d (physical d) x hx
      have EY := emit_head g e (physical e) y hy
      exact ⟨EX.trans (H.trans EY.1.symm),fun _ hY => (EX.trans H).symm ▸ EY.2 hY⟩

/-- All indices of actual emitted edges have no interior cut zero, and each
reserve index is a literal zero. Uses only that no entire original
boundary segment lies on the newly inserted line. -/
theorem emitted_boundary_valid (g : AffineScalar E) (physical : D→Segment E) (w : List D)
    (hne : ∀ d∈w, g.value (physical d).start≠0 ∨ g.value (physical d).finish≠0) :
    (∀ d e, Atom.edge d e∈emitBoundary g physical w → e.openOff g) ∧
    (∀ d x, Atom.reserve d x∈emitBoundary g physical w → g.value x=0) := by
  constructor
  · intro d e h
    obtain ⟨d',hd',he⟩ := List.mem_flatMap.mp h
    have H : e∈(emit g d' (physical d')).filterMap Atom.piece? := List.mem_filterMap.mpr ⟨Atom.edge d e,he,rfl⟩
    rw [emit_keeps_physical] at H
    exact subdivision_openOff _ _ (hne d' hd') _ H
  · intro d x h
    obtain ⟨d',hd',he⟩ := List.mem_flatMap.mp h
    exact emit_reserve_zero g d' _ he

/-- Removing the marks from the emitted book produces the exact old-edge
subdivision list, with no reordered pieces or proxy segments. -/
theorem emitBoundary_pieces (g : AffineScalar E) (physical : D→Segment E) (w : List D) :
    (emitBoundary g physical w).filterMap Atom.piece? =
      (w.map physical).flatMap (subdivide g) := by
  unfold emitBoundary
  rw [List.flatMap_map]
  induction w with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.filterMap_append,emit_keeps_physical,ih]

end Kuratowski.BoundaryEmitter
#print axioms Kuratowski.BoundaryEmitter.emitBoundary_chain
#print axioms Kuratowski.BoundaryEmitter.emitted_boundary_valid
