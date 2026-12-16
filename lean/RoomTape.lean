import PLRoomEvents

/-! A real two-contact emission supplies its *own* rotated marker tape. The
older-face word is only rotated, never permuted arbitrarily or rescanned. -/
namespace Kuratowski.RoomTape

open BoundaryEmitter DartContactCount PLRoomEvents DartSignRun ParabolaCut
open RoomSignGeometry DartContact DartContactAssembly

variable {A : Type}

theorem Cyclic.rotate {rel : A→A→Prop} (l r : List A) (h : Cyclic rel (l++r)) :
    Cyclic rel (r++l) := by
  by_cases hl : l=[]
  · subst l; simpa using h
  by_cases hr : r=[]
  · subst r; simpa using h
  have SPL := List.isChain_append.mp h.chain
  have Hlast {u v : List A} (hV : v≠[]) :
      (u++v).getLast?=v.getLast? := by
    cases he : v.getLast? with
    | none => exact (hV (List.getLast?_eq_none_iff.mp he)).elim
    | some z => simp [List.getLast?_append,he]
  have Hhead {u v : List A} (hU : u≠[]) :
      (u++v).head?=u.head? := by
    cases u with
    | nil => exact (hU rfl).elim
    | cons a rs => rfl
  refine ⟨SPL.2.1.append SPL.1 ?_,?_⟩
  · intro a ha b hb
    exact h.back a (by rwa [Hlast hr]) b (by rwa [Hhead hl])
  · intro a ha b hb
    exact SPL.2.2 a (by rwa [Hlast hl] at ha) b (by rwa [Hhead hr] at hb)

def EdgeOnly {D : Type} (l : List (Atom D Plane)) : Prop :=
  ∀ a∈l,a.isEdge

theorem edges_nil {D : Type} (l : List (Atom D Plane)) :
    l.filterMap Atom.reserve?=[] ↔ EdgeOnly l := by
  induction l with
  | nil => simp [EdgeOnly]
  | cons a as ih =>
    cases a with
    | edge d e => simp [Atom.reserve?,Atom.isEdge,EdgeOnly] at ih ⊢; exact ih
    | reserve d x => simp [Atom.reserve?,Atom.isEdge,EdgeOnly]

theorem EdgeOnly.append {D : Type} {l r : List (Atom D Plane)}
    (hl : EdgeOnly l) (hr : EdgeOnly r) : EdgeOnly (l++r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem split_first {D : Type} (l : List (Atom D Plane)) {x : Plane} {rs : List Plane}
    (h : l.filterMap Atom.reserve?=x::rs) :
    ∃ before d after, l=before++Atom.reserve d x::after ∧
      EdgeOnly before ∧ after.filterMap Atom.reserve?=rs := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    cases a with
    | edge d e =>
      obtain ⟨b,t,vs,he,hB,hV⟩ := ih h
      refine ⟨Atom.edge d e::b,t,vs,by rw [he]; rfl,?_,hV⟩
      intro q hq
      obtain rfl|hq := List.mem_cons.mp hq
      · trivial
      · exact hB q hq
    | reserve d y =>
      change y::as.filterMap Atom.reserve?=x::rs at h
      obtain ⟨rfl,hR⟩ := List.cons.inj h
      exact ⟨[],d,as,rfl,by simp [EdgeOnly],hR⟩

theorem split_two {D : Type} (l : List (Atom D Plane))
    (h : (l.filterMap Atom.reserve?).length=2) :
    ∃ u v w a b x y, l=u++Atom.reserve a x::(v++Atom.reserve b y::w) ∧
      EdgeOnly u ∧ EdgeOnly v ∧ EdgeOnly w := by
  rcases he : l.filterMap Atom.reserve? with _|⟨x,xt⟩
  · simp [he] at h
  rcases ht : xt with _|⟨y,yt⟩
  · simp [he,ht] at h
  have hY : yt=[] := List.length_eq_zero_iff.mp (by rw [he,ht] at h; simp only [List.length_cons] at h; omega)
  rw [ht,hY] at he
  obtain ⟨u,a,r,hU,hE,hR⟩ := split_first l he
  obtain ⟨v,b,w,hV,hF,hW⟩ := split_first r hR
  exact ⟨u,v,w,a,b,x,y,by rw [hU,hV],hE,hF,(edges_nil _).mp hW⟩

structure Tape (D : Type) where
  a : D
  b : D
  left : ℝ
  right : ℝ
  lrun : List (Atom D Plane)
  rrun : List (Atom D Plane)
  proper : left<right
  leftEdges : EdgeOnly lrun
  rightEdges : EdgeOnly rrun

def Tape.word {D : Type} {H : ℝ} (t : Tape D) (p : Chord H) : List (Atom D Plane) :=
  Atom.reserve t.a (p.point t.left)::(t.lrun++Atom.reserve t.b (p.point t.right)::t.rrun)

def RotationOf {A : Type} (l r : List A) : Prop :=
  ∃ front back, l=front++back ∧ r=back++front

theorem RotationOf.perm {A : Type} {l r : List A} (h : RotationOf l r) : l.Perm r := by
  obtain ⟨f,b,rfl,rfl⟩ := h
  exact List.perm_append_comm

theorem RotationOf.cyclic {A : Type} {l r : List A} (h : RotationOf l r)
    {rel : A→A→Prop} (hl : Cyclic rel l) : Cyclic rel r := by
  obtain ⟨f,b,rfl,rfl⟩ := h
  exact RoomTape.Cyclic.rotate f b hl

theorem RotationOf.arcs {A : Type} {l r : List A} (h : RotationOf l r) :
    (Rotation.cycleArcs l).Perm (Rotation.cycleArcs r) := by
  obtain ⟨f,b,rfl,rfl⟩ := h
  exact Rotation.cycleArcs_rotate f b

theorem normalized_tape {D : Type} {H : ℝ} (p : Chord H)
    (l : List (Atom D Plane)) (h : (l.filterMap Atom.reserve?).length=2)
    (distinct : (parameters l).Nodup)
    (onLine : ∀ d x, Atom.reserve d x∈l → p.line.value x=0) :
    ∃ t : Tape D, RotationOf l (t.word p) := by
  obtain ⟨u,v,w,a,b,x,y,hL,hU,hV,hW⟩ := split_two l h
  have hX : Atom.reserve a x∈l := by rw [hL]; simp
  have hY : Atom.reserve b y∈l := by rw [hL]; simp
  have hx := ClipFrontier.on_line_is_point p (onLine _ _ hX)
  have hy := ClipFrontier.on_line_is_point p (onLine _ _ hY)
  have hParams : parameters l=[x.1,y.1] := by
    rw [hL]
    simp only [parameters,List.filterMap_append,List.filterMap_cons,Atom.reserve?,
      List.map_append,List.map_cons]
    have U := (edges_nil u).mpr hU
    have V := (edges_nil v).mpr hV
    have W := (edges_nil w).mpr hW
    simp [U,V,W]
  rw [hParams] at distinct
  have ne : x.1≠y.1 := by simpa using distinct
  rcases lt_or_gt_of_ne ne with (lt|lt)
  · refine ⟨⟨a,b,x.1,y.1,v,w++u,lt,hV,hW.append hU⟩,?_⟩
    refine ⟨u,Atom.reserve a x::(v++Atom.reserve b y::w),hL,?_⟩
    simp only [Tape.word,List.cons_append,List.append_assoc,← hx,← hy]
  · refine ⟨⟨b,a,y.1,x.1,w++u,v,lt,hW.append hU,hV⟩,?_⟩
    refine ⟨u++Atom.reserve a x::v,Atom.reserve b y::w,?_,?_⟩
    · simpa only [List.append_assoc,List.cons_append] using hL
    · simp only [Tape.word,List.cons_append,List.append_assoc,← hx,← hy]

theorem normalized_actual_tape {D : Type} {H : ℝ} (p : Chord H)
    (physical : D→Segment Plane) (w : List D)
    (count : ((emitBoundary p.line physical w).filterMap Atom.reserve?).length=2)
    (distinct : (parameters (emitBoundary p.line physical w)).Nodup) :
    ∃ t : Tape D, RotationOf (emitBoundary p.line physical w) (t.word p) := by
  apply normalized_tape _ _ count distinct
  intro d x hx
  obtain ⟨d',hd',hx'⟩ := List.mem_flatMap.mp hx
  exact emit_reserve_zero _ _ _ hx'

end Kuratowski.RoomTape

#print axioms Kuratowski.RoomTape.normalized_actual_tape
