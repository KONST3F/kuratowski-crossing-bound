import RotationSwitch

/-! Euler-to-room bridge using retained tree darts as inactive spacer ports. -/
namespace Kuratowski.Rotation

variable {α : Type} [DecidableEq α]

abbrev FaceBook (α : Type) := List (List α)

/-- Extract one existing vertex/face word at the indicated dart, remembering
the exact cyclic cut. Other words are untouched, up to placement in the book. -/
structure Front (a : α) (fs : FaceBook α) where
  beforeA : List α
  afterA : List α
  rest : FaceBook α
  extracted : fs.Perm ((beforeA ++ a :: afterA) :: rest)

def Front.original {a : α} {fs : FaceBook α} (f : Front a fs) : List α :=
  f.beforeA ++ a :: f.afterA

def Front.tail {a : α} {fs : FaceBook α} (f : Front a fs) : List α :=
  f.afterA ++ f.beforeA

def Front.rotated {a : α} {fs : FaceBook α} (f : Front a fs) : List α := a :: f.tail

omit [DecidableEq α] in
theorem Front.exists_of_mem {a : α} {fs : FaceBook α} (ha : a ∈ fs.flatten) :
    Nonempty (Front a fs) := by
  obtain ⟨w, hw, haw⟩ := List.mem_flatten.mp ha
  obtain ⟨l,r,hfs⟩ := List.mem_iff_append.mp hw
  obtain ⟨u,v,hw'⟩ := List.mem_iff_append.mp haw
  exact ⟨⟨u,v,l ++ r,by rw [hfs,← hw']; exact List.perm_middle⟩⟩

omit [DecidableEq α] in
theorem Front.original_mem {a : α} {fs : FaceBook α} (f : Front a fs) :
    f.original ∈ fs :=
  f.extracted.mem_iff.mpr List.mem_cons_self

omit [DecidableEq α] in
theorem Front.rest_mem {a : α} {fs : FaceBook α} (f : Front a fs) {w : List α}
    (h : w ∈ f.rest) : w ∈ fs :=
  f.extracted.mem_iff.mpr (List.mem_cons_of_mem _ h)

omit [DecidableEq α] in
theorem Front.rotated_perm {a : α} {fs : FaceBook α} (f : Front a fs) :
    f.original.Perm f.rotated := List.perm_append_comm

omit [DecidableEq α] in
theorem Front.arc_perm {a : α} {fs : FaceBook α} (f : Front a fs) :
    (faceArcs fs).Perm (cycleArcs f.rotated ++ faceArcs f.rest) :=
  (f.extracted.flatMap_right cycleArcs).trans
    ((rotate_prefix_arcs a f.beforeA f.afterA).append_right (faceArcs f.rest))

omit [DecidableEq α] in
theorem Front.flat_perm {a : α} {fs : FaceBook α} (f : Front a fs) :
    fs.flatten.Perm (f.rotated ++ f.rest.flatten) :=
  f.extracted.flatten.trans (f.rotated_perm.append_right f.rest.flatten)

omit [DecidableEq α] in
theorem Front.len {a : α} {fs : FaceBook α} (f : Front a fs) :
    fs.length = f.rest.length + 1 := f.extracted.length_eq

def SameWord (fs : FaceBook α) (a b : α) : Prop :=
  ∃ w ∈ fs, a ∈ w ∧ b ∈ w

/-- A retained-dart contraction. Root words are extracted cyclically at (a)
and (b); join them into (a,R,b,L) and leave every other word alone.
The tree darts remain as two distinct, inactive, geometric spacer ports. -/
structure VertexJoin (a b : α) (before after : FaceBook α) where
  first : Front a before
  second : Front b first.rest
  merged : after = (a :: (second.tail ++ b :: first.tail)) :: second.rest

omit [DecidableEq α] in
theorem VertexJoin.exists_of_apart (before : FaceBook α) (a b : α)
    (ha : a ∈ before.flatten) (hb : b ∈ before.flatten) (hs : ¬ SameWord before a b) :
    ∃ after, Nonempty (VertexJoin a b before after) := by
  obtain ⟨f⟩ := Front.exists_of_mem ha
  have hb' := List.mem_append.mp (f.flat_perm.mem_iff.mp hb)
  have hRest : b ∈ f.rest.flatten := by
    rcases hb' with (h | h)
    · exact (hs ⟨f.original,f.original_mem,f.rotated_perm.mem_iff.mpr List.mem_cons_self,
      f.rotated_perm.mem_iff.mpr h⟩).elim
    · exact h
  obtain ⟨q⟩ := Front.exists_of_mem hRest
  exact ⟨_,⟨f,q,rfl⟩⟩

theorem VertexJoin.arc_perm {a b : α} {before after : FaceBook α}
    (j : VertexJoin a b before after) (hN : before.flatten.Nodup) :
    ((faceArcs before).map (mapSource (swapDart a b))).Perm (faceArcs after) := by
  have Hflat : before.flatten.Perm
      ((j.first.rotated ++ j.second.rotated) ++ j.second.rest.flatten) :=
    j.first.flat_perm.trans (by
      simpa only [List.append_assoc] using j.second.flat_perm.append_left j.first.rotated)
  have hN' := Hflat.nodup_iff.mp hN
  obtain ⟨hl,hr⟩ := join_chunks_avoid a b j.first.tail j.second.tail
    ((List.nodup_append.mp hN').1)
  have hRest := remaining_avoid_of_nodup a b (j.first.rotated ++ j.second.rotated)
    j.second.rest hN' (List.mem_append_left _ List.mem_cons_self)
      (List.mem_append_right _ List.mem_cons_self)
  have hBook : (faceArcs before).Perm
      (faceArcs [j.first.rotated,j.second.rotated] ++ faceArcs j.second.rest) := by
    have H := j.second.arc_perm.append_left (cycleArcs j.first.rotated)
    exact j.first.arc_perm.trans (by simpa [faceArcs, List.append_assoc] using H)
  have hRestPerm :
      ((faceArcs j.second.rest).map (mapSource (swapDart a b))).Perm (faceArcs j.second.rest) := by
    rw [swap_faceArcs_unchanged a b j.second.rest hRest]
  apply (hBook.map (mapSource (swapDart a b))).trans
  simpa only [j.merged, List.map_append, faceArcs, List.flatMap_cons, Front.rotated] using
    (join_faces a b j.first.tail j.second.tail hl hr).append hRestPerm

omit [DecidableEq α] in
theorem VertexJoin.length_delta {a b : α} {before after : FaceBook α}
    (j : VertexJoin a b before after) : before.length = after.length + 1 := by
  have H := congrArg List.length j.merged
  simp only [List.length_cons] at H
  rw [j.first.len, j.second.len, H]

omit [DecidableEq α] in
theorem VertexJoin.nonempty_words {a b : α} {before after : FaceBook α}
    (j : VertexJoin a b before after) (h : ∀ w ∈ before, w ≠ []) :
    ∀ w ∈ after, w ≠ [] := by
  intro w hw
  rw [j.merged] at hw
  rcases List.mem_cons.mp hw with (rfl | hw)
  · simp
  exact h w (j.first.rest_mem (j.second.rest_mem hw))

/-- Vertices connected through an initial cyclic vertex word and the
specified prefix of chosen forest edges. This definition does not assume
acyclicity, connectivity, a specific graph library, or embedding. -/
inductive ForestReach (initial : FaceBook α) (used : List (α × α)) : α → α → Prop
  | refl (a : α) : ForestReach initial used a a
  | vertex {a b : α} : SameWord initial a b → ForestReach initial used a b
  | edge {a b : α} : (a,b) ∈ used → ForestReach initial used a b
  | symm {a b : α} : ForestReach initial used a b → ForestReach initial used b a
  | trans {a b c : α} : ForestReach initial used a b →
      ForestReach initial used b c → ForestReach initial used a c

omit [DecidableEq α] in
theorem ForestReach.mono {initial : FaceBook α} {left right : List (α × α)}
    (h : ∀ p ∈ left, p ∈ right) {a b : α} (r : ForestReach initial left a b) :
    ForestReach initial right a b := by
  induction r with
  | refl a => exact .refl a
  | vertex h => exact .vertex h
  | edge he => exact .edge (h _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

omit [DecidableEq α] in
theorem VertexJoin.sameWord_reaches {a b : α} {before after initial : FaceBook α}
    (j : VertexJoin a b before after) (used : List (α × α))
    (h : ∀ x y, SameWord before x y → ForestReach initial used x y) :
    ∀ x y, SameWord after x y → ForestReach initial ((a,b) :: used) x y := by
  have lift {x y : α} (hh : ForestReach initial used x y) :
      ForestReach initial ((a,b) :: used) x y :=
    ForestReach.mono (fun _ hp => List.mem_cons_of_mem _ hp) hh
  have edge : ForestReach initial ((a,b) :: used) a b := ForestReach.edge List.mem_cons_self
  have sameA (x : α) (hx : x ∈ j.first.rotated) :
      ForestReach initial ((a,b) :: used) a x :=
    lift (h a x ⟨j.first.original, j.first.original_mem,
      j.first.rotated_perm.mem_iff.mpr List.mem_cons_self,
      j.first.rotated_perm.mem_iff.mpr hx⟩)
  have sameB (x : α) (hx : x ∈ j.second.rotated) :
      ForestReach initial ((a,b) :: used) b x :=
    lift (h b x ⟨j.second.original, j.first.rest_mem j.second.original_mem,
      j.second.rotated_perm.mem_iff.mpr List.mem_cons_self,
      j.second.rotated_perm.mem_iff.mpr hx⟩)
  have fromA (x : α) (hx : x ∈ a :: (j.second.tail ++ b :: j.first.tail)) :
      ForestReach initial ((a,b) :: used) a x := by
    rcases List.mem_cons.mp hx with (he | hx)
    · rw [he]
      exact .refl a
    rcases List.mem_append.mp hx with (h | h)
    · exact edge.trans (sameB x (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp h with (he | h)
    · rw [he]
      exact edge
    · exact sameA x (List.mem_cons_of_mem _ h)
  intro x y ⟨w, hw, hx, hy⟩
  rw [j.merged] at hw
  rcases List.mem_cons.mp hw with (rfl | hw)
  · exact (fromA x hx).symm.trans (fromA y hy)
  exact lift (h x y ⟨w,j.first.rest_mem (j.second.rest_mem hw), hx,hy⟩)

/-- Chronological acyclicity (each pair links different initial-vertex
components of the previously used forest pairs). -/
def freshForest (initial : FaceBook α) (used : List (α × α)) :
    List (α × α) → Prop
  | [] => True
  | p :: ps => ¬ ForestReach initial used p.1 p.2 ∧ freshForest initial (p :: used) ps

def AcyclicBook (initial : FaceBook α) (tree : List (α × α)) : Prop :=
  ∀ p ∈ tree,
    ¬ ForestReach initial (tree.filter (fun q => decide (q ≠ p))) p.1 p.2

theorem acyclicBook_fresh_aux (initial : FaceBook α) (whole used todo : List (α × α))
    (hN : whole.Nodup) (hA : AcyclicBook initial whole)
    (hPerm : (used ++ todo).Perm whole) :
    freshForest initial used todo := by
  induction todo generalizing used with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · have hHere : p ∈ whole := hPerm.mem_iff.mp
        (List.mem_append_right _ List.mem_cons_self)
      have hd := (List.nodup_append.mp (hPerm.nodup_iff.mpr hN)).2.2
      have hSub (q : α × α) (hq : q ∈ used) :
          q ∈ whole.filter (fun q => decide (q ≠ p)) := by
        apply List.mem_filter.mpr
        exact ⟨hPerm.mem_iff.mp (List.mem_append_left _ hq),
          decide_eq_true_eq.mpr (hd q hq p List.mem_cons_self)⟩
      intro h
      exact hA p hHere (ForestReach.mono hSub h)
    · exact ih (p :: used) (List.perm_middle.symm.trans hPerm)

theorem acyclicBook_fresh (initial : FaceBook α) (tree : List (α × α))
    (hN : tree.Nodup) (hA : AcyclicBook initial tree) :
    freshForest initial [] tree :=
  acyclicBook_fresh_aux initial tree [] tree hN hA (List.Perm.refl tree)

omit [DecidableEq α] in
theorem pairedDarts_nodup_pairs (ps : List (α × α)) (h : (pairedDarts ps).Nodup) :
    ps.Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have H := List.nodup_append.mp h
    refine List.nodup_cons.mpr ⟨?_,ih H.2.1⟩
    intro hp
    have Hmem : p.1 ∈ pairedDarts ps := List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩
    exact H.2.2 p.1 List.mem_cons_self p.1 Hmem rfl

/-- An auditable sequence of joins, retaining all original darts and recording
the exact vertex-word cut used at each stage. -/
inductive JoinLog : FaceBook α → List (α × α) → FaceBook α → Prop
  | nil (fs : FaceBook α) : JoinLog fs [] fs
  | cons {fs mid gs : FaceBook α} {a b : α} {rest : List (α × α)} :
      VertexJoin a b fs mid → JoinLog mid rest gs → JoinLog fs ((a,b) :: rest) gs

theorem weave_append (tree rest arcs : List (α × α)) :
    weave (tree ++ rest) arcs = weave rest (weave tree arcs) := by
  induction tree generalizing arcs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, weave_cons_pair]
    exact ih _

/-- Every cycle-free prefix can be joined in its specified order. The
invariant connects every pair of darts in a current word through initial
vertex words and an earlier forest pair only. Thus AcyclicBook, not an
extra geometric "joinability" postulate, supplies the separate-word condition. -/
theorem spool_fresh_forest (initial fs : FaceBook α) (used tree : List (α × α))
    (hN : fs.flatten.Nodup) (hNE : ∀ w ∈ fs, w ≠ [])
    (hp : admissiblePairs fs.flatten tree)
    (hReach : ∀ a b, SameWord fs a b → ForestReach initial used a b)
    (hFresh : freshForest initial used tree) :
    ∃ gs : FaceBook α, JoinLog fs tree gs ∧
      (weave tree (faceArcs fs)).Perm (faceArcs gs) ∧
      fs.flatten.Perm gs.flatten ∧ gs.flatten.Nodup ∧ (∀ w ∈ gs, w ≠ []) ∧
      fs.length = gs.length + tree.length := by
  induction tree generalizing fs used with
  | nil => exact ⟨fs,.nil fs,List.Perm.refl _,List.Perm.refl _,hN,hNE,by simp⟩
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,_⟩ := hp (a,b) List.mem_cons_self
    have hApart : ¬ SameWord fs a b := fun he => hFresh.1 (hReach a b he)
    obtain ⟨mid,⟨j⟩⟩ := VertexJoin.exists_of_apart fs a b ha hb hApart
    have hA := j.arc_perm hN
    have hD := same_darts_of_src_perm fs mid _ hA
    obtain ⟨gs,hJ,hE,hDg,hNg,hNEg,hLg⟩ := ih mid ((a,b) :: used)
      (hD.nodup_iff.mp hN) (j.nonempty_words hNE)
      (admissiblePairs_transfer hD fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (j.sameWord_reaches used hReach) hFresh.2
    exact ⟨gs,.cons j hJ,(weave_preserves_perm ps hA).trans hE,hD.trans hDg,hNg,hNEg,
      by rw [j.length_delta, hLg, List.length_cons]; omega⟩

/-- Unfolding the acyclicity of a spanning forest into joins gives a single
cyclic boundary as soon as its length is one fewer than the vertex-word count. -/
theorem spanning_tree_boundary (initial : FaceBook α) (tree : List (α × α))
    (hN : initial.flatten.Nodup) (hNE : ∀ w ∈ initial, w ≠ [])
    (hD : (pairedDarts tree).Nodup)
    (hP : admissiblePairs initial.flatten tree)
    (hAcyclic : AcyclicBook initial tree) (hSpan : initial.length = tree.length + 1) :
    ∃ boundary : List α, JoinLog initial tree [boundary] ∧
      (weave tree (faceArcs initial)).Perm (cycleArcs boundary) ∧
      initial.flatten.Perm boundary ∧ boundary.Nodup ∧ boundary ≠ [] := by
  obtain ⟨fs,hJ,hA,hD',hN',hNE',hL⟩ := spool_fresh_forest initial initial [] tree
    hN hNE hP (fun _ _ h => .vertex h)
    (acyclicBook_fresh initial tree (pairedDarts_nodup_pairs tree hD) hAcyclic)
  have hOne : fs.length = 1 := by omega
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hOne
  subst fs
  exact ⟨b,hJ,by simpa [faceArcs] using hA,by simpa using hD',by simpa using hN',
    hNE' b List.mem_cons_self⟩

/-- Euler-2 on the original rotation book, plus a spanning tree of the vertex
incidence data, implies a one-boundary noninterleaving residual matching. Tree
darts are kept in the boundary as inactive spacers. -/
theorem euler₂_tree_to_room (initial : FaceBook α) (tree chords : List (α × α))
    (hN : initial.flatten.Nodup) (hNE : ∀ w ∈ initial, w ≠ [])
    (hD : (pairedDarts (tree ++ chords)).Nodup)
    (hP : admissiblePairs initial.flatten (tree ++ chords))
    (hAcyclic : AcyclicBook initial tree) (hSpan : initial.length = tree.length + 1)
    (gs : FaceBook α) (hG : gs.flatten.Nodup) (hGE : ∀ w ∈ gs, w ≠ [])
    (hBook : (weave (tree ++ chords) (faceArcs initial)).Perm (faceArcs gs))
    (hEuler : gs.length + initial.length = (tree ++ chords).length + 2) :
    ∃ boundary : List α, JoinLog initial tree [boundary] ∧
      initial.flatten.Perm boundary ∧ boundary.Nodup ∧ boundary ≠ [] ∧
      (weave chords (cycleArcs boundary)).Perm (faceArcs gs) ∧
      ¬ interleaves boundary chords := by
  have H := List.nodup_append.mp (by simpa [pairedDarts, List.flatMap_append] using hD :
    (pairedDarts tree ++ pairedDarts chords).Nodup)
  have hT : admissiblePairs initial.flatten tree :=
    fun p hp => hP p (List.mem_append_left _ hp)
  obtain ⟨w,hJ,hTArc,hW,hWN,hWNE⟩ := spanning_tree_boundary initial tree
    hN hNE H.1 hT hAcyclic hSpan
  have hChord : admissiblePairs w chords := admissiblePairs_transfer hW
    fun p hp => hP p (List.mem_append_right _ hp)
  have hE : gs.length = chords.length + 1 := by
    simp only [List.length_append] at hEuler
    omega
  rw [weave_append] at hBook
  have hB := (weave_preserves_perm chords hTArc).symm.trans hBook
  exact ⟨w,hJ,hW,hWN,hWNE,hB,euler₂_noInterleaving w chords gs hWN H.2.1 hChord hG hGE hB hE⟩

omit [DecidableEq α] in
theorem ForestReach.project {V : Type} (initial : FaceBook α) (used : List (α × α))
    (tag : α → V) (rel : V → V → Prop)
    (hrefl : ∀ v, rel v v) (hsymm : ∀ {u v}, rel u v → rel v u)
    (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (hword : ∀ a b, SameWord initial a b → tag a = tag b)
    (hused : ∀ p ∈ used, rel (tag p.1) (tag p.2)) {a b : α}
    (h : ForestReach initial used a b) : rel (tag a) (tag b) := by
  induction h with
  | refl a => exact hrefl (tag a)
  | vertex h =>
    rw [hword _ _ h]
    exact hrefl _
  | edge h => exact hused _ h
  | symm _ ih => exact hsymm ih
  | trans _ _ ih1 ih2 => exact htrans ih1 ih2

/-- A graph library can supply ordinary connectivity of vertices after removing
one forest edge as `rel p`. Initial dart words only have to certify their
physical vertex tags. This is equivalent to the usual edge-deletion witness
of acyclicity, and there is no assumption about drawn rotations. -/
theorem acyclicBook_of_vertex_connectivity {V : Type} (initial : FaceBook α)
    (tree : List (α × α)) (tag : α → V)
    (rel : (α × α) → V → V → Prop)
    (hword : ∀ a b, SameWord initial a b → tag a = tag b)
    (hrefl : ∀ p v, rel p v v) (hsymm : ∀ p {u v}, rel p u v → rel p v u)
    (htrans : ∀ p {u v w}, rel p u v → rel p v w → rel p u w)
    (hedge : ∀ p q, q ∈ tree → q ≠ p → rel p (tag q.1) (tag q.2))
    (hacyclic : ∀ p ∈ tree, ¬ rel p (tag p.1) (tag p.2)) :
    AcyclicBook initial tree := by
  intro p hp h
  apply hacyclic p hp
  exact ForestReach.project initial _ tag (rel p) (hrefl p) (hsymm p) (htrans p) hword
    (fun q hq =>
      let H := List.mem_filter.mp hq
      hedge p q H.1 (of_decide_eq_true H.2)) h

theorem weave_reverse_inverse (ps arcs : List (α × α)) :
    weave ps.reverse (weave ps arcs) = arcs := by
  induction ps generalizing arcs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, weave_append]
    simp only [weave, ih]
    exact edge_source_swap_inverse arcs p.1 p.2

theorem weave_disjoint_inverse (ps arcs : List (α × α))
    (h : (pairedDarts ps).Nodup) : weave ps (weave ps arcs) = arcs := by
  rw [weave_disjoint_perm (List.reverse_perm (l := ps)).symm h, weave_reverse_inverse]

/-- Every retained tree-marker pair is likewise noninterleaving in the
contracted room. Indeed, reactivating the forest swaps recovers the original
vertex words, whose number is exactly one more than the number of tree edges.
The addition of this assertion does not depend on a surface embedding. -/
theorem spanning_tree_separators (initial : FaceBook α) (tree : List (α × α))
    (hN : initial.flatten.Nodup) (hNE : ∀ w ∈ initial, w ≠ [])
    (hD : (pairedDarts tree).Nodup) (hP : admissiblePairs initial.flatten tree)
    (hAcyclic : AcyclicBook initial tree) (hSpan : initial.length = tree.length + 1) :
    ∃ boundary : List α, JoinLog initial tree [boundary] ∧
      (weave tree (faceArcs initial)).Perm (cycleArcs boundary) ∧
      initial.flatten.Perm boundary ∧ boundary.Nodup ∧ boundary ≠ [] ∧
      ¬ interleaves boundary tree := by
  obtain ⟨w,hJ,hA,hW,hWN,hWNE⟩ := spanning_tree_boundary initial tree
    hN hNE hD hP hAcyclic hSpan
  have H := (weave_preserves_perm tree hA).symm
  rw [weave_disjoint_inverse tree (faceArcs initial) hD] at H
  exact ⟨w,hJ,hA,hW,hWN,hWNE,euler₂_noInterleaving w tree initial hWN hD
    (admissiblePairs_transfer hW hP) hN hNE H hSpan⟩

/-- This direct corollary can be used without choosing a new boundary:
the exact rotated word supplied by an already chosen join log has compatible
tree-marker separators. -/
theorem existing_boundary_tree_separators (initial : FaceBook α)
    (tree : List (α × α)) (w : List α)
    (hN : initial.flatten.Nodup) (hNE : ∀ u ∈ initial, u ≠ [])
    (hD : (pairedDarts tree).Nodup) (hP : admissiblePairs initial.flatten tree)
    (hSpan : initial.length = tree.length + 1)
    (hA : (weave tree (faceArcs initial)).Perm (cycleArcs w))
    (hW : initial.flatten.Perm w) :
    ¬ interleaves w tree := by
  have H := (weave_preserves_perm tree hA).symm
  rw [weave_disjoint_inverse tree (faceArcs initial) hD] at H
  exact euler₂_noInterleaving w tree initial (hW.nodup_iff.mp hN) hD
    (admissiblePairs_transfer hW hP) hN hNE H hSpan

end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.VertexJoin.arc_perm
#print axioms Kuratowski.Rotation.spanning_tree_boundary
#print axioms Kuratowski.Rotation.euler₂_tree_to_room

#print axioms Kuratowski.Rotation.acyclicBook_of_vertex_connectivity

#print axioms Kuratowski.Rotation.existing_boundary_tree_separators
