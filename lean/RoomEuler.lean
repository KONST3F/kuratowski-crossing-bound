
import Std

/-! Exact finite ledger for inserting chords into one disk. A sign trace
comes from scanning crossing points of the new chord in increasing order.
The topological/linear input is only that the cut cells are precisely the
trace's sign states (not the desired cardinality or Euler identity). -/
namespace Kuratowski.RoomEuler

variable {α : Type} [DecidableEq α]

def flip (s : α → Bool) (x : α) : α → Bool :=
  fun i => if i = x then !s i else s i

@[simp] theorem flip_at (s : α → Bool) (x : α) : flip s x x = !s x := by simp [flip]

theorem flip_else (s : α → Bool) {x i : α} (hn : i ≠ x) :
    flip s x i = s i := by simp [flip,hn]

def trace (s : α → Bool) : List α → List (α → Bool)
  | [] => [s]
  | x :: r => s :: trace (flip s x) r

@[simp] theorem trace_length (s : α → Bool) (crossed : List α) :
    (trace s crossed).length = crossed.length+1 := by
  induction crossed generalizing s with
  | nil => rfl
  | cons a rs ih => simp [trace,ih]

theorem trace_fixed (s : α → Bool) {crossed : List α} {i : α} (hi : i ∉ crossed)
    {t : α → Bool} (ht : t ∈ trace s crossed) : t i = s i := by
  induction crossed generalizing s with
  | nil =>
    obtain rfl := List.mem_singleton.mp ht
    rfl
  | cons a rs ih =>
    obtain (rfl | htail) := List.mem_cons.mp ht
    · rfl
    · exact (ih (flip s a) (fun hr => hi (List.mem_cons_of_mem _ hr)) htail).trans
        (flip_else s (fun h => hi (List.mem_cons.mpr (Or.inl h))))

/-- Crossing each old line at most once is exactly what makes the sequence
of visited sign cells repetition-free. The first toggled coordinate remains
permanently changed in the remaining suffix. -/
theorem trace_nodup (s : α → Bool) (crossed : List α) (hN : crossed.Nodup) :
    (trace s crossed).Nodup := by
  induction crossed generalizing s with
  | nil => simp [trace]
  | cons a rs ih =>
    have H := List.nodup_cons.mp hN
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _ H.2⟩
    intro h
    have eq := trace_fixed (flip s a) H.1 h
    simp [flip] at eq

variable {S : Type}

def extensions (front back : S → Bool) (s : S) : List (S × Bool) :=
  (if front s then [(s,false)] else []) ++ (if back s then [(s,true)] else [])

def refined (front back : S → Bool) (old : List S) : List (S × Bool) :=
  old.flatMap (extensions front back)

theorem extensions_length (front back : S → Bool) (s : S)
    (h : front s = true ∨ back s = true) :
    (extensions front back s).length = 1 + (if front s && back s then 1 else 0) := by
  cases hF : front s <;> cases hB : back s <;> simp [extensions,hF,hB] at h ⊢

theorem refined_length (front back : S → Bool) (old : List S)
    (hne : ∀ s ∈ old, front s = true ∨ back s = true) :
    (refined front back old).length = old.length +
      (old.filter (fun s => front s && back s)).length := by
  induction old with
  | nil => rfl
  | cons s rs ih =>
    have H := ih (fun a ha => hne a (List.mem_cons_of_mem _ ha))
    have L := extensions_length front back s (hne s List.mem_cons_self)
    simp only [refined,List.flatMap_cons,List.length_append,List.length_cons] at H ⊢
    rw [L,H]
    by_cases h : (front s && back s) = true
    · simp [h]; omega
    · simp [h]; omega

/-- Subdivision of the disk by one chord, in the sign-state encoding. The
signs front/back are the actual indicators of existence in the two open
half-planes; every old open cell has at least one of them. The cut criterion
states only which cells see both signs, never how many. -/
structure Cut (α : Type) [DecidableEq α] where
  old : List (α → Bool)
  oldNodup : old.Nodup
  start : α → Bool
  crossed : List α
  crossedNodup : crossed.Nodup
  front : (α → Bool) → Bool
  back : (α → Bool) → Bool
  nonemptySide : ∀ s ∈ old, front s = true ∨ back s = true
  cutCell : ∀ s, s ∈ old ∧ (front s && back s) = true ↔ s ∈ trace start crossed

theorem Cut.cutCell_perm (d : Cut α) :
    (d.old.filter (fun s => d.front s && d.back s)).Perm (trace d.start d.crossed) := by
  apply (List.perm_ext_iff_of_nodup ((List.filter_sublist).nodup d.oldNodup)
    (trace_nodup d.start d.crossed d.crossedNodup)).mpr
  intro s
  exact List.mem_filter.trans (d.cutCell s)

/-- Exactly one new internal cell per chord subsegment. -/
theorem Cut.refined_count (d : Cut α) :
    (refined d.front d.back d.old).length = d.old.length + d.crossed.length + 1 := by
  have H := d.cutCell_perm.length_eq
  rw [trace_length] at H
  rw [refined_length _ _ _ d.nonemptySide,H]
  omega

structure Counts where
  vertices : Nat
  edges : Nat
  insideFaces : Nat
  deriving DecidableEq

def Counts.diskEuler (c : Counts) : Prop := c.vertices+c.insideFaces = c.edges+1

def Counts.initial (boundary : Nat) : Counts := ⟨boundary,boundary,1⟩

def Counts.insert (c : Counts) (crossings : Nat) : Counts :=
  ⟨c.vertices+crossings,c.edges+crossings+crossings+1,c.insideFaces+crossings+1⟩

theorem Counts.initial_diskEuler (boundary : Nat) : (Counts.initial boundary).diskEuler := by
  rfl

theorem Counts.insert_diskEuler (c : Counts) (n : Nat) (hc : c.diskEuler) :
    (c.insert n).diskEuler := by
  unfold Counts.diskEuler Counts.insert at *
  dsimp at *
  omega

def ledger (c : Counts) : List Nat → Counts
  | [] => c
  | n :: ns => ledger (c.insert n) ns

theorem ledger_closed (c : Counts) (events : List Nat) :
    ledger c events =
      ⟨c.vertices+events.sum,c.edges+events.length+2*events.sum,
        c.insideFaces+events.length+events.sum⟩ := by
  induction events generalizing c with
  | nil => simp [ledger]
  | cons n ns ih =>
    simp only [ledger,ih,Counts.insert,List.sum_cons,List.length_cons]
    congr 1 <;> omega

/-- The events list records every chord's crossings against earlier
chords. Each pairwise interior crossing is recorded exactly once. -/
theorem room_counts (boundary : Nat) (events : List Nat) :
    ledger (Counts.initial boundary) events =
      ⟨boundary+events.sum,boundary+events.length+2*events.sum,1+events.length+events.sum⟩ :=
  ledger_closed _ _

theorem room_euler (boundary : Nat) (events : List Nat) :
    (ledger (Counts.initial boundary) events).diskEuler := by
  rw [room_counts]
  unfold Counts.diskEuler
  dsimp
  omega

/-- Glue two disjoint auxiliary planar cellulations along one subdivided
boundary arc with k+1 vertices and k boundary edges; the side segments and
vertices are identified, not added twice. The seam can be retained as
auxiliary edges, so no face-merge premise is used. -/
def Counts.glueArc (a b : Counts) (k : Nat) : Counts :=
  ⟨a.vertices+b.vertices-(k+1),a.edges+b.edges-k,a.insideFaces+b.insideFaces⟩

theorem Counts.glueArc_diskEuler (a b : Counts) (k : Nat) (ha : a.diskEuler)
    (hb : b.diskEuler) (hv : k+1 ≤ a.vertices+b.vertices) (he : k ≤ a.edges+b.edges) :
    (a.glueArc b k).diskEuler := by
  unfold Counts.diskEuler Counts.glueArc at *
  dsimp at *
  omega

/-- A noncrossing flat corridor (rectangle with m tracks) is the same finite
ledger with no old/new intersections. It can be attached before deleting
any auxiliary seam edges. -/
theorem flat_corridor_counts (boundary tracks : Nat) :
    ledger (Counts.initial boundary) (List.replicate tracks 0) =
      ⟨boundary,boundary+tracks,1+tracks⟩ := by
  rw [room_counts]
  simp

end Kuratowski.RoomEuler

#print axioms Kuratowski.RoomEuler.Cut.refined_count
#print axioms Kuratowski.RoomEuler.room_euler
#print axioms Kuratowski.RoomEuler.Counts.glueArc_diskEuler
