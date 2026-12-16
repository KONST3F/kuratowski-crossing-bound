import TripodDecode
import PathSlices

/-! Literal one-part K3,3 tripod witnesses. Replace a column of the old
subdivision by genuine paths into the exterior tripod center. -/
namespace Kuratowski.K33Tripod
open Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

abbrev Core := Subdivision (Kind.graph Kind.K33) G
abbrev Left : Type := Fin 3
abbrev Right : Type := Fin 3

def replacementBranch (D : Core (G:=G)) (b : Right) (middle : V) :
    Kind.K33.Vertex → V :=
  Sum.elim (fun i => D.branch (Sum.inl i))
    (fun j => if j=b then middle else D.branch (Sum.inr j))

theorem replacementBranch_inj (D : Core (G:=G)) (b : Right) (middle : V)
    (fresh : ∀ v, middle ≠ D.branch v) :
    Function.Injective (replacementBranch D b middle) := by
  intro u v he
  cases u with
  | inl i =>
    cases v with
    | inl j => exact D.branch.injective he
    | inr j =>
      by_cases hj : j=b
      · simp [replacementBranch,hj] at he
        exact False.elim (fresh (Sum.inl i) he.symm)
      · have hh : D.branch (Sum.inl i) = D.branch (Sum.inr j) := by simp [replacementBranch,hj] at he
        cases D.branch.injective hh
  | inr i =>
    cases v with
    | inl j =>
      by_cases hi : i=b
      · simp [replacementBranch,hi] at he
        exact False.elim (fresh (Sum.inl j) he)
      · have hh : D.branch (Sum.inr i) = D.branch (Sum.inl j) := by simp [replacementBranch,hi] at he
        cases D.branch.injective hh
    | inr j =>
      by_cases hi : i=b <;> by_cases hj : j=b
      · rw [hi,hj]
      · simp [replacementBranch,hi,hj] at he
        exact False.elim (fresh (Sum.inr j) he)
      · simp [replacementBranch,hi,hj] at he
        exact False.elim (fresh (Sum.inr i) he.symm)
      · have hh : D.branch (Sum.inr i) = D.branch (Sum.inr j) := by
          simpa [replacementBranch,hi,hj] using he
        exact D.branch.injective hh

structure Column (D : Core (G:=G)) (b : Right) (middle : V) where
  fresh : ∀ v, middle ≠ D.branch v
  spoke : ∀ i : Left, G.Path (D.branch (Sum.inl i)) middle
  avoidBranch : ∀ i v, v ≠ Sum.inr b → ¬ (spoke i).Interior (D.branch v)
  separateSpoke : ∀ i j, i ≠ j → ∀ x, (spoke i).Interior x → ¬ (spoke j).Interior x
  separateSpokeEdges : ∀ i j, i ≠ j → Disjoint (spoke i).edges (spoke j).edges
  separateRetained : ∀ i k : Left, ∀ t : Right, t ≠ b →
    ∀ x, (spoke i).Interior x → ¬ (D.wire (k,t)).Interior x
  separateRetainedEdges : ∀ i k : Left, ∀ t : Right, t ≠ b →
    Disjoint (spoke i).edges (D.wire (k,t)).edges

namespace Column
variable {D : Core (G:=G)} {b : Right} {middle : V} (C : Column D b middle)

def branch : Kind.K33.Vertex ↪ V :=
  ⟨replacementBranch D b middle,replacementBranch_inj D b middle C.fresh⟩

@[simp] theorem branch_left (i : Left) : C.branch (Sum.inl i)=D.branch (Sum.inl i) := rfl
@[simp] theorem branch_center : C.branch (Sum.inr b)=middle := by
  change (if b=b then middle else D.branch (Sum.inr b)) = middle
  rw [ite_eq_left rfl]
theorem branch_right_of_ne (j : Right) (hj : j ≠ b) :
    C.branch (Sum.inr j)=D.branch (Sum.inr j) := by
  change (if j=b then middle else D.branch (Sum.inr j)) = D.branch (Sum.inr j)
  rw [ite_eq_right hj]

def wire (k : Kind.K33.Edge) : G.Path (C.branch (Sum.inl k.1)) (C.branch (Sum.inr k.2)) :=
  if h : k.2=b then (C.spoke k.1).relabelEnds rfl (by rw [h,C.branch_center])
  else (D.wire k).relabelEnds rfl (C.branch_right_of_ne k.2 h).symm

theorem wire_spoke_edges {k : Kind.K33.Edge} (h : k.2=b) :
    (C.wire k).edges=(C.spoke k.1).edges := by
  rw [wire,dite_eq_left h,Graph.Path.relabelEnds_edges]

theorem wire_kept_edges {k : Kind.K33.Edge} (h : k.2≠b) :
    (C.wire k).edges=(D.wire k).edges := by
  rw [wire,dite_eq_right h,Graph.Path.relabelEnds_edges]

theorem wire_spoke_interior {k : Kind.K33.Edge} (h : k.2=b) (x : V) :
    (C.wire k).Interior x ↔ (C.spoke k.1).Interior x := by
  rw [wire,dite_eq_left h,Graph.Path.relabelEnds_interior]

theorem wire_kept_interior {k : Kind.K33.Edge} (h : k.2≠b) (x : V) :
    (C.wire k).Interior x ↔ (D.wire k).Interior x := by
  rw [wire,dite_eq_right h,Graph.Path.relabelEnds_interior]

def RefusesMiddle (_C : Column D b middle) : Prop := ∀ k : Kind.K33.Edge, k.2 ≠ b → ¬ (D.wire k).Interior middle

def witness (hm : C.RefusesMiddle) : Core (G:=G) where
  branch := C.branch
  wire := C.wire
  interior_avoids_branch := by
    intro k v hq
    by_cases hk : k.2=b
    · have hq := (C.wire_spoke_interior hk _).mp hq
      cases v with
      | inl i => exact C.avoidBranch _ _ (by simp) hq
      | inr j =>
        by_cases hj : j=b
        · subst j
          rw [C.branch_center] at hq
          exact (C.spoke _).interior_ne_end hq rfl
        · rw [C.branch_right_of_ne _ hj] at hq
          exact C.avoidBranch _ _ (by simpa using hj) hq
    · have hq := (C.wire_kept_interior hk _).mp hq
      cases v with
      | inl i => exact D.interior_avoids_branch _ _ hq
      | inr j =>
        by_cases hj : j=b
        · subst j
          rw [C.branch_center] at hq
          exact hm _ hk hq
        · rw [C.branch_right_of_ne _ hj] at hq
          exact D.interior_avoids_branch _ _ hq
  internal_disjoint := by
    intro k m hkm x hk hm
    by_cases a : k.2=b <;> by_cases b' : m.2=b
    · rw [C.wire_spoke_interior a] at hk
      rw [C.wire_spoke_interior b'] at hm
      exact C.separateSpoke _ _ (fun h => hkm (Prod.ext h (a.trans b'.symm))) _ hk hm
    · exact C.separateRetained _ _ _ b' _ ((C.wire_spoke_interior a _).mp hk)
        ((C.wire_kept_interior b' _).mp hm)
    · exact C.separateRetained _ _ _ a _ ((C.wire_spoke_interior b' _).mp hm)
        ((C.wire_kept_interior a _).mp hk)
    · exact D.internal_disjoint _ _ hkm _ ((C.wire_kept_interior a _).mp hk)
        ((C.wire_kept_interior b' _).mp hm)
  edge_disjoint := by
    intro k m hkm
    by_cases a : k.2=b <;> by_cases b' : m.2=b
    · rw [C.wire_spoke_edges a,C.wire_spoke_edges b']
      exact C.separateSpokeEdges _ _ (fun h => hkm (Prod.ext h (a.trans b'.symm)))
    · rw [C.wire_spoke_edges a,C.wire_kept_edges b']
      exact C.separateRetainedEdges _ _ _ b'
    · rw [C.wire_kept_edges a,C.wire_spoke_edges b']
      exact (C.separateRetainedEdges _ _ _ a).symm
    · rw [C.wire_kept_edges a,C.wire_kept_edges b']
      exact D.edge_disjoint _ _ hkm

theorem mem_witness_exact (hm : C.RefusesMiddle) (e : E) :
    e ∈ (C.witness hm).edges ↔
      (∃ i : Left, e ∈ (C.spoke i).edges) ∨ ∃ k : Kind.K33.Edge, k.2≠b ∧ e ∈ (D.wire k).edges := by
  rw [Subdivision.mem_edges]
  constructor
  · rintro ⟨k,h⟩
    change e∈(C.wire k).edges at h
    by_cases hk : k.2=b
    · exact .inl ⟨k.1,C.wire_spoke_edges hk ▸ h⟩
    · exact .inr ⟨k,hk,C.wire_kept_edges hk ▸ h⟩
  · rintro (⟨i,hi⟩|⟨k,hk,he⟩)
    · exact ⟨(i,b),(C.wire_spoke_edges (k := (i,b)) rfl).symm ▸ hi⟩
    · exact ⟨k,(C.wire_kept_edges hk).symm ▸ he⟩

end Column


namespace Exterior

variable {D : Core (G:=G)} {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)

def BetweenCore (D : Core (G:=G)) (T : Tripod G leaf middle) : Prop :=
  Disjoint D.edges T.trace ∧
  ∀ i : Fin 3, ∀ j : Fin ((T.arm i).length+1), j≠0 →
    ∀ k : Kind.K33.Edge, ∀ l, (D.wire k).vertex l ≠ (T.arm i).vertex j

theorem branch_on_wire (D : Core (G:=G)) (v : Kind.K33.Vertex) :
    ∃ k : Kind.K33.Edge, ∃ l : Fin ((D.wire k).length+1), (D.wire k).vertex l = D.branch v := by
  cases v with
  | inl x => exact ⟨(x,0),0,(D.wire (x,0)).first⟩
  | inr y => exact ⟨(0,y),Fin.last _,(D.wire (0,y)).last⟩

theorem middle_ne_old (h : BetweenCore D T) (k : Kind.K33.Edge) (l : Fin ((D.wire k).length+1)) :
    (D.wire k).vertex l ≠ middle := by
  let i : Fin 3 := 0
  have hn : Fin.last (T.arm i).length ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    have hp := (T.arm i).positive
    change (T.arm i).length=0 at hh
    omega
  have hh := h.2 i (Fin.last (T.arm i).length) hn k l
  rwa [(T.arm i).last] at hh

theorem middle_ne_branch (h : BetweenCore D T) (v : Kind.K33.Vertex) :
    middle ≠ D.branch v := by
  obtain ⟨k,l,he⟩ := branch_on_wire D v
  exact fun hv => middle_ne_old T h k l (he.trans hv.symm)

theorem arm_interior_ne_old (h : BetweenCore D T) {i : Fin 3} {x : V}
    (hi : (T.arm i).Interior x) (k : Kind.K33.Edge) (l : Fin ((D.wire k).length+1)) :
    (D.wire k).vertex l ≠ x := by
  obtain ⟨j,hj,_,he⟩ := hi
  exact fun hx => h.2 i j hj k l (hx.trans he.symm)

theorem arm_ne_branch (h : BetweenCore D T) {i : Fin 3} {x : V}
    (hi : (T.arm i).Interior x) (v : Kind.K33.Vertex) : x ≠ D.branch v := by
  obtain ⟨k,l,he⟩ := branch_on_wire D v
  exact fun hx => arm_interior_ne_old T h hi k l (he.trans hx.symm)

theorem separated_interiors {i j : Fin 3} (hne : i ≠ j) {x : V}
    (hi : (T.arm i).Interior x) (hj : (T.arm j).Interior x) : False := by
  obtain ⟨a,_,hn,ha⟩ := hi
  obtain ⟨b,_,_,hb⟩ := hj
  exact hn ((T.onlyCenter i j hne a b (ha.trans hb.symm)).1)

theorem arm_disjoint_old (h : BetweenCore D T) (i : Left) (k : Kind.K33.Edge) :
    Disjoint (T.arm i).edges (D.wire k).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp h.1 ((D.mem_edges _).mpr ⟨k,hf⟩) (T.arm_in_trace i he)

theorem middle_refuses (h : BetweenCore D T) {b : Right} (C : Column D b middle) :
    C.RefusesMiddle := by
  intro k _ hI
  obtain ⟨l,_,_,hl⟩ := hI
  exact middle_ne_old T h k l hl

/-- S case: the three leaves are exactly the three original same-class
vertices. Choose any opposite-class position to replace by the center. -/
def allNodalColumn (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) (b : Right) : Column D b middle where
  fresh := middle_ne_branch T h
  spoke := fun i => (T.arm i).relabelEnds (leaves i) rfl
  avoidBranch := by
    intro i v _ hv
    exact arm_ne_branch T h hv v rfl
  separateSpoke := fun i j hne x hi hj => separated_interiors T hne hi hj
  separateSpokeEdges := fun i j he => T.separated i j he
  separateRetained := by
    intro i k t _ x hi hj
    obtain ⟨l,_,_,hl⟩ := hj
    exact arm_interior_ne_old T h hi (k,t) l hl
  separateRetainedEdges := fun i k t _ => arm_disjoint_old T h i (k,t)

def allNodalWitness (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) (b : Right) : Core (G:=G) :=
  (allNodalColumn T h leaves b).witness (middle_refuses T h _)

theorem allNodal_exact (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) (b : Right) (e : E) :
    e ∈ (allNodalWitness T h leaves b).edges ↔ e ∈ T.trace ∨
      ∃ k : Kind.K33.Edge, k.2≠b ∧ e ∈ (D.wire k).edges := by
  rw [allNodalWitness,Column.mem_witness_exact,T.mem_trace]
  rfl

theorem allNodal_outside (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) (b : Right) (e : E) :
    e ∈ (allNodalWitness T h leaves b).edges ∧ e ∉ D.edges ↔ e ∈ T.trace := by
  rw [allNodal_exact T h leaves b]
  constructor
  · intro ht
    rcases ht.1 with h | ⟨k,_,hk⟩
    · exact h
    · exact False.elim (ht.2 ((D.mem_edges _).mpr ⟨k,hk⟩))
  · exact fun he => ⟨.inl he,fun hh => Finset.disjoint_left.mp h.1 hh he⟩

theorem allNodal_position_encoding (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) (b : Right)
    {k : Kind.K33.Edge} {e : E} (he : e∈(D.wire k).edges) :
    e ∈ (allNodalWitness T h leaves b).edges ↔ k.2≠b := by
  rw [allNodal_exact T h leaves b]
  constructor
  · intro hh
    rcases hh with hh | ⟨j,hj,hje⟩
    · exact False.elim (Finset.disjoint_left.mp h.1 ((D.mem_edges _).mpr ⟨k,he⟩) hh)
    · by_cases eq : j=k
      · exact eq ▸ hj
      · exact False.elim (Finset.disjoint_left.mp (D.edge_disjoint _ _ eq) hje he)
  · exact fun hk => .inr ⟨k,hk,he⟩

theorem allNodal_positions_distinct (h : BetweenCore D T)
    (leaves : ∀ i, leaf i=D.branch (Sum.inl i)) {a b : Right} (hab : a ≠ b) :
    (allNodalWitness T h leaves a).edges ≠ (allNodalWitness T h leaves b).edges := by
  obtain ⟨e,he,_⟩ := (D.wire (0,a)).initial_incident
  have hb := (allNodal_position_encoding T h leaves b he).mpr hab
  intro hEq
  rw [← hEq] at hb
  exact (allNodal_position_encoding T h leaves a he).mp hb rfl

/-- The two anchored crossing requests each forbid at most the right
endpoint of their crossed old branch. A third, unrestricted pair gets
the unique remaining position. -/
theorem assign_three_positions :
    ∀ f g : Option Right, ∃ a b c : Right,
      a≠b ∧ a≠c ∧ b≠c ∧ some a≠f ∧ some b≠g := by decide

/-- A T part with two available contacts can choose a replacement
position not incident with the one crossed old branch. -/
theorem choose_avoiding (avail : Right → Prop) {a b x : Right}
    (ha : avail a) (hb : avail b) (hne : a≠b) :
    ∃ c, avail c ∧ c≠x := by
  by_cases h : a=x
  · exact ⟨b,hb,fun hb => hne (h.trans hb.symm)⟩
  · exact ⟨a,ha,h⟩

end Exterior

#print axioms Exterior.allNodal_outside
#print axioms Exterior.allNodal_position_encoding
#print axioms Exterior.assign_three_positions

namespace Tail

variable {D : Core (G:=G)} {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)
open Exterior

structure OldTail (D : Core (G:=G)) (b : Right) (r : Left) (x : V) where
  path : G.Path (D.branch (Sum.inl r)) x
  oldEdges : path.edges ⊆ D.edges
  oldVertices : ∀ i, ∃ k : Kind.K33.Edge, ∃ l : Fin ((D.wire k).length+1),
    (D.wire k).vertex l = path.vertex i
  safeBranch : ∀ y, path.Interior y ∨ y=x →
    ∀ z, z ≠ Sum.inr b → y≠D.branch z
  safeInterior : ∀ y, path.Interior y ∨ y=x →
    ∀ k : Kind.K33.Edge, k.2≠b → ¬ (D.wire k).Interior y
  safeEdges : ∀ k : Kind.K33.Edge, k.2≠b → Disjoint path.edges (D.wire k).edges

variable {b : Right} {r : Left} (A : OldTail D b r (leaf r)) (h : BetweenCore D T)

theorem old_interior_or_end {x : V} (hx : A.path.Interior x ∨ x=leaf r) :
    ∃ k : Kind.K33.Edge, ∃ l : Fin ((D.wire k).length+1), (D.wire k).vertex l=x := by
  rcases hx with ⟨i,_,_,hi⟩|rfl
  · obtain ⟨k,l,he⟩ := A.oldVertices i
    exact ⟨k,l,he.trans hi⟩
  · obtain ⟨k,l,he⟩ := A.oldVertices (Fin.last A.path.length)
    exact ⟨k,l,he.trans A.path.last⟩

include h

theorem extended_onlyJoin : A.path.OnlyJoin (T.arm r) := by
  intro i j he
  have hj : j=0 := by
    by_cases hj : j=0
    · exact hj
    · obtain ⟨k,l,hel⟩ := A.oldVertices i
      exact False.elim (h.2 r j hj k l (hel.trans he))
  refine ⟨?_,hj⟩
  apply A.path.vertex.injective
  have hh : (T.arm r).vertex j=leaf r := by rw [hj,(T.arm r).first]
  exact he.trans (hh.trans A.path.last.symm)

theorem extended_edge_disjoint : Disjoint A.path.edges (T.arm r).edges :=
  h.1.mono A.oldEdges (T.arm_in_trace r)

def extended : G.Path (D.branch (Sum.inl r)) middle :=
  A.path.appendDisjoint (T.arm r) (extended_onlyJoin T A h) (extended_edge_disjoint T A h)

theorem extended_edges :
    (extended T A h).edges = A.path.edges ∪ (T.arm r).edges := by
  rw [extended,Graph.Path.appendDisjoint_edges]

theorem extended_interior (x : V) :
    (extended T A h).Interior x ↔ (A.path.Interior x ∨ x=leaf r) ∨ (T.arm r).Interior x := by
  rw [extended,Graph.Path.appendDisjoint_interior,or_assoc]

variable (leaves : ∀ i, i≠r → leaf i=D.branch (Sum.inl i))

def spoke (i : Left) : G.Path (D.branch (Sum.inl i)) middle :=
  if hi : i=r then (extended T A h).relabelEnds (by rw [hi]) rfl
  else (T.arm i).relabelEnds (leaves i hi) rfl

theorem spoke_eq_extended_edges : (spoke T A h leaves r).edges = (extended T A h).edges := by
  rw [spoke,dite_eq_left rfl,Graph.Path.relabelEnds_edges]

theorem spoke_eq_extended_interior (x : V) :
    (spoke T A h leaves r).Interior x ↔ (extended T A h).Interior x := by
  rw [spoke,dite_eq_left rfl,Graph.Path.relabelEnds_interior]

theorem spoke_plain_edges {i : Left} (hi : i≠r) :
    (spoke T A h leaves i).edges = (T.arm i).edges := by
  rw [spoke,dite_eq_right hi,Graph.Path.relabelEnds_edges]

theorem spoke_plain_interior {i : Left} (hi : i≠r) (x : V) :
    (spoke T A h leaves i).Interior x ↔ (T.arm i).Interior x := by
  rw [spoke,dite_eq_right hi,Graph.Path.relabelEnds_interior]

theorem spoke_interior_exact (i : Left) (x : V) :
    (spoke T A h leaves i).Interior x ↔
      (T.arm i).Interior x ∨ (i=r ∧ (A.path.Interior x ∨ x=leaf r)) := by
  by_cases hh : i=r
  · subst i
    rw [spoke_eq_extended_interior,extended_interior,or_comm]
    simp
  · rw [spoke_plain_interior _ _ _ _ hh]
    simp [hh]

theorem spoke_edge_exact (i : Left) (e : E) :
    e ∈ (spoke T A h leaves i).edges ↔ e ∈ (T.arm i).edges ∨ (i=r ∧ e ∈ A.path.edges) := by
  by_cases hh : i=r
  · subst i
    rw [spoke_eq_extended_edges,extended_edges,Finset.mem_union,or_comm]
    simp
  · rw [spoke_plain_edges _ _ _ _ hh]
    simp [hh]

def column : Column D b middle where
  fresh := middle_ne_branch T h
  spoke := spoke T A h leaves
  avoidBranch := by
    intro i v hv hi
    rcases (spoke_interior_exact T A h leaves i _).mp hi with h'|h'
    · exact arm_ne_branch T h h' v rfl
    · exact A.safeBranch _ h'.2 v hv rfl
  separateSpoke := by
    intro i j hne x hi hj
    rcases (spoke_interior_exact T A h leaves i _).mp hi with hi|hi <;>
      rcases (spoke_interior_exact T A h leaves j _).mp hj with hj|hj
    · exact separated_interiors T hne hi hj
    · obtain ⟨k,l,hl⟩ := old_interior_or_end A hj.2
      exact arm_interior_ne_old T h hi k l hl
    · obtain ⟨k,l,hl⟩ := old_interior_or_end A hi.2
      exact arm_interior_ne_old T h hj k l hl
    · exact hne (hi.1.trans hj.1.symm)
  separateSpokeEdges := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    rcases (spoke_edge_exact T A h leaves i _).mp hi with hi|hi <;>
      rcases (spoke_edge_exact T A h leaves j _).mp hj with hj|hj
    · exact Finset.disjoint_left.mp (T.separated i j hne) hi hj
    · exact Finset.disjoint_left.mp h.1 (A.oldEdges hj.2) (T.arm_in_trace i hi)
    · exact Finset.disjoint_left.mp h.1 (A.oldEdges hi.2) (T.arm_in_trace j hj)
    · exact hne (hi.1.trans hj.1.symm)
  separateRetained := by
    intro i k t ht x hi hx
    rcases (spoke_interior_exact T A h leaves i _).mp hi with hi|hi
    · obtain ⟨l,_,_,hl⟩ := hx
      exact arm_interior_ne_old T h hi (k,t) l hl
    · exact A.safeInterior x hi.2 (k,t) ht hx
  separateRetainedEdges := by
    intro i k t ht
    apply Finset.disjoint_left.mpr
    intro e hi he
    rcases (spoke_edge_exact T A h leaves i _).mp hi with hi|hi
    · exact Finset.disjoint_left.mp (arm_disjoint_old T h i (k,t)) hi he
    · exact Finset.disjoint_left.mp (A.safeEdges (k,t) ht) hi.2 he

def witness : Core (G:=G) := (column T A h leaves).witness (middle_refuses T h _)

theorem witness_support (e : E) :
    e ∈ (witness T A h leaves).edges ↔
      e ∈ T.trace ∨ e ∈ A.path.edges ∨
        ∃ k : Kind.K33.Edge, k.2 ≠ b ∧ e ∈ (D.wire k).edges := by
  rw [witness,Column.mem_witness_exact,T.mem_trace]
  constructor
  · rintro (⟨i,hi⟩|⟨k,hk,h⟩)
    · rcases (spoke_edge_exact T A h leaves i e).mp hi with hi|hi
      · exact .inl ⟨i,hi⟩
      · exact .inr (.inl hi.2)
    · exact .inr (.inr ⟨k,hk,h⟩)
  · rintro (⟨i,hi⟩|he|⟨k,hk,he⟩)
    · exact .inl ⟨i,(spoke_edge_exact T A h leaves i e).mpr (.inl hi)⟩
    · exact .inl ⟨r,(spoke_edge_exact T A h leaves r e).mpr (.inr ⟨rfl,he⟩)⟩
    · exact .inr ⟨k,hk,he⟩

theorem exterior_exact (e : E) : e ∈ (witness T A h leaves).edges ∧ e ∉ D.edges ↔ e ∈ T.trace := by
  rw [witness_support T A h leaves]
  constructor
  · rintro ⟨h,hno⟩
    rcases h with h | h | ⟨k,_,hk⟩
    · exact h
    · exact False.elim (hno (A.oldEdges h))
    · exact False.elim (hno ((D.mem_edges _).mpr ⟨k,hk⟩))
  · intro he
    exact ⟨.inl he,fun hh => Finset.disjoint_left.mp h.1 hh he⟩

omit h

/-- T case: the third requested leaf is an actual opposite-class old
node; the single old tail is its retained link to the remaining node. -/
def oppositeNodeTail (D : Core (G:=G)) (b : Right) (r : Left) : OldTail D b r (D.branch (Sum.inr b)) where
  path := D.wire (r,b)
  oldEdges := fun _ h => (D.mem_edges _).mpr ⟨(r,b),h⟩
  oldVertices := fun i => ⟨(r,b),i,rfl⟩
  safeBranch := by
    intro y hy z hz he
    rcases hy with hy|rfl
    · exact D.interior_avoids_branch _ _ (he ▸ hy)
    · exact hz (D.branch.injective he.symm)
  safeInterior := by
    intro y hy k hk hi
    rcases hy with hy|rfl
    · exact D.internal_disjoint _ _ (fun h => hk (congrArg Prod.snd h.symm)) y hy hi
    · exact D.interior_avoids_branch _ _ hi
  safeEdges := fun k hk => D.edge_disjoint _ _ (fun h => hk (congrArg Prod.snd h.symm))

theorem oppositeNode_witness (h : BetweenCore D T)
    (leaves : ∀ i, i≠r → leaf i=D.branch (Sum.inl i))
    (endLeaf : leaf r = D.branch (Sum.inr b)) :
    ∃ B : Core (G:=G), (∀ e, e∈B.edges ∧ e∉D.edges ↔ e∈T.trace) ∧
      (∀ k : Kind.K33.Edge, k.2≠b → (D.wire k).edges ⊆ B.edges) := by
  let A : OldTail D b r (leaf r) := endLeaf.symm ▸ oppositeNodeTail D b r
  exact ⟨witness T A h leaves,exterior_exact T A h leaves,
    fun k hk e he => (witness_support T A h leaves e).mpr (.inr (.inr ⟨k,hk,he⟩))⟩

end Tail

#print axioms Tail.exterior_exact
#print axioms Tail.oppositeNode_witness

namespace Mixed

variable (D : Core (G:=G)) (b : Right) (r u : Left)

def ColumnPoint (x : V) : Prop :=
  x = D.branch (Sum.inr b) ∨ ∃ k : Left, (D.wire (k,b)).Interior x

def makeOldTail {x : V} (Q : G.Path (D.branch (Sum.inl r)) x)
    (hEdges : ∀ e∈Q.edges, ∃ k : Left, e ∈ (D.wire (k,b)).edges)
    (hBody : ∀ y, Q.Interior y ∨ y=x → ColumnPoint D b y) :
    Tail.OldTail D b r x where
  path := Q
  oldEdges := by
    intro e he
    obtain ⟨k,hk⟩ := hEdges e he
    exact (D.mem_edges _).mpr ⟨(k,b),hk⟩
  oldVertices := by
    intro i
    rcases Q.ends_or_interior i with rfl|rfl|hi
    · exact ⟨(r,b),0,(D.wire (r,b)).first.trans Q.first.symm⟩
    · rcases hBody x (.inr rfl) with hh|⟨k,l,_,_,hl⟩
      · exact ⟨(r,b),Fin.last _,(D.wire (r,b)).last.trans (hh.symm.trans Q.last.symm)⟩
      · exact ⟨(k,b),l,hl.trans Q.last.symm⟩
    · rcases hBody _ (.inl hi) with hh|⟨k,l,_,_,hl⟩
      · exact ⟨(r,b),Fin.last _,(D.wire (r,b)).last.trans hh.symm⟩
      · exact ⟨(k,b),l,hl⟩
  safeBranch := by
    intro y hy z hz he
    rcases hBody y hy with hh|⟨k,hk⟩
    · exact hz (D.branch.injective (he.symm.trans hh))
    · exact D.interior_avoids_branch _ _ (he ▸ hk)
  safeInterior := by
    intro y hy k hk hi
    rcases hBody y hy with hh|⟨l,hl⟩
    · exact D.interior_avoids_branch _ _ (hh ▸ hi)
    · exact D.internal_disjoint _ _ (fun h => hk (congrArg Prod.snd h.symm)) _ hl hi
  safeEdges := by
    intro k hk
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,hi⟩ := hEdges e he
    exact Finset.disjoint_left.mp (D.edge_disjoint (i,b) k (fun h => hk (congrArg Prod.snd h.symm))) hi hf

/-- Two distinct original wires in one column meet only at their common
right branch endpoint. No other old vertices/internals are identified. -/
theorem same_column_meeting (h : r≠u)
    (i : Fin ((D.wire (r,b)).length+1)) (j : Fin ((D.wire (u,b)).length+1))
    (he : (D.wire (r,b)).vertex i = (D.wire (u,b)).vertex j) :
    i=Fin.last (D.wire (r,b)).length ∧ j=Fin.last (D.wire (u,b)).length := by
  let P := D.wire (r,b)
  let Q := D.wire (u,b)
  change P.vertex i = Q.vertex j at he
  rcases P.ends_or_interior i with rfl|rfl|hI <;>
    rcases Q.ends_or_interior j with rfl|rfl|hJ
  · rw [P.first,Q.first] at he
    exact False.elim (h (Sum.inl.inj (D.branch.injective he)))
  · rw [P.first,Q.last] at he
    cases D.branch.injective he
  · rw [P.first] at he
    exact False.elim (D.interior_avoids_branch (u,b) _ (he.symm ▸ hJ))
  · rw [P.last,Q.first] at he
    cases D.branch.injective he
  · exact ⟨rfl,rfl⟩
  · rw [P.last] at he
    exact False.elim (D.interior_avoids_branch (u,b) _ (he.symm ▸ hJ))
  · rw [Q.first] at he
    exact False.elim (D.interior_avoids_branch (r,b) _ (he ▸ hI))
  · rw [Q.last] at he
    exact False.elim (D.interior_avoids_branch (r,b) _ (he ▸ hI))
  · exact False.elim (D.internal_disjoint (r,b) (u,b) (fun h' => h (congrArg Prod.fst h')) _
      hI (he.symm ▸ hJ))

variable (m : Fin ((D.wire (u,b)).length+1))
variable (hp : 0 < m.val) (hl : m.val < (D.wire (u,b)).length)
include hp hl in
theorem mark_interior : (D.wire (u,b)).Interior ((D.wire (u,b)).vertex m) :=
  ⟨m,fun he => (Nat.ne_of_gt hp) (congrArg Fin.val he),
    fun he => (Nat.ne_of_lt hl) (congrArg Fin.val he),rfl⟩

def fromRight (hl : m.val < (D.wire (u,b)).length) :
    G.Path (D.branch (Sum.inr b)) ((D.wire (u,b)).vertex m) :=
  ((D.wire (u,b)).slice m (Fin.last _) (show m < Fin.last _ from hl)).reverse.relabelEnds
    (D.wire (u,b)).last rfl

theorem fromRight_edge_old
    (hl : m.val < (D.wire (u,b)).length) {e : E}
    (he : e ∈ (fromRight D b u m hl).edges) : e ∈ (D.wire (u,b)).edges := by
  rw [fromRight,Graph.Path.relabelEnds_edges,Graph.Path.reverse_edges,Graph.Path.mem_slice_edges] at he
  obtain ⟨i,_,_,hi⟩ := he
  exact ((D.wire (u,b)).mem_edges _).mpr ⟨i,hi⟩

theorem fromRight_interior_old
    (hl : m.val < (D.wire (u,b)).length) {x : V}
    (hx : (fromRight D b u m hl).Interior x) : (D.wire (u,b)).Interior x := by
  rw [fromRight,Graph.Path.relabelEnds_interior,Graph.Path.reverse_interior] at hx
  exact (D.wire (u,b)).slice_interior hl x hx

theorem fromRight_onlyJoin
    (hl : m.val < (D.wire (u,b)).length) (hru : r≠u) :
    (D.wire (r,b)).OnlyJoin (fromRight D b u m hl) := by
  intro i j he
  let Q := D.wire (u,b)
  change Fin (Q.length-m.val+1) at j
  change (D.wire (r,b)).vertex i = Q.vertex (Q.sliceVertexIndex m (Fin.last _) j.rev) at he
  obtain ⟨hi,hj⟩ := same_column_meeting D b r u hru i _ he
  refine ⟨hi,Fin.ext ?_⟩
  have hh := congrArg Fin.val hj
  change m.val+(Q.length-m.val+1-(j.val+1)) = Q.length at hh
  have hh' : m.val < Q.length := hl
  change j.val = 0
  omega

theorem fromRight_disjoint
    (hl : m.val < (D.wire (u,b)).length) (hru : r≠u) :
    Disjoint (D.wire (r,b)).edges (fromRight D b u m hl).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hj
  exact Finset.disjoint_left.mp (D.edge_disjoint (r,b) (u,b)
    (fun h => hru (congrArg Prod.fst h))) he (fromRight_edge_old D b u m hl hj)

/-- The marked old tail follows the incident half when the mark is on
the remaining node's branch; otherwise it follows the other half via the
omitted right node. All physical edges are inherited from that column. -/
def markedTail (hp : 0 < m.val) (hl : m.val < (D.wire (u,b)).length) :
    Tail.OldTail D b r ((D.wire (u,b)).vertex m) := by
  by_cases h : r=u
  · subst r
    let P := D.wire (u,b)
    let Q := (P.slice 0 m (show (0 : Fin (P.length+1)) < m from hp)).relabelEnds P.first rfl
    refine makeOldTail D b u Q ?_ ?_
    · intro e he
      change e ∈ (P.slice 0 m (show (0 : Fin (P.length+1)) < m from hp)).edges at he
      obtain ⟨i,_,_,hi⟩ := (P.mem_slice_edges hp e).mp he
      exact ⟨u,(P.mem_edges _).mpr ⟨i,hi⟩⟩
    · intro y hy
      rcases hy with hy|rfl
      · change (P.slice 0 m (show (0 : Fin (P.length+1)) < m from hp)).Interior y at hy
        exact .inr ⟨u,P.slice_interior hp _ hy⟩
      · exact .inr ⟨u,mark_interior D b u m hp hl⟩
  · let Q := (D.wire (r,b)).appendDisjoint (fromRight D b u m hl)
      (fromRight_onlyJoin D b r u m hl h) (fromRight_disjoint D b r u m hl h)
    refine makeOldTail D b r Q ?_ ?_
    · intro e he
      change e ∈ ((D.wire (r,b)).appendDisjoint (fromRight D b u m hl) _ _).edges at he
      rw [Graph.Path.appendDisjoint_edges] at he
      rcases Finset.mem_union.mp he with hi|hi
      · exact ⟨r,hi⟩
      · exact ⟨u,fromRight_edge_old D b u m hl hi⟩
    · intro y hy
      rcases hy with hy|rfl
      · change ((D.wire (r,b)).appendDisjoint (fromRight D b u m hl) _ _).Interior y at hy
        rw [Graph.Path.appendDisjoint_interior] at hy
        rcases hy with hy|hy|hy
        · exact .inr ⟨r,hy⟩
        · exact .inl hy
        · exact .inr ⟨u,fromRight_interior_old D b u m hl hy⟩
      · exact .inr ⟨u,mark_interior D b u m hp hl⟩

variable {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)

theorem marked_witness (h : Exterior.BetweenCore D T)
    (leaves : ∀ i, i≠r → leaf i=D.branch (Sum.inl i))
    (endLeaf : leaf r = (D.wire (u,b)).vertex m)
    (hp : 0 < m.val) (hl : m.val < (D.wire (u,b)).length) :
    ∃ B : Core (G:=G), (∀ e, e∈B.edges ∧ e∉D.edges ↔ e∈T.trace) ∧
      (∀ k : Kind.K33.Edge, k.2≠b → (D.wire k).edges ⊆ B.edges) := by
  let A : Tail.OldTail D b r (leaf r) := endLeaf.symm ▸ markedTail D b r u m hp hl
  exact ⟨Tail.witness T A h leaves,Tail.exterior_exact T A h leaves,
    fun k hk e he => (Tail.witness_support T A h leaves e).mpr (.inr (.inr ⟨k,hk,he⟩))⟩

#print axioms markedTail
#print axioms marked_witness
end Mixed

#print axioms Column.witness
#print axioms Column.mem_witness_exact
end
end Kuratowski.K33Tripod
