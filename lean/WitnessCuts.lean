import WitnessCompose

/-! A uniform expansion of cut-labelled old branches plus exterior wires.
Positions on a carrier are sorted in the common label order.  Different
carriers need not be consecutive. All slicing, disjointness, and support
statements concern literal vertex and edge identities of a subdivision. -/
namespace Kuratowski.FiniteWitness
open TwoPartWitness (OldVertex)
universe u v
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

inductive Boundary (m : ℕ) where
  | start
  | mark (i : Fin m)
  | finish
  deriving DecidableEq

structure Segment (K : Kind) (m : ℕ) where
  host : K.Edge
  lo : Boundary m
  hi : Boundary m

structure Cut (K : Kind) (m l : ℕ) where
  carrier : Fin m → K.Edge
  segment : Fin l → Segment K m

abbrev Address (K : Kind) (m : ℕ) := K.Vertex ⊕ Fin m
abbrev Slot (K : Kind) (m c : ℕ) := Address K m ⊕ Fin c
abbrev Piece (l t : ℕ) := Fin l ⊕ Fin t

variable {K : Kind} {m l c t : ℕ}
def Boundary.rank : Boundary m → ℕ
  | .start => 0
  | .mark i => i.val+1
  | .finish => m+1

def address (e : K.Edge) : Boundary m → Address K m
  | .start => .inl (K.graph.ends e).1
  | .mark i => .inr i
  | .finish => .inl (K.graph.ends e).2

def origin (C : Cut K m l) (e : K.Edge) : Boundary m → Prop
  | .start => True
  | .finish => True
  | .mark i => C.carrier i=e

def withLabels (C : Cut K m l) (s : Segment K m) : Prop :=
  origin C s.host s.lo ∧ origin C s.host s.hi ∧ s.lo.rank < s.hi.rank ∧
  ∀ i, C.carrier i=s.host → (Boundary.mark i).rank ≤ s.lo.rank ∨
    s.hi.rank ≤ (Boundary.mark i).rank

def separated (s r : Segment K m) : Prop :=
  s.host = r.host → s.hi.rank ≤ r.lo.rank ∨ r.hi.rank ≤ s.lo.rank

def Valid (C : Cut K m l) : Prop :=
  (∀ i, withLabels C (C.segment i)) ∧ (∀ i j, i ≠ j → separated (C.segment i) (C.segment j))

@[instance_reducible] def vertexDE (k : Kind) : DecidableEq k.Vertex := by
  cases k <;> unfold Kind.Vertex <;> infer_instance
@[instance_reducible] def edgeDE (k : Kind) : DecidableEq k.Edge := by
  cases k <;> unfold Kind.Edge <;> infer_instance
attribute [local instance] vertexDE edgeDE

instance (C : Cut K m l) (e : K.Edge) (b : Boundary m) : Decidable (origin C e b) := by
  cases b <;> unfold origin <;> infer_instance
instance (C : Cut K m l) (s : Segment K m) : Decidable (withLabels C s) := by
  unfold withLabels; infer_instance
instance (s r : Segment K m) : Decidable (separated s r) := by
  unfold separated; infer_instance
instance (C : Cut K m l) : Decidable (Valid C) := by
  unfold Valid; infer_instance

def oldEnds (C : Cut K m l) (i : Fin l) : Slot K m c × Slot K m c :=
  let s := C.segment i
  (.inl (address s.host s.lo),.inl (address s.host s.hi))

abbrev Exterior (K : Kind) (m c t : ℕ) := Fin t → Slot K m c × Slot K m c

def graph (C : Cut K m l) (F : Exterior K m c t) : Graph (Slot K m c) (Piece l t) :=
  ⟨Sum.elim (oldEnds C) F⟩

variable {V : Type u} {E : Type v} {G : Graph V E}

structure Marks (D : Subdivision K.graph G) (C : Cut K m l) where
  pos : Fin m → ℕ
  positive : ∀ i, 0 < pos i
  below : ∀ i, pos i < (D.wire (C.carrier i)).length
  ordered : ∀ i j, C.carrier i = C.carrier j → i.val < j.val → pos i < pos j

namespace Marks

variable {D : Subdivision K.graph G} {C : Cut K m l} (M : Marks D C)

def height (e : K.Edge) : Boundary m → ℕ
  | .start => 0
  | .mark i => M.pos i
  | .finish => (D.wire e).length

theorem height_le (e : K.Edge) (b : Boundary m) (h : origin C e b) :
    M.height e b ≤ (D.wire e).length := by
  cases b with
  | start => exact Nat.zero_le _
  | finish => exact Nat.le_refl _
  | mark i =>
    obtain rfl : C.carrier i=e := h
    exact (M.below i).le

theorem height_mono {e : K.Edge} {a b : Boundary m} (ha : origin C e a)
    (hb : origin C e b) (h : a.rank ≤ b.rank) : M.height e a ≤ M.height e b := by
  cases a with
  | start => exact Nat.zero_le _
  | finish =>
    have hh := M.height_le e b hb
    cases b <;> simp only [Boundary.rank] at h <;> first | exact Nat.le_refl _ | omega
  | mark i =>
    cases b with
    | start => simp only [Boundary.rank] at h; omega
    | finish => exact M.height_le _ _ ha
    | mark j =>
      have he : C.carrier i = C.carrier j := (show C.carrier i=e from ha).trans
        (show C.carrier j=e from hb).symm
      by_cases eq : i=j
      · subst j; exact Nat.le_refl _
      · have hn : i.val ≠ j.val := fun h => eq (Fin.ext h)
        simp only [Boundary.rank] at h
        exact (M.ordered i j he (by omega)).le

theorem height_lt {e : K.Edge} {a b : Boundary m} (ha : origin C e a)
    (hb : origin C e b) (h : a.rank < b.rank) : M.height e a < M.height e b := by
  cases a with
  | start =>
    cases b with
    | start => exact (Nat.lt_irrefl _ h).elim
    | mark j => exact M.positive j
    | finish => exact (D.wire e).positive
  | finish => cases b <;> simp only [Boundary.rank] at h <;> omega
  | mark i =>
    cases b with
    | start => simp only [Boundary.rank] at h; omega
    | finish =>
      obtain rfl : C.carrier i=e := ha
      exact M.below i
    | mark j =>
      have he : C.carrier i = C.carrier j := (show C.carrier i=e from ha).trans
        (show C.carrier j=e from hb).symm
      simp only [Boundary.rank] at h
      exact M.ordered i j he (by omega)

def atIndex (e : K.Edge) (b : Boundary m) (h : origin C e b) : Fin ((D.wire e).length+1) :=
  ⟨M.height e b,Nat.lt_succ_iff.mpr (M.height_le _ _ h)⟩

def mark (i : Fin m) : V :=
  (D.wire (C.carrier i)).vertex ⟨M.pos i,Nat.lt_succ_iff.mpr (M.below i).le⟩

def place : Address K m → V := Sum.elim D.branch M.mark

theorem atIndex_place (e : K.Edge) (b : Boundary m) (h : origin C e b) :
    (D.wire e).vertex (M.atIndex e b h) = M.place (address e b) := by
  cases b with
  | start => exact (D.wire e).first
  | finish => exact (D.wire e).last
  | mark i => obtain rfl : C.carrier i=e := h; rfl

theorem mark_interior (i : Fin m) : (D.wire (C.carrier i)).Interior (M.mark i) := by
  refine ⟨⟨M.pos i,Nat.lt_succ_iff.mpr (M.below i).le⟩,?_,?_,rfl⟩
  · exact fun h => (Nat.ne_of_gt (M.positive i)) (congrArg Fin.val h)
  · exact fun h => (Nat.ne_of_lt (M.below i)) (congrArg Fin.val h)

theorem place_old (z : Address K m) : OldVertex D (M.place z) := by
  cases z with
  | inl z => exact TwoPartWitness.branch_old D z
  | inr i => exact ⟨C.carrier i,⟨M.pos i,Nat.lt_succ_iff.mpr (M.below i).le⟩,rfl⟩

theorem mark_injective : Function.Injective M.mark := by
  intro i j h
  by_cases ee : C.carrier i=C.carrier j
  · have eq := congrArg Fin.val ((D.wire (C.carrier j)).vertex.injective
      (((M.atIndex_place (C.carrier j) (.mark i) ee).trans h).trans
        (M.atIndex_place (C.carrier j) (.mark j) rfl).symm))
    change M.pos i = M.pos j at eq
    by_cases hlt : i.val < j.val
    · exact (Nat.ne_of_lt (M.ordered i j ee hlt) eq).elim
    by_cases hgt : j.val < i.val
    · exact (Nat.ne_of_lt (M.ordered j i ee.symm hgt) eq.symm).elim
    exact Fin.ext (by omega)
  · exact (D.internal_disjoint _ _ ee _ (M.mark_interior i) (h.symm ▸ M.mark_interior j)).elim

theorem place_injective : Function.Injective M.place := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (D.branch.injective h)
  · change D.branch i=M.mark j at h
    exact (D.interior_avoids_branch _ i (h.symm ▸ M.mark_interior j)).elim
  · change M.mark i=D.branch j at h
    exact (D.interior_avoids_branch _ j (h ▸ M.mark_interior i)).elim
  · exact congrArg Sum.inr (M.mark_injective h)

variable (vC : Valid C)
def oldWire (i : Fin l) :
    G.Path (M.place (address (C.segment i).host (C.segment i).lo))
      (M.place (address (C.segment i).host (C.segment i).hi)) :=
  let s := C.segment i
  let ok := vC.1 i
  ((D.wire s.host).slice (M.atIndex s.host s.lo ok.1) (M.atIndex s.host s.hi ok.2.1)
    (M.height_lt ok.1 ok.2.1 ok.2.2.1)).relabelEnds
      (M.atIndex_place _ _ _) (M.atIndex_place _ _ _)

theorem oldWire_interior (i : Fin l) (x : V) :
    (M.oldWire vC i).Interior x ↔ ∃ j : Fin ((D.wire (C.segment i).host).length+1),
      M.height (C.segment i).host (C.segment i).lo < j.val ∧
      j.val < M.height (C.segment i).host (C.segment i).hi ∧
      (D.wire (C.segment i).host).vertex j=x :=
  (D.wire (C.segment i).host).slice_interior_exact
    (l:=M.atIndex _ _ (vC.1 i).1) (r:=M.atIndex _ _ (vC.1 i).2.1)
    (M.height_lt (vC.1 i).1 (vC.1 i).2.1 (vC.1 i).2.2.1) x

theorem oldWire_edge (i : Fin l) (e : E) :
    e∈(M.oldWire vC i).edges ↔ ∃ j : Fin (D.wire (C.segment i).host).length,
      M.height (C.segment i).host (C.segment i).lo ≤ j.val ∧
      j.val < M.height (C.segment i).host (C.segment i).hi ∧
      (D.wire (C.segment i).host).edge j=e :=
  (D.wire (C.segment i).host).mem_slice_edges
    (l:=M.atIndex _ _ (vC.1 i).1) (r:=M.atIndex _ _ (vC.1 i).2.1)
    (M.height_lt (vC.1 i).1 (vC.1 i).2.1 (vC.1 i).2.2.1) e

theorem oldWire_interior_old (i : Fin l) (x : V) :
    (M.oldWire vC i).Interior x → (D.wire (C.segment i).host).Interior x :=
  (D.wire (C.segment i).host).slice_interior
    (l:=M.atIndex _ _ (vC.1 i).1) (r:=M.atIndex _ _ (vC.1 i).2.1)
    (M.height_lt (vC.1 i).1 (vC.1 i).2.1 (vC.1 i).2.2.1) x

theorem oldWire_covered (i : Fin l) : (M.oldWire vC i).edges ⊆ (D.wire (C.segment i).host).edges :=
  TwoPartWitness.slice_edges_sub _ (l:=M.atIndex _ _ (vC.1 i).1) (r:=M.atIndex _ _ (vC.1 i).2.1)
    (M.height_lt (vC.1 i).1 (vC.1 i).2.1 (vC.1 i).2.2.1)

theorem oldWire_inside (i : Fin l) : (M.oldWire vC i).edges ⊆ D.edges :=
  fun e h => (D.mem_edges e).mpr ⟨_,M.oldWire_covered vC i h⟩

theorem oldWire_internal (i : Fin l) (x : V) (h : (M.oldWire vC i).Interior x) :
    OldVertex D x := by
  obtain ⟨j,_,_,hj⟩ := M.oldWire_interior vC i x |>.mp h
  exact ⟨_,j,hj⟩

theorem oldWire_avoid (i : Fin l) (a : Address K m) :
    ¬ (M.oldWire vC i).Interior (M.place a) := by
  intro h
  cases a with
  | inl a => exact D.interior_avoids_branch _ a (M.oldWire_interior_old vC i _ h)
  | inr q =>
    let s := C.segment i
    by_cases he : C.carrier q=s.host
    · obtain ⟨j,hl,hr,hj⟩ := (M.oldWire_interior vC i _).mp h
      have hh := congrArg Fin.val ((D.wire s.host).vertex.injective
        (hj.trans (M.atIndex_place s.host (.mark q) he).symm))
      change j.val = M.height s.host (.mark q) at hh
      rcases (vC.1 i).2.2.2 q he with hq|hq
      · exact (Nat.not_lt.mpr (M.height_mono (e:=s.host) (a:=.mark q) he (vC.1 i).1 hq))
          (hh ▸ hl)
      · exact (Nat.not_lt.mpr (M.height_mono (e:=s.host) (b:=.mark q) (vC.1 i).2.1 he hq))
          (hh ▸ hr)
    · exact D.internal_disjoint _ _ (Ne.symm he) _ (M.oldWire_interior_old vC i _ h)
        (M.mark_interior q)

include vC in
private theorem separate_range {i j : Fin l} (hne : i ≠ j)
    (same : (C.segment i).host = (C.segment j).host) {x y : ℕ}
    (xl : M.height (C.segment i).host (C.segment i).lo ≤ x)
    (xr : x < M.height (C.segment i).host (C.segment i).hi)
    (yl : M.height (C.segment j).host (C.segment j).lo ≤ y)
    (yr : y < M.height (C.segment j).host (C.segment j).hi) : x ≠ y := by
  have h := vC.2 i j hne same
  have il := (vC.1 i).1
  have ir := (vC.1 i).2.1
  rw [same] at xl xr il ir
  rcases h with h|h
  · have hh := M.height_mono ir (vC.1 j).1 h
    omega
  · have hh := M.height_mono (vC.1 j).2.1 il h
    omega

private theorem indices_same {i j : K.Edge} (he : i=j) {a b : ℕ}
    {f : (e : K.Edge) → Fin ((D.wire e).length+1) ↪ V}
    (x : Fin ((D.wire i).length+1)) (y : Fin ((D.wire j).length+1))
    (hf : f i x = f j y) (hx : x.val=a) (hy : y.val=b) : a=b := by
  subst j; exact hx.symm.trans ((congrArg Fin.val ((f i).injective hf)).trans hy)

theorem oldWire_apart (i j : Fin l) (hne : i≠j) (x : V) :
    (M.oldWire vC i).Interior x → ¬ (M.oldWire vC j).Interior x := by
  intro hi hj
  by_cases hs : (C.segment i).host = (C.segment j).host
  · obtain ⟨a,al,ar,ha⟩ := (M.oldWire_interior vC i _).mp hi
    obtain ⟨b,bl,br,hb⟩ := (M.oldWire_interior vC j _).mp hj
    exact M.separate_range vC hne hs al.le ar bl.le br
      (indices_same (D:=D) (f:=fun e => (D.wire e).vertex) hs a b
        (ha.trans hb.symm) rfl rfl)
  · exact D.internal_disjoint _ _ hs _ (M.oldWire_interior_old vC i _ hi)
      (M.oldWire_interior_old vC j _ hj)

theorem oldWire_disjoint (i j : Fin l) (hne : i≠j) :
    Disjoint (M.oldWire vC i).edges (M.oldWire vC j).edges := by
  by_cases hs : (C.segment i).host = (C.segment j).host
  · apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a,al,ar,ha⟩ := (M.oldWire_edge vC i e).mp hi
    obtain ⟨b,bl,br,hb⟩ := (M.oldWire_edge vC j e).mp hj
    have eq {j k : K.Edge} (h : j=k) (a : Fin (D.wire j).length)
        (b : Fin (D.wire k).length) (hab : (D.wire j).edge a=(D.wire k).edge b) :
        a.val=b.val := by
      subst k; exact congrArg Fin.val ((D.wire j).edge.injective hab)
    exact M.separate_range vC hne hs al ar bl br (eq hs a b (ha.trans hb.symm))
  · exact (D.edge_disjoint _ _ hs).mono (M.oldWire_covered vC i) (M.oldWire_covered vC j)

end Marks
end Kuratowski.FiniteWitness
