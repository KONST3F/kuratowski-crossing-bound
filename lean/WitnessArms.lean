import WitnessPayment
import K33Tripod
import Mathlib.Logic.Equiv.Fin.Basic

/-! Pairing one physical path or one physical tripod with another part.
The inputs keep their original edge sets even under endpoint reversal,
permutation of leaves, or changing the old labels. -/
namespace Kuratowski.FiniteWitness
open TwoPartWitness (OldVertex)
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v
variable {K : Kind} {m l c d t r n : ℕ} {V : Type u} {E : Type v} {G : Graph V E}
    {D : Subdivision K.graph G} {C : Cut K m l} {M : Marks D C}
    {F : Exterior K m c t} {H : Exterior K m d r}

def one (a b : Address K m) : Exterior K m 0 1 := fun _ => (.inl a,.inl b)
def three (leaves : Fin 3 → Address K m) : Exterior K m 1 3 :=
  fun i => (.inl (leaves i),.inr 0)

def indexL : Slot K m c → Slot K m (c+d) :=
  Sum.map id (fun i => finSumFinEquiv (.inl i))
def indexR : Slot K m d → Slot K m (c+d) :=
  Sum.map id (fun i => finSumFinEquiv (.inr i))

def togetherRaw (F : Exterior K m c t) (H : Exterior K m d r) :
    Fin t ⊕ Fin r → Slot K m (c+d) × Slot K m (c+d) :=
  Sum.elim (fun i => (indexL (F i).1,indexL (F i).2))
    (fun j => (indexR (H j).1,indexR (H j).2))

def together (F : Exterior K m c t) (H : Exterior K m d r) : Exterior K m (c+d) (t+r) :=
  fun i => togetherRaw F H (finSumFinEquiv.symm i)

namespace Placement
section Input
variable {a b : Address K m} (P : G.Path (M.place a) (M.place b))
    (out : ∀ x, P.Interior x → ¬ OldVertex D x)
    (apart : Disjoint D.edges P.edges)

def single : Placement M (one a b) where
  center := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  centerOut := fun i => Fin.elim0 i
  wire := fun _ => P
  outside := fun _ => out
  avoids := fun _ i => Fin.elim0 i
  external := fun _ => apart
  apart := fun i j h => (h (Subsingleton.elim i j)).elim
  disjoint := fun i j h => (h (Subsingleton.elim i j)).elim

theorem single_trace : (single P out apart).trace = P.edges := by
  ext e
  rw [trace_iff]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩

variable {leaves : Fin 3 → Address K m} {o : V} (T : Tripod G (M.place ∘ leaves) o)
    (fresh : ¬ OldVertex D o)
    (armOut : ∀ i x, (T.arm i).Interior x → ¬ OldVertex D x)
    (old : Disjoint D.edges T.trace)

def triple : Placement M (three leaves) where
  center := ⟨fun _ => o,fun i j _ => Subsingleton.elim i j⟩
  centerOut := fun _ => fresh
  wire := T.arm
  outside := armOut
  avoids := fun i _ h => (T.arm i).interior_ne_end h rfl
  external := fun i => old.mono_right (T.arm_in_trace i)
  apart := fun _ _ h _ hi hj => K33Tripod.Exterior.separated_interiors T h hi hj
  disjoint := T.separated

theorem triple_trace : (triple T fresh armOut old).trace = T.trace := rfl
end Input

section Bipartite
variable {K' : Cut .K33 m l} {D' : Subdivision Kind.K33.graph G} {M' : Marks D' K'}
    {leaf : Fin 3 → Address .K33 m} {o : V}
    (T : Tripod G (M'.place ∘ leaf) o) (h : K33Tripod.Exterior.BetweenCore D' T)

def triple33 : Placement M' (three leaf) :=
  triple T (fun ⟨k,i,hv⟩ => K33Tripod.Exterior.middle_ne_old T h k i hv)
    (fun _ _ hi ⟨k,i,he⟩ => K33Tripod.Exterior.arm_interior_ne_old T h hi k i he) h.1

theorem triple33_trace : (triple33 T h).trace = T.trace := rfl
end Bipartite

variable (A : Placement M F) (B : Placement M H)

/-- Precisely the physical separation that remains between two exterior
parts. Shared anchors or terminal leaves of the old core are allowed. -/
structure Apart : Prop where
  centers : ∀ i j, A.center i ≠ B.center j
  left : ∀ i j, ¬ (A.wire i).Interior (B.center j)
  right : ∀ i j, ¬ (B.wire j).Interior (A.center i)
  interiors : ∀ i j x, (A.wire i).Interior x → ¬ (B.wire j).Interior x
  edges : Disjoint A.trace B.trace

variable (h : A.Apart B)

def centerPair : Fin (c+d) ↪ V where
  toFun := fun i => Sum.elim A.center B.center (finSumFinEquiv.symm i)
  inj' := by
    have hsum : Function.Injective (Sum.elim A.center B.center) := by
      intro i j hv
      rcases i with i|i <;> rcases j with j|j
      · exact congrArg Sum.inl (A.center.injective hv)
      · exact (h.centers i j hv).elim
      · exact (h.centers j i hv.symm).elim
      · exact congrArg Sum.inr (B.center.injective hv)
    exact hsum.comp finSumFinEquiv.symm.injective

theorem left_slot (a : Slot K m c) :
    slots M A.center a = slots M (A.centerPair B h) (indexL a) := by
  rcases a with a|a
  · rfl
  · change A.center a = Sum.elim A.center B.center
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a)))
    rw [Equiv.symm_apply_apply]
    rfl

theorem right_slot (a : Slot K m d) :
    slots M B.center a = slots M (A.centerPair B h) (indexR a) := by
  rcases a with a|a
  · rfl
  · change B.center a = Sum.elim A.center B.center
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a)))
    rw [Equiv.symm_apply_apply]
    rfl

def joint (i : Fin t ⊕ Fin r) :
    G.Path (slots M (A.centerPair B h) (togetherRaw F H i).1)
           (slots M (A.centerPair B h) (togetherRaw F H i).2) := by
  cases i with
  | inl i => exact (A.wire i).relabelEnds (A.left_slot B h _) (A.left_slot B h _)
  | inr i => exact (B.wire i).relabelEnds (A.right_slot B h _) (A.right_slot B h _)

theorem joint_avoids (i : Fin t ⊕ Fin r) (j : Fin c ⊕ Fin d) :
    ¬ (A.joint B h i).Interior (Sum.elim A.center B.center j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact A.avoids i j
  · exact h.left i j
  · exact h.right j i
  · exact B.avoids i j

theorem joint_apart (i j : Fin t ⊕ Fin r) (hne : i ≠ j) (x : V)
    (hi : (A.joint B h i).Interior x) : ¬ (A.joint B h j).Interior x := by
  rcases i with i|i <;> rcases j with j|j
  · exact A.apart i j (fun he => hne (congrArg Sum.inl he)) x hi
  · exact h.interiors i j x hi
  · exact fun hj => h.interiors j i x hj hi
  · exact B.apart i j (fun he => hne (congrArg Sum.inr he)) x hi

theorem wire_sub (i : Fin t) : (A.wire i).edges ⊆ A.trace :=
  fun _ he => (A.trace_iff _).mpr ⟨i,he⟩

theorem joint_disjoint (i j : Fin t ⊕ Fin r) (hne : i ≠ j) :
    Disjoint (A.joint B h i).edges (A.joint B h j).edges := by
  rcases i with i|i <;> rcases j with j|j
  · exact A.disjoint i j (fun he => hne (congrArg Sum.inl he))
  · exact h.edges.mono (A.wire_sub i) (B.wire_sub j)
  · exact h.edges.symm.mono (B.wire_sub i) (A.wire_sub j)
  · exact B.disjoint i j (fun he => hne (congrArg Sum.inr he))

def pair : Placement M (together F H) where
  center := A.centerPair B h
  centerOut := by
    intro i
    change ¬ OldVertex D (Sum.elim A.center B.center (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i with
    | inl j => exact A.centerOut j
    | inr j => exact B.centerOut j
  wire := fun i => A.joint B h (finSumFinEquiv.symm i)
  outside := by
    intro i
    change ∀ x, (A.joint B h (finSumFinEquiv.symm i)).Interior x → ¬ OldVertex D x
    cases finSumFinEquiv.symm i with
    | inl j => exact A.outside j
    | inr j => exact B.outside j
  avoids := fun i j => A.joint_avoids B h (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  external := by
    intro i
    change Disjoint D.edges (A.joint B h (finSumFinEquiv.symm i)).edges
    cases finSumFinEquiv.symm i with
    | inl j => exact A.external j
    | inr j => exact B.external j
  apart := fun i j hne => A.joint_apart B h _ _ (fun he => hne (finSumFinEquiv.symm.injective he))
  disjoint := fun i j hne => A.joint_disjoint B h _ _ (fun he => hne (finSumFinEquiv.symm.injective he))

theorem pair_trace [de : DecidableEq E] : (A.pair B h).trace = A.trace ∪ B.trace := by
  ext e
  rw [trace_iff,Finset.mem_union,trace_iff,trace_iff]
  change (∃ i : Fin (t+r), e ∈ (A.joint B h (finSumFinEquiv.symm i)).edges) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    cases hv : finSumFinEquiv.symm i with
    | inl j => rw [hv] at hi; exact .inl ⟨j,hi⟩
    | inr j => rw [hv] at hi; exact .inr ⟨j,hi⟩
  · rintro (⟨j,hj⟩|⟨j,hj⟩)
    · refine ⟨finSumFinEquiv (.inl j),?_⟩
      rw [Equiv.symm_apply_apply]
      exact hj
    · refine ⟨finSumFinEquiv (.inr j),?_⟩
      rw [Equiv.symm_apply_apply]
      exact hj

def packet (T : Menu C (together F H) n) {core : Finset E} (hc : D.edges=core) :
    Packet G core n where
  D := D
  same := hc
  M := M
  A := A.pair B h
  T := T

theorem packet_trace [DecidableEq E] (T : Menu C (together F H) n)
    {core : Finset E} (hc : D.edges=core) :
    (A.packet B h T hc).trace = A.trace ∪ B.trace := A.pair_trace B h

include h in
theorem native_pair [DecidableEq E] (T : Menu C (together F H) n) :
    ∃ f : Fin n → Finset E, Function.Injective f ∧
      ∀ i, IsKuratowski G (f i) ∧ f i \ D.edges = A.trace ∪ B.trace := by
  let R := A.packet B h T rfl
  refine ⟨R.output,fun i j he => R.unique (by change R.output i ∩ D.edges = R.output j ∩ D.edges; rw [he]),fun i => ?_⟩
  exact ⟨R.kuratowski _,(R.outside i).trans (A.pair_trace B h)⟩

#print axioms single
#print axioms triple
#print axioms pair_trace
#print axioms native_pair
end Placement
end
end Kuratowski.FiniteWitness

