import WitnessCuts
import Mathlib.Data.Fintype.EquivFin

/-! Normalization of branch and edge names. An automorphism is read
from new labels to old labels. All path members and old-core labels
are transported literally, including an orientation reversal. -/
namespace Kuratowski.FiniteWitness
open TwoPartWitness (OldVertex)
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] vertexDE edgeDE
universe u v
variable {K : Kind} {V : Type u} {E : Type v} {G : Graph V E}

structure Aut (K : Kind) where
  v : Equiv.Perm K.Vertex
  e : Equiv.Perm K.Edge
  respects : ∀ i, K.graph.Joins (e i) (v (K.graph.ends i).1) (v (K.graph.ends i).2)

namespace Aut

theorem simple (K : Kind) : K.graph.IsSimple := by
  unfold Graph.IsSimple Graph.Loopless Graph.Joins
  cases K <;> decide +kernel

def induced (p : Equiv.Perm K.Vertex) (f : K.Edge → K.Edge)
    (h : ∀ i, K.graph.Joins (f i) (p (K.graph.ends i).1) (p (K.graph.ends i).2)) :
    Aut K where
  v := p
  e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr (by
    refine ⟨?_,rfl⟩
    intro i j hij
    apply (simple K).2
    have hi := h i
    rw [hij] at hi
    rcases hi with hi|hi <;> rcases h j with hj|hj
    · exact .inl (Prod.ext (p.injective (congrArg Prod.fst (hi.symm.trans hj)))
        (p.injective (congrArg Prod.snd (hi.symm.trans hj))))
    · exact .inr (Prod.ext (p.injective (congrArg Prod.fst (hi.symm.trans hj)))
        (p.injective (congrArg Prod.snd (hi.symm.trans hj))))
    · exact .inr (Prod.ext (p.injective (congrArg Prod.snd (hi.symm.trans hj)))
        (p.injective (congrArg Prod.fst (hi.symm.trans hj))))
    · exact .inl (Prod.ext (p.injective (congrArg Prod.snd (hi.symm.trans hj)))
        (p.injective (congrArg Prod.fst (hi.symm.trans hj))))))
  respects := h

def fiveEdge (p : Equiv.Perm (Fin 5)) (j : Kind.K5.Edge) : Kind.K5.Edge :=
  if h : p j.val.1 < p j.val.2 then ⟨(p j.val.1,p j.val.2),h⟩
  else ⟨(p j.val.2,p j.val.1),lt_of_le_of_ne (le_of_not_gt h)
    (fun he => (ne_of_lt j.property) (p.injective he.symm))⟩

def five (p : Equiv.Perm (Fin 5)) : Aut .K5 := induced (K:=.K5) p (fiveEdge p) (by
  intro i
  unfold fiveEdge
  split
  · exact .inl rfl
  · exact .inr rfl)

def six (p q : Equiv.Perm (Fin 3)) (swap : Bool) : Aut .K33 :=
  match swap with
  | false => induced (K:=.K33) (Equiv.sumCongr p q) (fun j => (p j.1,q j.2)) (fun _ => .inl rfl)
  | true => induced (K:=.K33) ((Equiv.sumCongr p q).trans (Equiv.sumComm _ _))
      (fun j => (q j.2,p j.1)) (fun _ => .inr rfl)

theorem five_vertex (p : Equiv.Perm (Fin 5)) (v : Fin 5) : (five p).v v = p v := rfl
theorem five_edge (p : Equiv.Perm (Fin 5)) (j : Kind.K5.Edge) :
    (five p).e j = fiveEdge p j := rfl

theorem six_edge (p q : Equiv.Perm (Fin 3)) (j : Kind.K33.Edge) :
    (six p q false).e j = (p j.1,q j.2) := rfl

theorem six_edge_swap (p q : Equiv.Perm (Fin 3)) (j : Kind.K33.Edge) :
    (six p q true).e j = (q j.2,p j.1) := rfl

variable (A : Aut K) (D : Subdivision K.graph G)

def wire (i : K.Edge) :
    G.Path (D.branch (A.v (K.graph.ends i).1)) (D.branch (A.v (K.graph.ends i).2)) :=
  if h : K.graph.ends (A.e i) = (A.v (K.graph.ends i).1,A.v (K.graph.ends i).2) then
    (D.wire (A.e i)).relabelEnds (congrArg D.branch (congrArg Prod.fst h))
      (congrArg D.branch (congrArg Prod.snd h))
  else
    let h' := (A.respects i).resolve_left h
    (D.wire (A.e i)).reverse.relabelEnds (congrArg D.branch (congrArg Prod.snd h'))
      (congrArg D.branch (congrArg Prod.fst h'))

private theorem wires (i : K.Edge) : (A.wire D i).edges = (D.wire (A.e i)).edges := by
  unfold wire
  split
  · rfl
  · exact (D.wire (A.e i)).reverse_edges

private theorem interiors (i : K.Edge) (x : V) :
    (A.wire D i).Interior x ↔ (D.wire (A.e i)).Interior x := by
  unfold wire
  split
  · rfl
  · exact (D.wire (A.e i)).reverse_interior x

def on : Subdivision K.graph G where
  branch := A.v.toEmbedding.trans D.branch
  wire := A.wire D
  interior_avoids_branch := fun i j h =>
    D.interior_avoids_branch (A.e i) (A.v j) ((A.interiors D i _).mp h)
  internal_disjoint := fun i j h x hi hj => D.internal_disjoint _ _
      (fun he => h (A.e.injective he)) x ((A.interiors D i x).mp hi) ((A.interiors D j x).mp hj)
  edge_disjoint := by
    intro i j h
    rw [A.wires,A.wires]
    exact D.edge_disjoint _ _ (fun he => h (A.e.injective he))

theorem branch (v : K.Vertex) : (A.on D).branch v = D.branch (A.v v) := rfl
theorem wire_edges (i : K.Edge) : ((A.on D).wire i).edges = (D.wire (A.e i)).edges := A.wires D i
theorem interior (i : K.Edge) (x : V) :
    ((A.on D).wire i).Interior x ↔ (D.wire (A.e i)).Interior x := A.interiors D i x

theorem length (i : K.Edge) : ((A.on D).wire i).length = (D.wire (A.e i)).length := by
  change (A.wire D i).length = _
  unfold wire
  split <;> rfl

private def visits {a b : V} (P : G.Path a b) (x : V) : Prop := ∃ j, P.vertex j = x

theorem vertex (i : K.Edge) (x : V) :
    (∃ j, ((A.on D).wire i).vertex j=x) ↔ (∃ j, (D.wire (A.e i)).vertex j=x) := by
  change visits (A.wire D i) x ↔ visits (D.wire (A.e i)) x
  unfold wire
  split
  · rfl
  · constructor
    · rintro ⟨j,h⟩
      exact ⟨j.rev,h⟩
    · rintro ⟨j,h⟩
      exact ⟨j.rev,by change (D.wire (A.e i)).vertex j.rev.rev=x; simpa using h⟩

theorem edges : (A.on D).edges = D.edges := by
  ext e
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    rw [A.wire_edges] at hi
    exact ⟨A.e i,hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := A.e.surjective j
    exact ⟨i,by rw [A.wire_edges]; exact hj⟩

theorem old (x : V) : OldVertex (A.on D) x ↔ OldVertex D x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨A.e i,(A.vertex D i x).mp hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := A.e.surjective j
    exact ⟨i,(A.vertex D i x).mpr hj⟩

#print axioms five
#print axioms six
#print axioms on
#print axioms old
end Aut
end
end Kuratowski.FiniteWitness

