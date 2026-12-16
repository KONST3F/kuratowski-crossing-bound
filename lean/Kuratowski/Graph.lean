import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Explicit finite undirected multigraphs with edge identities.
An unordered edge is represented by an arbitrary ordering of its two ends.
All adjacency and incidence statements are invariant under reversing that ordering.
Finiteness is imposed by the `Fintype` instances at counting interfaces. -/
namespace Kuratowski

universe u v u' v'
open scoped BigOperators

structure Graph (V : Type u) (E : Type v) where
  ends : E → V × V

namespace Graph
variable {V : Type u} {E : Type v}

def Joins (G : Graph V E) (e : E) (x y : V) : Prop :=
  G.ends e = (x,y) ∨ G.ends e = (y,x)

theorem Joins.symm {G : Graph V E} {e : E} {x y : V} (h : G.Joins e x y) :
    G.Joins e y x := Or.symm h

def Incident (G : Graph V E) (e : E) (x : V) : Prop :=
  (G.ends e).1 = x ∨ (G.ends e).2 = x

theorem Joins.incident_left {G : Graph V E} {e : E} {x y : V} (h : G.Joins e x y) :
    G.Incident e x := by
  rcases h with h|h
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (congrArg Prod.snd h)

theorem Joins.incident_right {G : Graph V E} {e : E} {x y : V} (h : G.Joins e x y) :
    G.Incident e y := h.symm.incident_left

def Loopless (G : Graph V E) : Prop := ∀ e : E, (G.ends e).1 ≠ (G.ends e).2

def IsSimple (G : Graph V E) : Prop :=
  G.Loopless ∧ ∀ {ef ff : E}, G.Joins ef (G.ends ff).1 (G.ends ff).2 → ef=ff

/-- An independently labelled virtual edge, even if a real edge has the same ends. -/
def addVirtual (G : Graph V E) (s t : V) : Graph V (Option E) :=
  ⟨fun e => e.elim (s,t) G.ends⟩

@[simp] theorem ends_virtual (G : Graph V E) (s t : V) :
    (G.addVirtual s t).ends none = (s,t) := rfl
@[simp] theorem ends_real (G : Graph V E) (s t : V) (e : E) :
    (G.addVirtual s t).ends (some e) = G.ends e := rfl

noncomputable def degreeOn (G : Graph V E) (F : Finset E) (x : V) : ℕ := by
  classical
  exact (F.filter fun e => G.Incident e x).card

/-- A nonempty simple path, specified by its consecutive vertices and edges.
Vertices are not repeated. The explicit edge injection permits convenient
finite-set operations without an arbitrary orientation for undirected edges. -/
structure Path (G : Graph V E) (s t : V) where
  length : ℕ
  positive : 0 < length
  vertex : Fin (length+1) ↪ V
  edge : Fin length ↪ E
  first : vertex 0 = s
  last : vertex (Fin.last length) = t
  adjacent : ∀ i : Fin length, G.Joins (edge i) (vertex i.castSucc) (vertex i.succ)

namespace Path
variable {G : Graph V E} {s t : V}

def edges (P : G.Path s t) : Finset E := Finset.univ.map P.edge

@[simp] theorem mem_edges (P : G.Path s t) (e : E) :
    e ∈ P.edges ↔ ∃ i : Fin P.length, P.edge i=e := by
  simp [edges]

def Interior (P : G.Path s t) (x : V) : Prop :=
  ∃ i : Fin (P.length+1), i ≠ 0 ∧ i ≠ Fin.last P.length ∧ P.vertex i=x

theorem endpoints_ne (P : G.Path s t) : s≠t := by
  intro h
  have he := P.vertex.injective (P.first.trans (h.trans P.last.symm))
  have hv := congrArg Fin.val he
  change 0 = P.length at hv
  have hp := P.positive
  omega

theorem incident_vertex (P : G.Path s t) {e : E} {x : V}
    (he : e∈P.edges) (hx : G.Incident e x) : ∃ i, P.vertex i=x := by
  obtain ⟨i,rfl⟩ := (P.mem_edges e).mp he
  rcases P.adjacent i with h|h <;> rw [Incident,h] at hx
  · rcases hx with hx|hx
    · exact ⟨i.castSucc,hx⟩
    · exact ⟨i.succ,hx⟩
  · rcases hx with hx|hx
    · exact ⟨i.succ,hx⟩
    · exact ⟨i.castSucc,hx⟩

theorem incident_at (P : G.Path s t) {i : Fin P.length} {x : V}
    (hx : G.Incident (P.edge i) x) :
    P.vertex i.castSucc=x ∨ P.vertex i.succ=x := by
  rcases P.adjacent i with h|h <;> rw [Incident,h] at hx
  · exact hx
  · exact hx.symm

theorem initial_incident (P : G.Path s t) :
    ∃ e∈P.edges, G.Incident e s := by
  let i : Fin P.length := ⟨0,P.positive⟩
  refine ⟨P.edge i,(P.mem_edges _).mpr ⟨i,rfl⟩,?_⟩
  have he : i.castSucc = 0 := Fin.ext rfl
  simpa only [he,P.first] using (P.adjacent i).incident_left

theorem terminal_incident (P : G.Path s t) :
    ∃ e∈P.edges, G.Incident e t := by
  have hp := P.positive
  let i : Fin P.length := ⟨P.length-1,by omega⟩
  refine ⟨P.edge i,(P.mem_edges _).mpr ⟨i,rfl⟩,?_⟩
  have he : i.succ = Fin.last P.length := by
    apply Fin.ext
    change P.length-1+1=P.length
    omega
  simpa only [he,P.last] using (P.adjacent i).incident_right

end Path
end Graph

/-- A genuine graph-theoretic subdivision: all branch vertices have
distinct images; paths meet only at permitted common endpoints. -/
structure Subdivision {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
    (H : Graph U L) (G : Graph V E) where
  branch : U ↪ V
  wire : ∀ j : L, G.Path (branch (H.ends j).1) (branch (H.ends j).2)
  interior_avoids_branch : ∀ j : L, ∀ b : U, ¬ (wire j).Interior (branch b)
  internal_disjoint : ∀ j k : L, j≠k → ∀ x : V, (wire j).Interior x → ¬ (wire k).Interior x
  edge_disjoint : ∀ j k : L, j≠k → Disjoint (wire j).edges (wire k).edges

namespace Subdivision
variable {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
variable {H : Graph U L} {G : Graph V E}

noncomputable def edges [Fintype L] (S : Subdivision H G) : Finset E := by
  classical
  exact Finset.univ.biUnion (fun j => (S.wire j).edges)

@[simp] theorem mem_edges [Fintype L] (S : Subdivision H G) (e : E) :
    e∈S.edges ↔ ∃ j : L, e∈(S.wire j).edges := by
  classical
  simp [edges]

end Subdivision

inductive Kind where
  | K5
  | K33
  deriving DecidableEq

namespace Kind

def Vertex : Kind → Type
  | .K5 => Fin 5
  | .K33 => Fin 3 ⊕ Fin 3

def Edge : Kind → Type
  | .K5 => {p : Fin 5 × Fin 5 // p.1 < p.2}
  | .K33 => Fin 3 × Fin 3

instance (k : Kind) : Fintype k.Vertex := by
  cases k <;> unfold Vertex <;> infer_instance
instance (k : Kind) : Fintype k.Edge := by
  cases k <;> unfold Edge <;> infer_instance

def graph : (k : Kind) → Graph k.Vertex k.Edge
  | .K5 => ⟨fun p => p.val⟩
  | .K33 => ⟨fun p => (Sum.inl p.1,Sum.inr p.2)⟩

theorem vertex_card (k : Kind) : 5 ≤ Fintype.card k.Vertex := by
  cases k <;> simp [Vertex]

end Kind

/-- Edge-set occurrence, not an isomorphism class or choice of branch labels. -/
def IsKuratowski {V : Type u} {E : Type v} (G : Graph V E) (S : Finset E) : Prop :=
  ∃ k : Kind, ∃ d : Subdivision k.graph G, d.edges = S

noncomputable def kuratowskiSets {V : Type u} {E : Type v} [Fintype E]
    (G : Graph V E) (F : Finset E) : Finset (Finset E) := by
  classical
  exact F.powerset.filter (IsKuratowski G)

@[simp] theorem mem_kuratowskiSets {V : Type u} {E : Type v} [Fintype E]
    (G : Graph V E) (F S : Finset E) :
    S∈kuratowskiSets G F ↔ S ⊆ F ∧ IsKuratowski G S := by
  classical
  simp [kuratowskiSets]

end Kuratowski

