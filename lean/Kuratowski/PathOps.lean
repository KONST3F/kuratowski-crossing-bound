import Kuratowski.Lifting
import Mathlib.Data.Fin.Rev

namespace Kuratowski
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v}

namespace Graph.Path
variable {G : Graph V E} {s t : V}

def reverse (P : G.Path s t) : G.Path t s where
  length := P.length
  positive := P.positive
  vertex := (Fin.revPerm (n:=P.length+1)).toEmbedding.trans P.vertex
  edge := (Fin.revPerm (n:=P.length)).toEmbedding.trans P.edge
  first := by
    change P.vertex (Fin.rev 0) = t
    simpa using P.last
  last := by
    change P.vertex (Fin.last P.length).rev = s
    simpa using P.first
  adjacent := fun i => by
    change G.Joins (P.edge i.rev) (P.vertex i.castSucc.rev) (P.vertex i.succ.rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (P.adjacent i.rev).symm

@[simp] theorem reverse_edges (P : G.Path s t) : P.reverse.edges=P.edges := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (P.reverse.mem_edges e).mp h
    exact (P.mem_edges e).mpr ⟨i.rev,hi⟩
  · intro h
    obtain ⟨i,hi⟩ := (P.mem_edges e).mp h
    exact (P.reverse.mem_edges e).mpr ⟨i.rev,by
      change P.edge i.rev.rev = e
      simpa using hi⟩

@[simp] theorem reverse_interior (P : G.Path s t) (x : V) :
    P.reverse.Interior x ↔ P.Interior x := by
  have H (i : Fin (P.length+1)) (h0 : i≠0) (hn : i≠Fin.last P.length) :
      i.rev≠0 ∧ i.rev≠Fin.last P.length := by
    constructor
    · intro h
      have hh := congrArg Fin.rev h
      apply hn
      simpa using hh
    · intro h
      have hh := congrArg Fin.rev h
      apply h0
      simpa using hh
  constructor
  · rintro ⟨i,h0,hn,hv⟩
    exact ⟨i.rev,(H i h0 hn).1,(H i h0 hn).2,hv⟩
  · rintro ⟨i,h0,hn,hv⟩
    exact ⟨i.rev,(H i h0 hn).1,(H i h0 hn).2,by
      change P.vertex i.rev.rev = x
      simpa using hv⟩

theorem interior_ne_start (P : G.Path s t) {x : V} (h : P.Interior x) : x≠s := by
  obtain ⟨i,hi,_,hv⟩ := h
  exact fun hh => hi (P.vertex.injective (hv.trans (hh.trans P.first.symm)))

theorem interior_ne_end (P : G.Path s t) {x : V} (h : P.Interior x) : x≠t := by
  obtain ⟨i,_,hi,hv⟩ := h
  exact fun hh => hi (P.vertex.injective (hv.trans (hh.trans P.last.symm)))

theorem vertex_has_incident (P : G.Path s t) (i : Fin (P.length+1)) :
    ∃ e∈P.edges, G.Incident e (P.vertex i) := by
  by_cases h : i.val<P.length
  · let j : Fin P.length := ⟨i.val,h⟩
    have hj : j.castSucc=i := Fin.ext rfl
    exact ⟨P.edge j,(P.mem_edges _).mpr ⟨j,rfl⟩,hj ▸ (P.adjacent j).incident_left⟩
  · have hi := i.isLt
    have hp := P.positive
    let j : Fin P.length := ⟨i.val-1,by omega⟩
    have hj : j.succ=i := Fin.ext (by change i.val-1+1=i.val; omega)
    exact ⟨P.edge j,(P.mem_edges _).mpr ⟨j,rfl⟩,hj ▸ (P.adjacent j).incident_right⟩

/-- Identify a real edge ID in an optional-edge graph without merging
edges with the same pair of endpoints. -/
def realEdge (e : Option E) (h : e≠none) : E := e.get (Option.isSome_iff_ne_none.mpr h)

@[simp] theorem some_realEdge (e : Option E) (h : e≠none) : some (realEdge e h) = e := by
  cases e with
  | none => exact (h rfl).elim
  | some e => rfl

theorem joins_realEdge {u v a b : V} {e : Option E} (h : e≠none)
    (hj : (G.addVirtual u v).Joins e a b) :
    G.Joins (realEdge e h) a b := by
  cases e with
  | none => exact (h rfl).elim
  | some e => exact hj

def dropVirtual {u v : V} (P : (G.addVirtual u v).Path s t)
    (h : none ∉ P.edges) : G.Path s t where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := ⟨fun i => realEdge (P.edge i) (fun hi => h ((P.mem_edges none).mpr ⟨i,hi⟩)),
    fun i j hij => P.edge.injective (by simpa using congrArg some hij)⟩
  first := P.first
  last := P.last
  adjacent := fun i => joins_realEdge (fun hi => h ((P.mem_edges none).mpr ⟨i,hi⟩)) (P.adjacent i)

theorem dropVirtual_edges {u v : V} (P : (G.addVirtual u v).Path s t)
    (h : none ∉ P.edges) : (P.dropVirtual h).edges=realPart P.edges := by
  ext e
  rw [mem_realPart,mem_edges,mem_edges]
  apply exists_congr
  intro i
  constructor
  · intro hi
    have he := congrArg some hi
    change some (realEdge (P.edge i) (fun hui => h ((P.mem_edges none).mpr ⟨i,hui⟩))) = some e at he
    rw [some_realEdge] at he
    exact he
  · intro hi
    apply Option.some_injective E
    change some (realEdge (P.edge i) (fun hui => h ((P.mem_edges none).mpr ⟨i,hui⟩))) = some e
    rw [some_realEdge]
    exact hi

theorem dropVirtual_interior {u v : V} (P : (G.addVirtual u v).Path s t)
    (h : none ∉ P.edges) (x : V) : (P.dropVirtual h).Interior x ↔ P.Interior x := Iff.rfl

end Graph.Path
end
end Kuratowski

