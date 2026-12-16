import ShortExpand

/-! Actual subpaths cut at designated vertices of a simple graph path. -/
namespace Kuratowski.Graph.Path

universe u v
open Classical
noncomputable section

variable {V : Type u} {E : Type v} {G : Graph V E} {s t : V} (P : G.Path s t)

def sliceVertexIndex (l r : Fin (P.length+1)) (i : Fin ((r.val-l.val)+1)) :
    Fin (P.length+1) :=
  ⟨l.val+i.val,by have hi := i.isLt; have hl := l.isLt; have hr := r.isLt; omega⟩

def sliceEdgeIndex (l r : Fin (P.length+1)) (i : Fin (r.val-l.val)) : Fin P.length :=
  ⟨l.val+i.val,by have hi := i.isLt; have hr := r.isLt; omega⟩

def slice (l r : Fin (P.length+1)) (h : l<r) : G.Path (P.vertex l) (P.vertex r) where
  length := r.val-l.val
  positive := by have hh : l.val < r.val := h; omega
  vertex := ⟨fun i => P.vertex (P.sliceVertexIndex l r i),
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (P.vertex.injective he)))⟩
  edge := ⟨fun i => P.edge (P.sliceEdgeIndex l r i),
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (P.edge.injective he)))⟩
  first := by
    change P.vertex (P.sliceVertexIndex l r 0) = P.vertex l
    congr 1
  last := by
    change P.vertex (P.sliceVertexIndex l r (Fin.last (r.val-l.val))) = P.vertex r
    congr 1
    exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt h))
  adjacent := fun i => by
    change G.Joins (P.edge (P.sliceEdgeIndex l r i))
      (P.vertex (P.sliceVertexIndex l r i.castSucc)) (P.vertex (P.sliceVertexIndex l r i.succ))
    have hh : (P.sliceEdgeIndex l r i).succ = P.sliceVertexIndex l r i.succ :=
      Fin.ext (Nat.add_assoc _ _ _)
    rw [← hh]
    exact P.adjacent (P.sliceEdgeIndex l r i)

theorem mem_slice_edges {l r : Fin (P.length+1)} (h : l<r) (e : E) :
    e ∈ (P.slice l r h).edges ↔
      ∃ i : Fin P.length, l.val ≤ i.val ∧ i.val < r.val ∧ P.edge i = e := by
  rw [mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    change Fin (r.val-l.val) at i
    have hh := i.isLt
    exact ⟨P.sliceEdgeIndex l r i,by dsimp [sliceEdgeIndex]; omega,
      by dsimp [sliceEdgeIndex]; omega,hi⟩
  · rintro ⟨i,hl,hr,he⟩
    let j : Fin (r.val-l.val) := ⟨i.val-l.val,by omega⟩
    refine ⟨j,?_⟩
    change P.edge (P.sliceEdgeIndex l r j) = e
    have eq : P.sliceEdgeIndex l r j = i := Fin.ext (by dsimp [sliceEdgeIndex,j]; omega)
    rw [eq,he]

theorem slice_interior_exact {l r : Fin (P.length+1)} (h : l<r) (x : V) :
    (P.slice l r h).Interior x ↔
      ∃ i : Fin (P.length+1), l.val < i.val ∧ i.val < r.val ∧ P.vertex i=x := by
  constructor
  · rintro ⟨i,hi,hj,he⟩
    change Fin (r.val-l.val+1) at i
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hij : i.val ≠ r.val-l.val := fun h => hj (Fin.ext h)
    have hb := i.isLt
    exact ⟨P.sliceVertexIndex l r i,by dsimp [sliceVertexIndex]; omega,
      by dsimp [sliceVertexIndex]; omega,he⟩
  · rintro ⟨i,hl,hr,he⟩
    let j : Fin (r.val-l.val+1) := ⟨i.val-l.val,by omega⟩
    have eq : P.sliceVertexIndex l r j = i := Fin.ext (by dsimp [sliceVertexIndex,j]; omega)
    refine ⟨j,fun hj => ?_,fun hj => ?_,?_⟩
    · have hval : j.val = 0 := congrArg Fin.val hj
      dsimp [j] at hval
      omega
    · have hval : j.val = r.val-l.val := congrArg Fin.val hj
      dsimp [j] at hval
      omega
    · change P.vertex (P.sliceVertexIndex l r j) = x
      rw [eq,he]

theorem slice_interior {l r : Fin (P.length+1)} (h : l<r) (x : V) :
    (P.slice l r h).Interior x → P.Interior x := by
  intro hi
  obtain ⟨i,hl,hr,he⟩ := (P.slice_interior_exact h x).mp hi
  refine ⟨i,fun h => ?_,fun h => ?_,he⟩
  · have hh : i.val = 0 := congrArg Fin.val h
    omega
  · have hh : i.val = P.length := congrArg Fin.val h
    have hh' := r.isLt
    omega

theorem adjacent_slices_onlyJoin {l m r : Fin (P.length+1)} (hl : l<m) (hr : m<r) :
    (P.slice l m hl).OnlyJoin (P.slice m r hr) := by
  intro i j he
  change Fin (m.val-l.val+1) at i
  change Fin (r.val-m.val+1) at j
  change P.vertex (P.sliceVertexIndex l m i) = P.vertex (P.sliceVertexIndex m r j) at he
  have hh := congrArg Fin.val (P.vertex.injective he)
  change l.val+i.val = m.val+j.val at hh
  have hi := i.isLt
  have hj := j.isLt
  have hm : l.val < m.val := hl
  exact ⟨Fin.ext (by change i.val = m.val-l.val; omega), Fin.ext (by change j.val = 0; omega)⟩

theorem adjacent_slices_edges_disjoint {l m r : Fin (P.length+1)} (hl : l<m) (hr : m<r) :
    Disjoint (P.slice l m hl).edges (P.slice m r hr).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,hi,he⟩ := (P.mem_slice_edges hl e).mp he
  obtain ⟨j,hj,_,hf⟩ := (P.mem_slice_edges hr e).mp hf
  have hc := congrArg Fin.val (P.edge.injective (he.trans hf.symm))
  omega

theorem adjacent_slices_edges_union {l m r : Fin (P.length+1)} (hl : l<m) (hr : m<r) :
    (P.slice l m hl).edges ∪ (P.slice m r hr).edges =
      (P.slice l r (Fin.lt_trans hl hr)).edges := by
  ext e
  rw [Finset.mem_union, P.mem_slice_edges hl,P.mem_slice_edges hr,P.mem_slice_edges (Fin.lt_trans hl hr)]
  have hm : l.val < m.val := hl
  have hh : m.val < r.val := hr
  constructor
  · rintro (⟨i,ha,hb,hc⟩|⟨i,ha,hb,hc⟩)
    · exact ⟨i,ha,by omega,hc⟩
    · exact ⟨i,by omega,hb,hc⟩
  · rintro ⟨i,ha,hb,hc⟩
    by_cases hi : i.val < m.val
    · exact .inl ⟨i,ha,hi,hc⟩
    · exact .inr ⟨i,by omega,hb,hc⟩

theorem full_slice_edges :
    (P.slice 0 (Fin.last P.length) (show (0 : Fin (P.length+1)) < Fin.last P.length from P.positive)).edges = P.edges := by
  ext e
  rw [P.mem_slice_edges, P.mem_edges]
  constructor
  · rintro ⟨i,_,_,he⟩
    exact ⟨i,he⟩
  · rintro ⟨i,he⟩
    exact ⟨i,Nat.zero_le _,i.isLt,he⟩

#print axioms slice
#print axioms adjacent_slices_edges_union
#print axioms adjacent_slices_onlyJoin

end
end Kuratowski.Graph.Path
