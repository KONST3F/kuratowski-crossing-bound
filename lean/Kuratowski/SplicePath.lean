import Kuratowski.SpliceIndex
import Kuratowski.PathOps

namespace Kuratowski.Graph.Path
open Kuratowski.SpliceIndex
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {s t a b : V}
variable (P : (G.addVirtual s t).Path a b) (i : Fin P.length)
variable (Q : G.Path (P.vertex i.castSucc) (P.vertex i.succ))

abbrev spliceLen : ℕ := P.length+Q.length-1

def spliceVertex (j : Fin (P.spliceLen i Q+1)) : V :=
  (vertexTag i Q.positive j).elim P.vertex Q.vertex

private theorem spliceVertex_left (j : Fin (P.spliceLen i Q+1)) (h : j.val≤i.val) :
    P.spliceVertex i Q j=P.vertex ⟨j.val,by have := i.isLt; omega⟩ := by
  rw [spliceVertex,vertexTag_left _ _ _ h]
  rfl

private theorem spliceVertex_right (j : Fin (P.spliceLen i Q+1))
    (h : i.val+Q.length≤j.val) :
    P.spliceVertex i Q j=P.vertex ⟨j.val-Q.length+1,by
      have hh := j.isLt
      change j.val<P.length+Q.length-1+1 at hh
      omega⟩ := by
  rw [spliceVertex,vertexTag_right _ _ _ h]
  rfl

private theorem spliceVertex_middle (j : Fin (P.spliceLen i Q+1))
    (h : i.val≤j.val) (h' : j.val≤i.val+Q.length) :
    P.spliceVertex i Q j=Q.vertex ⟨j.val-i.val,by omega⟩ := by
  rcases Nat.eq_or_lt_of_le h with he|hl
  · rw [P.spliceVertex_left i Q j (by omega)]
    have hk : (⟨j.val,by have := i.isLt; omega⟩ : Fin (P.length+1))=i.castSucc :=
      Fin.ext he.symm
    have hz : (⟨j.val-i.val,by omega⟩ : Fin (Q.length+1)) = 0 := Fin.ext (by
      change j.val-i.val=0
      omega)
    rw [hk,hz,Q.first]
  rcases Nat.eq_or_lt_of_le h' with he|hl'
  · rw [P.spliceVertex_right i Q j (by omega)]
    have hk : (⟨j.val-Q.length+1,by have := i.isLt; omega⟩ : Fin (P.length+1))=i.succ :=
      Fin.ext (by change j.val-Q.length+1=i.val+1; omega)
    have hz : (⟨j.val-i.val,by omega⟩ : Fin (Q.length+1)) = Fin.last Q.length := Fin.ext (by
      change j.val-i.val=Q.length
      omega)
    rw [hk,hz,Q.last]
  · rw [spliceVertex,vertexTag_inside _ _ _ hl hl']
    rfl

private theorem spliceVertex_first :
    P.spliceVertex i Q 0=a := by
  rw [P.spliceVertex_left i Q 0 (Nat.zero_le _)]
  exact P.first

private theorem spliceVertex_last :
    P.spliceVertex i Q (Fin.last (P.spliceLen i Q))=b := by
  have hh : i.val+Q.length ≤ P.spliceLen i Q := by
    have hi := i.isLt
    unfold spliceLen
    omega
  rw [P.spliceVertex_right i Q (Fin.last (P.spliceLen i Q)) hh]
  have hv : (⟨P.spliceLen i Q-Q.length+1,by
      have hp := P.positive
      unfold spliceLen
      omega⟩ : Fin (P.length+1)) = Fin.last P.length := Fin.ext (by
        have hp := P.positive
        unfold spliceLen
        change P.length+Q.length-1-Q.length+1=P.length
        omega)
  simp only [Fin.val_last]
  rw [hv,P.last]

def oldEdge (hv : P.edge i=none) (j : {j : Fin P.length // j≠i}) : E :=
  realEdge (P.edge j.val) (fun hj => j.property (P.edge.injective (hj.trans hv.symm)))

@[simp] theorem some_oldEdge (hv : P.edge i=none) (j : {j : Fin P.length // j≠i}) :
    some (P.oldEdge i hv j)=P.edge j.val :=
  some_realEdge _ _

def spliceEdge (hv : P.edge i=none) (j : Fin (P.spliceLen i Q)) : E :=
  (edgeTag i Q.positive j).elim (P.oldEdge i hv) Q.edge

private theorem spliceEdge_injective (hv : P.edge i=none)
    (bound : ∀ a : Fin P.length, ∀ b : Fin Q.length, P.edge a ≠ some (Q.edge b)) :
    Function.Injective (P.spliceEdge i Q hv) := by
  intro x y he
  apply edgeTag_injective i Q.positive
  unfold spliceEdge at he
  generalize hx : edgeTag i Q.positive x = X at he
  generalize hy : edgeTag i Q.positive y = Y at he
  rcases X with a|a <;> rcases Y with b|b <;> simp only [Sum.elim_inl,Sum.elim_inr] at he
  · apply congrArg Sum.inl
    apply Subtype.ext
    apply P.edge.injective
    simpa using congrArg some he
  · have hh := congrArg some he
    rw [P.some_oldEdge] at hh
    exact (bound a.val b hh).elim
  · have hh := congrArg some he
    rw [P.some_oldEdge] at hh
    exact (bound b.val a hh.symm).elim
  · exact congrArg Sum.inr (Q.edge.injective he)

private theorem spliceVertex_injective
    (avoid : ∀ x : V, Q.Interior x → ∀ j, P.vertex j≠x) :
    Function.Injective (P.spliceVertex i Q) := by
  intro x y he
  apply vertexTag_injective i Q.positive
  unfold spliceVertex at he
  generalize hx : vertexTag i Q.positive x = X at he
  generalize hy : vertexTag i Q.positive y = Y at he
  rcases X with a|a <;> rcases Y with b|b <;> simp only [Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg Sum.inl (P.vertex.injective he)
  · obtain ⟨h0,hn⟩ := vertexTag_inner_bounds i Q.positive y hy
    exact (avoid (Q.vertex b) ⟨b,h0,hn,rfl⟩ a he).elim
  · obtain ⟨h0,hn⟩ := vertexTag_inner_bounds i Q.positive x hx
    exact (avoid (Q.vertex a) ⟨a,h0,hn,rfl⟩ b he.symm).elim
  · exact congrArg Sum.inr (Q.vertex.injective he)

private theorem splice_adjacent (hv : P.edge i=none) (j : Fin (P.spliceLen i Q)) :
    G.Joins (P.spliceEdge i Q hv j)
      (P.spliceVertex i Q j.castSucc) (P.spliceVertex i Q j.succ) := by
  by_cases hl : j.val < i.val
  · rw [spliceEdge,edgeTag_left _ _ _ hl,spliceVertex_left _ _ _ _ (by
      change j.val≤i.val; omega),spliceVertex_left _ _ _ _ (by change j.val+1≤i.val; omega)]
    let j' : Fin P.length := ⟨j.val,by have := i.isLt; omega⟩
    exact joins_realEdge (fun hh => by
      have he := congrArg Fin.val (P.edge.injective (hh.trans hv.symm))
      change j.val=i.val at he
      omega) (P.adjacent j')
  · by_cases hm : j.val < i.val+Q.length
    · rw [spliceEdge,edgeTag_inside _ _ _ (by omega) hm,
        spliceVertex_middle _ _ _ _ (by change i.val≤j.val; omega) (by change j.val≤i.val+Q.length; omega),
        spliceVertex_middle _ _ _ _ (by change i.val≤j.val+1; omega) (by change j.val+1≤i.val+Q.length; omega)]
      let j' : Fin Q.length := ⟨j.val-i.val,by omega⟩
      have hsucc : (⟨j.val+1-i.val,by omega⟩ : Fin (Q.length+1)) = j'.succ := Fin.ext (by
        change j.val+1-i.val=j.val-i.val+1
        omega)
      simp only [Fin.val_succ,Fin.val_castSucc,Sum.elim_inr]
      rw [hsucc]
      exact Q.adjacent j'
    · have hJ := j.isLt
      change j.val<P.length+Q.length-1 at hJ
      rw [spliceEdge,edgeTag_right _ _ _ (by omega),
          spliceVertex_right _ _ _ _ (by change i.val+Q.length≤j.val; omega),
          spliceVertex_right _ _ _ _ (by change i.val+Q.length≤j.val+1; omega)]
      let j' : Fin P.length := ⟨j.val-Q.length+1,by omega⟩
      have hs : (⟨j.val+1-Q.length+1,by omega⟩ : Fin (P.length+1))=j'.succ := Fin.ext (by
        change j.val+1-Q.length+1=j.val-Q.length+1+1
        omega)
      simp only [Fin.val_succ,Fin.val_castSucc,Sum.elim_inl]
      rw [hs]
      exact joins_realEdge (fun hh => by
        have he := congrArg Fin.val (P.edge.injective (hh.trans hv.symm))
        change j.val-Q.length+1=i.val at he
        omega) (P.adjacent j')

/-- Replace a virtual edge with a new internally disjoint simple path.
Neither coincident endpoints nor parallel edge IDs are silently merged. -/
def splice (hv : P.edge i=none)
    (avoid : ∀ x : V, Q.Interior x → ∀ j, P.vertex j≠x)
    (bound : ∀ a : Fin P.length, ∀ b : Fin Q.length, P.edge a ≠ some (Q.edge b)) : G.Path a b where
  length := P.spliceLen i Q
  positive := by
    have hp := P.positive
    have hq := Q.positive
    unfold spliceLen
    omega
  vertex := ⟨P.spliceVertex i Q,P.spliceVertex_injective i Q avoid⟩
  edge := ⟨P.spliceEdge i Q hv,P.spliceEdge_injective i Q hv bound⟩
  first := P.spliceVertex_first i Q
  last := P.spliceVertex_last i Q
  adjacent := P.splice_adjacent i Q hv

theorem splice_edges (hv : P.edge i=none) (avoid) (bound) :
    (P.splice i Q hv avoid bound).edges = realPart P.edges ∪ Q.edges := by
  ext e
  constructor
  · intro h
    obtain ⟨j,hj⟩ := ((P.splice i Q hv avoid bound).mem_edges e).mp h
    change P.spliceEdge i Q hv j=e at hj
    unfold spliceEdge at hj
    generalize htag : edgeTag i Q.positive j = J at hj
    rcases J with k|k
    · apply Finset.mem_union_left
      apply (mem_realPart P.edges e).mpr
      apply (P.mem_edges (some e)).mpr
      exact ⟨k.val,(P.some_oldEdge i hv k).symm.trans (congrArg some hj)⟩
    · exact Finset.mem_union_right _ ((Q.mem_edges e).mpr ⟨k,hj⟩)
  · intro h
    apply ((P.splice i Q hv avoid bound).mem_edges e).mpr
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨k,hk⟩ := (P.mem_edges _).mp ((mem_realPart P.edges e).mp h)
      have hh : k≠i := by
        intro he
        subst k
        rw [hv] at hk
        cases hk
      obtain ⟨j,hj⟩ := edgeTag_surjective i Q.positive (Sum.inl ⟨k,hh⟩)
      refine ⟨j,?_⟩
      change P.spliceEdge i Q hv j=e
      unfold spliceEdge
      rw [hj]
      apply Option.some_injective E
      rw [Sum.elim_inl,P.some_oldEdge]
      exact hk
    · obtain ⟨k,hk⟩ := (Q.mem_edges _).mp h
      obtain ⟨j,hj⟩ := edgeTag_surjective i Q.positive (Sum.inr k)
      refine ⟨j,?_⟩
      change P.spliceEdge i Q hv j=e
      unfold spliceEdge
      rw [hj]
      exact hk

theorem splice_interior (hv : P.edge i=none) (avoid) (bound) {x : V}
    (h : (P.splice i Q hv avoid bound).Interior x) :
    P.Interior x ∨ Q.Interior x := by
  obtain ⟨j,hj0,hjn,hjx⟩ := h
  have hjx0 := hjx
  change P.spliceVertex i Q j=x at hjx
  unfold spliceVertex at hjx
  generalize hj : vertexTag i Q.positive j = k at hjx
  rcases k with k|k
  · apply Or.inl
    refine ⟨k,?_,?_,hjx⟩
    · intro he
      subst k
      have hfirst := (P.splice i Q hv avoid bound).first
      have hh : (P.splice i Q hv avoid bound).vertex 0 =
          (P.splice i Q hv avoid bound).vertex j := hfirst.trans (P.first.symm.trans (hjx.trans hjx0.symm))
      exact hj0 (((P.splice i Q hv avoid bound).vertex.injective hh).symm)
    · intro he
      subst k
      have hlast := (P.splice i Q hv avoid bound).last
      have hh : (P.splice i Q hv avoid bound).vertex (Fin.last (P.spliceLen i Q)) =
          (P.splice i Q hv avoid bound).vertex j := hlast.trans (P.last.symm.trans (hjx.trans hjx0.symm))
      exact hjn (((P.splice i Q hv avoid bound).vertex.injective hh).symm)
  · have hh := vertexTag_inner_bounds i Q.positive j hj
    exact Or.inr ⟨k,hh.1,hh.2,hjx⟩

end
end Kuratowski.Graph.Path

