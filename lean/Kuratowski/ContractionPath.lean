import Kuratowski.EarConnectivity
import PathSlices

/-! A contraction retains named edge representatives. A lifted wire is still
an actual path, with exact edge IDs and a projection on every vertex. -/
namespace Kuratowski
open scoped Classical
universe u v p q
noncomputable section

structure SplitRep {V : Type u} {E : Type v} {W : Type p} {L : Type q}
    (G : Graph V E) (Q : Graph W L) (w : W) where
  back : V → W
  ordinary : W → V
  repr : L ↪ E
  left : V
  right : V
  distinct : left≠right
  back_left : back left=w
  back_right : back right=w
  bridge : E
  bridge_joins : G.Joins bridge left right
  bridge_unused : ∀ j, repr j≠bridge
  lift : L → W → V
  lift_back : ∀ j x,back (lift j x)=x
  ordinary_back : ∀ x,back (ordinary x)=x
  lift_ordinary : ∀ j x,x≠w → lift j x=ordinary x
  lift_w : ∀ j,lift j w=left ∨ lift j w=right
  joins : ∀ {j a b},Q.Joins j a b → G.Joins (repr j) (lift j a) (lift j b)

namespace SplitRep
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q}
variable {G : Graph V E} {Q : Graph W L} {w : W}
variable (A : SplitRep G Q w)
variable {s t : W} (P : Q.Path s t)

def firstIndex : Fin P.length := ⟨0,P.positive⟩
def lastIndex : Fin P.length := ⟨P.length-1,by have hp := P.positive; omega⟩
abbrev firstEdge := P.edge (firstIndex P)
abbrev lastEdge := P.edge (lastIndex P)

theorem lastIndex_succ : (lastIndex P).succ=Fin.last P.length := Fin.ext (by
  change P.length-1+1=P.length
  have hp := P.positive
  omega)

theorem last_ne_first : Fin.last P.length≠0 := by
  intro h
  have hh := congrArg Fin.val h
  change P.length=0 at hh
  have hp := P.positive
  omega

def liftVertex (i : Fin (P.length+1)) : V :=
  A.lift (if i=Fin.last P.length then lastEdge P else firstEdge P) (P.vertex i)

theorem liftVertex_back (i : Fin (P.length+1)) : A.back (liftVertex A P i)=P.vertex i :=
  A.lift_back _ _

theorem liftVertex_ne_w {i : Fin (P.length+1)} (hi : P.vertex i≠w) :
    liftVertex A P i=A.ordinary (P.vertex i) := A.lift_ordinary _ _ hi

private theorem liftVertex_castSucc (h : ¬P.Interior w) (i : Fin P.length) :
    liftVertex A P i.castSucc=A.lift (P.edge i) (P.vertex i.castSucc) := by
  by_cases hw : P.vertex i.castSucc=w
  · have hh : i.castSucc≠Fin.last P.length := fun h =>
      (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)
    have h₀ : i.castSucc=0 := by
      by_contra hn
      exact h ⟨i.castSucc,hn,hh,hw⟩
    have hi : i.val=0 := congrArg (fun k : Fin (P.length+1) => k.val) h₀
    rw [liftVertex,ite_eq_right hh]
    exact congrArg (fun e => A.lift (P.edge e) (P.vertex i.castSucc)) (Fin.ext hi).symm
  · rw [liftVertex_ne_w A P hw,A.lift_ordinary _ _ hw]

private theorem liftVertex_succ (h : ¬P.Interior w) (i : Fin P.length) :
    liftVertex A P i.succ=A.lift (P.edge i) (P.vertex i.succ) := by
  by_cases hw : P.vertex i.succ=w
  · have h₀ : i.succ≠0 := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
    have hh : i.succ=Fin.last P.length := by
      by_contra hn
      exact h ⟨i.succ,h₀,hn,hw⟩
    have hi : i=lastIndex P := by
      exact Fin.succ_injective _ (hh.trans (lastIndex_succ P).symm)
    rw [liftVertex,ite_eq_left hh,hi]
  · rw [liftVertex_ne_w A P hw,A.lift_ordinary _ _ hw]

def liftPath (h : ¬P.Interior w) :
    G.Path (A.lift (firstEdge P) s) (A.lift (lastEdge P) t) where
  length := P.length
  positive := P.positive
  vertex := ⟨liftVertex A P,fun i j h => P.vertex.injective
    ((liftVertex_back A P i).symm.trans ((congrArg A.back h).trans (liftVertex_back A P j)))⟩
  edge := P.edge.trans A.repr
  first := by
    change liftVertex A P 0=_
    rw [liftVertex,ite_eq_right (last_ne_first P).symm,P.first]
  last := by
    change liftVertex A P (Fin.last P.length)=_
    rw [liftVertex,ite_eq_left rfl,P.last]
  adjacent := fun i => by
    change G.Joins (A.repr (P.edge i)) (liftVertex A P i.castSucc) (liftVertex A P i.succ)
    rw [liftVertex_castSucc A P h,liftVertex_succ A P h]
    exact A.joins (P.adjacent i)

theorem liftPath_edges (h : ¬P.Interior w) : (liftPath A P h).edges=P.edges.map A.repr := by
  rw [Graph.Path.edges,Graph.Path.edges,Finset.map_map]
  rfl

theorem liftPath_interior_back (h : ¬P.Interior w) {x : V}
    (hx : (liftPath A P h).Interior x) : P.Interior (A.back x) := by
  obtain ⟨i,h0,h1,hi⟩ := hx
  exact ⟨i,h0,h1,(liftVertex_back A P i).symm.trans (congrArg A.back hi)⟩

theorem liftPath_vertex_back (h : ¬P.Interior w) (i : Fin ((liftPath A P h).length+1)) :
    A.back ((liftPath A P h).vertex i)=P.vertex i := liftVertex_back A P i

theorem liftPath_avoids (h : ¬P.Interior w) (i : Fin ((liftPath A P h).length+1))
    (x : V) (hb : A.back x=w)
    (hFirst : A.lift (firstEdge P) s≠x) (hLast : A.lift (lastEdge P) t≠x) :
    (liftPath A P h).vertex i≠x := by
  intro he
  rcases P.ends_or_interior i with h0|h1|hi
  · rw [h0] at he
    change liftVertex A P 0=x at he
    rw [liftVertex,ite_eq_right (last_ne_first P).symm,P.first] at he
    exact hFirst he
  · rw [h1] at he
    change liftVertex A P (Fin.last P.length)=x at he
    rw [liftVertex,ite_eq_left rfl,P.last] at he
    exact hLast he
  · obtain ⟨j,hj0,hj1,hjv⟩ := hi
    have hh := (liftPath_vertex_back A P h i).symm.trans ((congrArg A.back he).trans hb)
    exact h ⟨j,hj0,hj1,hjv.trans hh⟩

#print axioms liftPath_edges
#print axioms liftPath_interior_back
end SplitRep
end
end Kuratowski
