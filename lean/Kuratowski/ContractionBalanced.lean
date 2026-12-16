import Kuratowski.ContractionSplit
import Kuratowski.BGNativeExtension
import ShortExpand

namespace Kuratowski.SplitRep
open scoped Classical
open UnitRouting.Stage
universe u v p q r s
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q} {B : Type r} {K : Type s}
variable {G : Graph V E} {Q : Graph W L} {H : Graph B K} {w : W}
variable (A : SplitRep G Q w) (S : Subdivision H Q) (o : B) (ho : S.branch o=w)
variable (left right : Fin 2 ↪ {a : B // a≠o})
variable (separate : ∀ i j,left i≠right j)

def twoTwoNode : Kind.K33.Vertex → SplitNode o :=
  Sum.elim (Fin.cases (.inr false) (fun i => .inl (right i)))
           (Fin.cases (.inr true) (fun i => .inl (left i)))

include separate in
theorem twoTwoNode_inj : Function.Injective (twoTwoNode o left right) := by
  rintro (a|a) (b|b) h
  all_goals refine Fin.cases ?_ (fun p => ?_) a h
  all_goals refine Fin.cases ?_ (fun q => ?_) b
  · intro _
    rfl
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    exact congrArg (Sum.inl ∘ Fin.succ) (right.injective (Sum.inl.inj h))
  · intro h
    have hh : false=true := Sum.inr.inj h
    cases hh
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    exact (separate q p (Sum.inl.inj h).symm).elim
  · intro h
    have hh : true=false := Sum.inr.inj h
    cases hh
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    exact (separate p q (Sum.inl.inj h)).elim
  · intro _
    rfl
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    exact congrArg (Sum.inr ∘ Fin.succ) (left.injective (Sum.inl.inj h))

variable (hLeft : ∀ i, ∃ e,(splitGraph A S o).Joins e (.inr false) (.inl (left i)))
variable (hRight : ∀ i, ∃ e,(splitGraph A S o).Joins e (.inr true) (.inl (right i)))
variable (hCross : ∀ i j, ∃ e,(splitGraph A S o).Joins e (.inl (right i)) (.inl (left j)))

include hLeft hRight hCross in
theorem twoTwoEdge_exists (e : Kind.K33.Edge) :
    ∃ j,(splitGraph A S o).Joins j (twoTwoNode o left right (.inl e.1)) (twoTwoNode o left right (.inr e.2)) := by
  rcases e with ⟨i,j⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact ⟨.inr (),Or.inl rfl⟩
  · exact hLeft j
  · obtain ⟨k,hk⟩ := hRight i
    exact ⟨k,hk.symm⟩
  · exact hCross i j

def twoTwoEdge (e : Kind.K33.Edge) : K ⊕ Unit :=
  Classical.choose (twoTwoEdge_exists A S o left right hLeft hRight hCross e)

theorem twoTwoEdge_joins (e : Kind.K33.Edge) :
    (splitGraph A S o).Joins (twoTwoEdge A S o left right hLeft hRight hCross e)
      (twoTwoNode o left right (.inl e.1)) (twoTwoNode o left right (.inr e.2)) :=
  Classical.choose_spec (twoTwoEdge_exists A S o left right hLeft hRight hCross e)

include separate in
theorem twoTwoEdge_inj :
    Function.Injective (twoTwoEdge A S o left right hLeft hRight hCross) := by
  intro e f h
  have he := twoTwoEdge_joins A S o left right hLeft hRight hCross e
  have hf := twoTwoEdge_joins A S o left right hLeft hRight hCross f
  rw [h] at he
  let node := twoTwoNode o left right
  have hinj := twoTwoNode_inj o left right separate
  rcases he with he|he <;> rcases hf with hf|hf
  · exact Prod.ext (Sum.inl.inj (hinj (congrArg Prod.fst (he.symm.trans hf))))
                   (Sum.inr.inj (hinj (congrArg Prod.snd (he.symm.trans hf))))
  · have hh : (Sum.inl e.1 : Kind.K33.Vertex)=.inr f.2 := hinj (congrArg Prod.fst (he.symm.trans hf))
    cases hh
  · have hh : (Sum.inr e.2 : Kind.K33.Vertex)=.inl f.1 := hinj (congrArg Prod.fst (he.symm.trans hf))
    cases hh
  · exact Prod.ext (Sum.inl.inj (hinj (congrArg Prod.snd (he.symm.trans hf))))
                   (Sum.inr.inj (hinj (congrArg Prod.fst (he.symm.trans hf))))

def twoTwoInSplit : Subdivision Kind.K33.graph (splitGraph A S o) := by
  let node : Kind.K33.Vertex ↪ SplitNode o := ⟨twoTwoNode o left right,twoTwoNode_inj o left right separate⟩
  let edge : Kind.K33.Edge ↪ K ⊕ Unit := ⟨twoTwoEdge A S o left right hLeft hRight hCross,
    twoTwoEdge_inj A S o left right separate hLeft hRight hCross⟩
  have hn (j : Kind.K33.Edge) : node (.inl j.1)≠node (.inr j.2) :=
    fun h => Sum.inl_ne_inr (node.injective h)
  let W (j : Kind.K33.Edge) : (splitGraph A S o).Path (node (.inl j.1)) (node (.inr j.2)) :=
    oneWire (hn j) (twoTwoEdge_joins A S o left right hLeft hRight hCross j)
  refine ⟨node,W,?_,?_,?_⟩
  · intro j a h
    exact oneWire_interior_empty _ _ _ h
  · intro j l h a hj
    exact (oneWire_interior_empty _ _ _ hj).elim
  · intro j l h
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hh : edge j=edge l := (oneWire_edge _ _ he).symm.trans (oneWire_edge _ _ hf)
    exact h (edge.injective hh)

def twoTwoNative : Subdivision Kind.K33.graph G :=
  (splitNativeSubdivision A S o ho).composeShort
    (twoTwoInSplit A S o left right separate hLeft hRight hCross)
    (fun _ => by change 1≤2; decide)

theorem twoTwoNative_edges (e : E) :
    e∈(twoTwoNative A S o ho left right separate hLeft hRight hCross).edges ↔
      ∃ j∈(twoTwoInSplit A S o left right separate hLeft hRight hCross).edges,
        e∈((splitNativeSubdivision A S o ho).wire j).edges :=
  Subdivision.composeShort_edge_exact _ _ _ e

#print axioms twoTwoNative
#print axioms twoTwoNative_edges
end
end Kuratowski.SplitRep
