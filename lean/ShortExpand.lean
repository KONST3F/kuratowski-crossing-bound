
import PathConcatenate

/-! Expansion of every subdivision whose compressed wires have length 1 or 2.
This covers all four actual-chord templates. -/
namespace Kuratowski

universe u v u' v' u'' v''
open Classical
noncomputable section

namespace Graph.Path
variable {V : Type u} {E : Type v} {G : Graph V E} {x y a b : V}

def relabelEnds (P : G.Path x y) (hx : x=a) (hy : y=b) : G.Path a b where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := P.edge
  first := P.first.trans hx
  last := P.last.trans hy
  adjacent := P.adjacent

@[simp] theorem relabelEnds_edges (P : G.Path x y) (hx : x=a) (hy : y=b) :
    (P.relabelEnds hx hy).edges=P.edges := rfl

@[simp] theorem relabelEnds_interior (P : G.Path x y) (hx : x=a) (hy : y=b) (z : V) :
    (P.relabelEnds hx hy).Interior z ↔ P.Interior z := Iff.rfl

theorem ends_or_interior (P : G.Path x y) (i : Fin (P.length+1)) :
    i=0 ∨ i=Fin.last P.length ∨ P.Interior (P.vertex i) := by
  by_cases h : i=0
  · exact Or.inl h
  · by_cases hh : i=Fin.last P.length
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨i,h,hh,rfl⟩)

def firstIndex (P : G.Path x y) : Fin P.length := ⟨0,P.positive⟩

def secondIndex (P : G.Path x y) (h : P.length=2) : Fin P.length := ⟨1,by omega⟩

theorem firstIndex_first (P : G.Path x y) : P.vertex P.firstIndex.castSucc=x := P.first

theorem firstIndex_last (P : G.Path x y) (h : P.length=1) :
    P.vertex P.firstIndex.succ=y := by
  rw [show P.firstIndex.succ=Fin.last P.length from Fin.ext h.symm]
  exact P.last

theorem secondIndex_last (P : G.Path x y) (h : P.length=2) :
    P.vertex (P.secondIndex h).succ=y := by
  rw [show (P.secondIndex h).succ=Fin.last P.length from Fin.ext h.symm]
  exact P.last

theorem secondIndex_first (P : G.Path x y) (h : P.length=2) :
    P.vertex (P.secondIndex h).castSucc=P.vertex P.firstIndex.succ := rfl

theorem firstIndex_ne_second (P : G.Path x y) (h : P.length=2) :
    P.firstIndex≠P.secondIndex h := by
  intro d
  have he := congrArg Fin.val d
  change 0=1 at he
  omega

end Graph.Path

namespace Subdivision

variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
  {G : Graph V E} {H : Graph U L}

variable (S : Subdivision H G)

def oriented {e : L} {a b : U} (h : H.Joins e a b) : G.Path (S.branch a) (S.branch b) :=
  if hh : H.ends e = (a,b) then
    (S.wire e).relabelEnds (congrArg (fun z => S.branch z.1) hh)
      (congrArg (fun z => S.branch z.2) hh)
  else
    let hh' := h.resolve_left hh
    (S.wire e).reverse.relabelEnds (congrArg (fun z => S.branch z.2) hh')
      (congrArg (fun z => S.branch z.1) hh')

@[simp] theorem oriented_edges {e : L} {a b : U} (h : H.Joins e a b) :
    (S.oriented h).edges=(S.wire e).edges := by
  unfold oriented
  split <;> simp only [Graph.Path.relabelEnds_edges,Graph.Path.reverse_edges]

@[simp] theorem oriented_interior {e : L} {a b : U} (h : H.Joins e a b) (x : V) :
    (S.oriented h).Interior x ↔ (S.wire e).Interior x := by
  unfold oriented
  split <;> simp only [Graph.Path.relabelEnds_interior,Graph.Path.reverse_interior]

theorem oriented_onlyJoin {e f : L} {a b c : U}
    (h₁ : H.Joins e a b) (h₂ : H.Joins f b c) (hEF : e≠f) (hac : a≠c) :
    (S.oriented h₁).OnlyJoin (S.oriented h₂) := by
  let P := S.oriented h₁
  let Q := S.oriented h₂
  have hA (x : V) (hx : P.Interior x) (u : U) : x≠S.branch u :=
    fun d => S.interior_avoids_branch e u ((S.oriented_interior h₁ _).mp (d ▸ hx))
  have hB (x : V) (hx : Q.Interior x) (u : U) : x≠S.branch u :=
    fun d => S.interior_avoids_branch f u ((S.oriented_interior h₂ _).mp (d ▸ hx))
  have hab : S.branch a ≠ S.branch b := P.endpoints_ne
  have hbc : S.branch b ≠ S.branch c := Q.endpoints_ne
  intro i j hz
  change P.vertex i=Q.vertex j at hz
  change i=Fin.last P.length ∧ j=0
  rcases P.ends_or_interior i with rfl|rfl|hi
  · rcases Q.ends_or_interior j with rfl|rfl|hj
    · exact (hab (P.first.symm.trans (hz.trans Q.first))).elim
    · exact (hac (S.branch.injective (P.first.symm.trans (hz.trans Q.last)))).elim
    · exact (hB _ hj a (hz.symm.trans P.first)).elim
  · rcases Q.ends_or_interior j with rfl|rfl|hj
    · exact ⟨rfl,rfl⟩
    · exact (hbc (P.last.symm.trans (hz.trans Q.last))).elim
    · exact (hB _ hj b (hz.symm.trans P.last)).elim
  · rcases Q.ends_or_interior j with rfl|rfl|hj
    · exact (hA _ hi b (hz.trans Q.first)).elim
    · exact (hA _ hi c (hz.trans Q.last)).elim
    · have h := S.internal_disjoint e f hEF _ ((S.oriented_interior h₁ _).mp hi)
      exact (h ((S.oriented_interior h₂ _).mp (hz.symm ▸ hj))).elim

variable {x y : U} (P : H.Path x y)

def expandedOne (h : P.length=1) : G.Path (S.branch x) (S.branch y) :=
  (S.oriented (P.adjacent P.firstIndex)).relabelEnds
    (congrArg S.branch P.firstIndex_first) (congrArg S.branch (P.firstIndex_last h))

def expandedTwoFirst : G.Path (S.branch x) (S.branch (P.vertex P.firstIndex.succ)) :=
  (S.oriented (P.adjacent P.firstIndex)).relabelEnds
    (congrArg S.branch P.firstIndex_first) rfl

def expandedTwoLast (h : P.length=2) :
    G.Path (S.branch (P.vertex P.firstIndex.succ)) (S.branch y) :=
  (S.oriented (P.adjacent (P.secondIndex h))).relabelEnds
    (congrArg S.branch (P.secondIndex_first h)) (congrArg S.branch (P.secondIndex_last h))

theorem first_second_edge_ne (h : P.length=2) :
    P.edge P.firstIndex≠P.edge (P.secondIndex h) :=
  fun he => P.firstIndex_ne_second h (P.edge.injective he)

theorem expandedTwo_onlyJoin (h : P.length=2) :
    (S.expandedTwoFirst P).OnlyJoin (S.expandedTwoLast P h) := by
  have hxz : P.vertex P.firstIndex.castSucc ≠ P.vertex (P.secondIndex h).succ := by
    rw [P.firstIndex_first,P.secondIndex_last h]
    exact P.endpoints_ne
  have hm := S.oriented_onlyJoin (P.adjacent P.firstIndex) (P.adjacent (P.secondIndex h))
    (first_second_edge_ne P h)
  -- Unify the two definitionally equal descriptions of the interior join.
  exact hm hxz

theorem expandedTwo_disjoint (h : P.length=2) :
    Disjoint (S.expandedTwoFirst P).edges (S.expandedTwoLast P h).edges := by
  simp only [expandedTwoFirst,expandedTwoLast,Graph.Path.relabelEnds_edges,oriented_edges]
  exact S.edge_disjoint _ _ (first_second_edge_ne P h)

def expandedTwo (h : P.length=2) : G.Path (S.branch x) (S.branch y) :=
  (S.expandedTwoFirst P).appendDisjoint (S.expandedTwoLast P h)
    (S.expandedTwo_onlyJoin P h) (S.expandedTwo_disjoint P h)

def expandedShort (h : P.length≤2) : G.Path (S.branch x) (S.branch y) :=
  if ho : P.length=1 then S.expandedOne P ho
  else S.expandedTwo P (by have hp := P.positive; omega)


private theorem oneEdge (ho : P.length=1) (e : L) : e∈P.edges ↔ e=P.edge P.firstIndex := by
  rw [P.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    have hij : i=P.firstIndex := Fin.ext (by
      have hh := i.isLt
      change i.val=0
      omega)
    rw [hij] at hi
    exact hi.symm
  · intro h
    exact ⟨P.firstIndex,h.symm⟩

private theorem twoEdges (ht : P.length=2) (e : L) :
    e∈P.edges ↔ e=P.edge P.firstIndex ∨ e=P.edge (P.secondIndex ht) := by
  rw [P.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    have h : i.val=0 ∨ i.val=1 := by have hi := i.isLt; omega
    rcases h with h|h
    · have h' : i=P.firstIndex := Fin.ext h
      rw [h'] at hi
      exact Or.inl hi.symm
    · have h' : i=P.secondIndex ht := Fin.ext h
      rw [h'] at hi
      exact Or.inr hi.symm
  · intro h
    rcases h with h|h
    · exact ⟨P.firstIndex,h.symm⟩
    · exact ⟨P.secondIndex ht,h.symm⟩

private theorem noInteriorOne (ho : P.length=1) (z : U) : ¬P.Interior z := by
  rintro ⟨i,hi,hl,_⟩
  have hn : i.val=0 ∨ i.val=1 := by have hii:=i.isLt; omega
  rcases hn with h|h
  · exact hi (Fin.ext h)
  · exact hl (Fin.ext (h.trans ho.symm))

private theorem interiorTwo (ht : P.length=2) (z : U) :
    P.Interior z ↔ z=P.vertex P.firstIndex.succ := by
  constructor
  · rintro ⟨i,hi,hl,he⟩
    have h0 : i.val≠0 := fun h=>hi (Fin.ext h)
    have h2 : i.val≠2 := fun h=>hl (Fin.ext (h.trans ht.symm))
    have hj : i.val=1 := by have hii := i.isLt; omega
    have heq : i=P.firstIndex.succ := Fin.ext hj
    exact he.symm.trans (congrArg P.vertex heq)
  · intro h
    refine ⟨P.firstIndex.succ,?_,?_,h.symm⟩
    · intro he
      have hh := congrArg Fin.val he
      change 1=0 at hh
      omega
    · intro he
      have hh := congrArg Fin.val he
      change 1=P.length at hh
      omega

theorem expandedShort_mem_edges (h : P.length≤2) (e : E) :
    e∈(S.expandedShort P h).edges ↔ ∃ j∈P.edges, e∈(S.wire j).edges := by
  unfold expandedShort
  split
  · rename_i ho
    simp only [expandedOne, Graph.Path.relabelEnds_edges, oriented_edges, oneEdge P ho]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  · rename_i ho
    have ht : P.length=2 := by have hp:=P.positive; omega
    simp only [expandedTwo, Graph.Path.appendDisjoint_edges, expandedTwoFirst, expandedTwoLast,
      Graph.Path.relabelEnds_edges,oriented_edges,Finset.mem_union,twoEdges P ht]
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
    · rintro ⟨j,h,hj⟩
      rcases h with rfl|rfl
      · exact Or.inl hj
      · exact Or.inr hj

theorem expandedShort_interior (h : P.length≤2) (z : V) :
    (S.expandedShort P h).Interior z ↔
      (∃ j∈P.edges, (S.wire j).Interior z) ∨ (∃ u, P.Interior u ∧ z=S.branch u) := by
  unfold expandedShort
  split
  · rename_i ho
    simp only [expandedOne,Graph.Path.relabelEnds_interior,oriented_interior,oneEdge P ho,
      noInteriorOne P ho,false_and,exists_false,or_false]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  · rename_i ho
    have ht : P.length=2 := by have hp:=P.positive; omega
    simp only [expandedTwo, Graph.Path.appendDisjoint_interior, expandedTwoFirst, expandedTwoLast,
      Graph.Path.relabelEnds_interior,oriented_interior,twoEdges P ht,interiorTwo P ht]
    constructor
    · intro h
      rcases h with h|h|h
      · exact Or.inl ⟨_,Or.inl rfl,h⟩
      · exact Or.inr ⟨_,rfl,h⟩
      · exact Or.inl ⟨_,Or.inr rfl,h⟩
    · intro h
      rcases h with ⟨j,h,hj⟩|⟨u,rfl,hu⟩
      · rcases h with rfl|rfl
        · exact Or.inl hj
        · exact Or.inr (Or.inr hj)
      · exact Or.inr (Or.inl hu)

variable {W : Type u''} {M : Type v''} {J : Graph W M}
variable (T : Subdivision J H) (hs : ∀ i, (T.wire i).length≤2)

/-- A genuine expansion when each compressed wire has at most two edges. -/
def composeShort : Subdivision J G where
  branch := T.branch.trans S.branch
  wire := fun i=>S.expandedShort (T.wire i) (hs i)
  interior_avoids_branch := by
    intro i d h
    rcases (S.expandedShort_interior (T.wire i) (hs i) _).mp h with ⟨e,_,he⟩|⟨u,hu,h⟩
    · exact S.interior_avoids_branch e (T.branch d) he
    · have he : T.branch d=u := S.branch.injective h
      exact T.interior_avoids_branch i d (he.symm ▸ hu)
  internal_disjoint := by
    intro i j hij z hi hj
    rcases (S.expandedShort_interior (T.wire i) (hs i) z).mp hi with ⟨e,hei,he⟩|⟨u,hu,heu⟩
    · rcases (S.expandedShort_interior (T.wire j) (hs j) z).mp hj with ⟨f,hfj,hf⟩|⟨v,hv,hev⟩
      · have hef : e≠f := by
          intro h
          subst f
          exact Finset.disjoint_left.mp (T.edge_disjoint i j hij) hei hfj
        exact S.internal_disjoint e f hef z he hf
      · exact S.interior_avoids_branch e v (hev ▸ he)
    · rcases (S.expandedShort_interior (T.wire j) (hs j) z).mp hj with ⟨f,_,hf⟩|⟨v,hv,hev⟩
      · exact S.interior_avoids_branch f u (heu ▸ hf)
      · have h : u=v := S.branch.injective (heu.symm.trans hev)
        exact T.internal_disjoint i j hij v (h ▸ hu) hv
  edge_disjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    obtain ⟨l,hl,hel⟩ := (S.expandedShort_mem_edges (T.wire i) (hs i) e).mp hi
    obtain ⟨r,hr,her⟩ := (S.expandedShort_mem_edges (T.wire j) (hs j) e).mp hj
    have hlr : l≠r := by
      intro h
      subst r
      exact Finset.disjoint_left.mp (T.edge_disjoint i j hij) hl hr
    exact Finset.disjoint_left.mp (S.edge_disjoint l r hlr) hel her

theorem composeShort_edge_exact [Fintype M] (e : E) :
    e ∈ (S.composeShort T hs).edges ↔ ∃ j∈T.edges, e ∈ (S.wire j).edges := by
  rw [mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,h⟩ := (S.expandedShort_mem_edges (T.wire i) (hs i) e).mp hi
    exact ⟨j,(T.mem_edges _).mpr ⟨i,hj⟩,h⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨i,hi⟩ := (T.mem_edges j).mp hj
    exact ⟨i,(S.expandedShort_mem_edges (T.wire i) (hs i) e).mpr ⟨j,hi,h⟩⟩

end Subdivision
end
end Kuratowski
