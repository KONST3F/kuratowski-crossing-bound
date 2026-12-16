import Kuratowski.LiftSubdivision
import ShortExpand

/-! Local K5 replacement: contract the selected branch interval to one
virtual edge, then lift that edge through the actual exterior path. -/
namespace Kuratowski
open Classical
noncomputable section

namespace Graph.Path
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {s t : V}
variable (P : G.Path s t)

def toVirtual (a b : V) : (G.addVirtual a b).Path s t where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := ⟨fun i => some (P.edge i),fun _ _ h => P.edge.injective (Option.some.inj h)⟩
  first := P.first
  last := P.last
  adjacent := fun i => P.adjacent i

@[simp] theorem toVirtual_interior (a b x : V) : (P.toVirtual a b).Interior x ↔ P.Interior x := Iff.rfl

@[simp] theorem mem_toVirtual_some (a b : V) (e : E) :
    some e ∈ (P.toVirtual a b).edges ↔ e ∈ P.edges := by
  rw [mem_edges,mem_edges]
  change (∃ i : Fin P.length, some (P.edge i) = some e) ↔ _
  simp

@[simp] theorem not_none_toVirtual (a b : V) : none ∉ (P.toVirtual a b).edges := by
  simp [toVirtual]

variable {P}
variable (l r : Fin (P.length+1)) (h : l < r)
include h

def contractedLen : Nat := P.length - (r.val-l.val-1)

private theorem contractedLen_eq : P.contractedLen l r + (r.val-l.val-1) = P.length := by
  unfold contractedLen
  have hr := r.isLt
  have hh : l.val < r.val := h
  omega

private theorem left_lt_contracted : l.val < P.contractedLen l r := by
  have hh : l.val < r.val := h
  have hr := r.isLt
  have := P.contractedLen_eq l r h
  omega

def keptVertexIndex (i : Fin (P.contractedLen l r+1)) : Fin (P.length+1) :=
  if hi : i.val ≤ l.val then ⟨i.val,by have hr := r.isLt; have hh : l.val < r.val := h; omega⟩
  else ⟨i.val+(r.val-l.val-1),by have hq := i.isLt; have := P.contractedLen_eq l r h; omega⟩

private theorem keptVertexIndex_val (i : Fin (P.contractedLen l r+1)) :
    (keptVertexIndex l r h i).val = (if i.val ≤ l.val then i.val else i.val+(r.val-l.val-1)) := by
  unfold keptVertexIndex
  split <;> rfl

private theorem keptVertexIndex_inj : Function.Injective (keptVertexIndex l r h) := by
  intro i j hh
  have eq := congrArg Fin.val hh
  rw [keptVertexIndex_val,keptVertexIndex_val] at eq
  apply Fin.ext
  split at eq <;> split at eq <;> omega

private theorem keptVertexIndex_first : keptVertexIndex l r h 0 = 0 := by
  apply Fin.ext
  rw [keptVertexIndex_val]
  rfl

private theorem keptVertexIndex_last :
    keptVertexIndex l r h (Fin.last (P.contractedLen l r)) = Fin.last P.length := by
  apply Fin.ext
  rw [keptVertexIndex_val]
  change (if P.contractedLen l r ≤ l.val then _ else _) = P.length
  rw [ite_eq_right (Nat.not_le_of_lt (left_lt_contracted l r h))]
  exact contractedLen_eq l r h

private theorem keptVertexIndex_left (i : Fin (P.contractedLen l r)) (hi : i.val < l.val) :
    (keptVertexIndex l r h i.castSucc).val = i.val ∧
    (keptVertexIndex l r h i.succ).val = i.val+1 := by
  rw [keptVertexIndex_val,keptVertexIndex_val]
  simp only [Fin.val_castSucc,Fin.val_succ]
  rw [ite_eq_left (by omega : i.val ≤ l.val), ite_eq_left (by omega : i.val+1 ≤ l.val)]
  exact ⟨rfl,rfl⟩

private theorem keptVertexIndex_right (i : Fin (P.contractedLen l r)) (hi : l.val < i.val) :
    (keptVertexIndex l r h i.castSucc).val = i.val+(r.val-l.val-1) ∧
    (keptVertexIndex l r h i.succ).val = i.val+(r.val-l.val-1)+1 := by
  rw [keptVertexIndex_val,keptVertexIndex_val]
  simp only [Fin.val_castSucc,Fin.val_succ]
  rw [ite_eq_right (by omega : ¬ i.val ≤ l.val), ite_eq_right (by omega : ¬ i.val+1 ≤ l.val)]
  exact ⟨rfl,by omega⟩

private theorem keptVertexIndex_join (i : Fin (P.contractedLen l r)) (hi : i.val = l.val) :
    keptVertexIndex l r h i.castSucc = l ∧ keptVertexIndex l r h i.succ = r := by
  constructor
  · apply Fin.ext
    rw [keptVertexIndex_val]
    simp [hi]
  · apply Fin.ext
    rw [keptVertexIndex_val]
    simp only [Fin.val_succ]
    rw [ite_eq_right (by omega : ¬ i.val+1 ≤ l.val)]
    have hh : l.val < r.val := h
    omega

def keptEdgeIndex (i : Fin (P.contractedLen l r)) : Fin P.length :=
  if hi : i.val < l.val then ⟨i.val,by have hr := r.isLt; have hh : l.val < r.val := h; omega⟩
  else ⟨i.val+(r.val-l.val-1),by have hi := i.isLt; have := contractedLen_eq l r h; omega⟩

private theorem keptEdgeIndex_val (i : Fin (P.contractedLen l r)) :
    (keptEdgeIndex l r h i).val = (if i.val < l.val then i.val else i.val+(r.val-l.val-1)) := by
  unfold keptEdgeIndex
  split <;> rfl

private theorem keptEdgeIndex_inj : Function.Injective (keptEdgeIndex l r h) := by
  intro i j hh
  have eq := congrArg Fin.val hh
  rw [keptEdgeIndex_val,keptEdgeIndex_val] at eq
  apply Fin.ext
  split at eq <;> split at eq <;> omega

def contractedEdge (i : Fin (P.contractedLen l r)) : Option E :=
  if i.val = l.val then none else some (P.edge (keptEdgeIndex l r h i))

private theorem contractedEdge_inj : Function.Injective (contractedEdge l r h) := by
  intro i j hh
  unfold contractedEdge at hh
  split at hh <;> split at hh
  · exact Fin.ext (by omega)
  · contradiction
  · contradiction
  · exact keptEdgeIndex_inj l r h (P.edge.injective (Option.some.inj hh))

private theorem contractedEdge_adj (i : Fin (P.contractedLen l r)) :
    (G.addVirtual (P.vertex l) (P.vertex r)).Joins (contractedEdge l r h i)
      (P.vertex (keptVertexIndex l r h i.castSucc)) (P.vertex (keptVertexIndex l r h i.succ)) := by
  by_cases hh : i.val = l.val
  · rw [contractedEdge,ite_eq_left hh]
    obtain ⟨ha,hb⟩ := keptVertexIndex_join l r h i hh
    exact .inl (by rw [ha,hb]; rfl)
  · rw [contractedEdge,ite_eq_right hh]
    let j := keptEdgeIndex l r h i
    have eq1 : keptVertexIndex l r h i.castSucc = j.castSucc := by
      apply Fin.ext
      rw [keptVertexIndex_val]
      change _ = (keptEdgeIndex l r h i).val
      rw [keptEdgeIndex_val]
      simp only [Fin.val_castSucc]
      by_cases hi : i.val < l.val
      · rw [ite_eq_left (by omega : i.val ≤ l.val),ite_eq_left hi]
      · rw [ite_eq_right (by omega : ¬i.val ≤ l.val),ite_eq_right hi]
    have eq2 : keptVertexIndex l r h i.succ = j.succ := by
      apply Fin.ext
      rw [keptVertexIndex_val]
      change _ = (keptEdgeIndex l r h i).val+1
      rw [keptEdgeIndex_val]
      simp only [Fin.val_succ]
      by_cases hi : i.val < l.val
      · rw [ite_eq_left (by omega : i.val+1 ≤ l.val),ite_eq_left hi]
      · rw [ite_eq_right (by omega : ¬i.val+1 ≤ l.val),ite_eq_right hi]
        omega
    rw [eq1,eq2]
    exact P.adjacent j

def contractInterval : (G.addVirtual (P.vertex l) (P.vertex r)).Path s t where
  length := P.contractedLen l r
  positive := Nat.lt_of_le_of_lt (Nat.zero_le _) (left_lt_contracted l r h)
  vertex := ⟨fun i => P.vertex (keptVertexIndex l r h i),
    fun _ _ he => keptVertexIndex_inj l r h (P.vertex.injective he)⟩
  edge := ⟨contractedEdge l r h,contractedEdge_inj l r h⟩
  first := by
    change P.vertex (keptVertexIndex l r h 0) = s
    rw [keptVertexIndex_first]
    exact P.first
  last := by
    change P.vertex (keptVertexIndex l r h (Fin.last (P.contractedLen l r))) = t
    rw [keptVertexIndex_last]
    exact P.last
  adjacent := contractedEdge_adj l r h

theorem contractInterval_interior (x : V) : (contractInterval l r h).Interior x → P.Interior x := by
  rintro ⟨i,hi,hl,hx⟩
  refine ⟨keptVertexIndex l r h i,?_,?_,hx⟩
  · intro eq
    exact hi (keptVertexIndex_inj l r h (eq.trans (keptVertexIndex_first l r h).symm))
  · intro eq
    exact hl (keptVertexIndex_inj l r h (eq.trans (keptVertexIndex_last l r h).symm))

theorem contractInterval_virtual : none ∈ (contractInterval l r h).edges := by
  refine ((contractInterval l r h).mem_edges none).mpr
    ⟨⟨l.val,left_lt_contracted l r h⟩,?_⟩
  change contractedEdge l r h ⟨l.val,left_lt_contracted l r h⟩ = none
  simp [contractedEdge]

/-- Precisely the real edges outside the selected interval survive. -/
theorem mem_contractInterval_some (e : E) :
    some e ∈ (contractInterval l r h).edges ↔
      ∃ i : Fin P.length, (i.val < l.val ∨ r.val ≤ i.val) ∧ P.edge i=e := by
  rw [Graph.Path.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    change Fin (P.contractedLen l r) at i
    change (if i.val = l.val then none else some (P.edge (keptEdgeIndex l r h i))) = some e at hi
    split at hi
    · contradiction
    · rename_i hne
      refine ⟨keptEdgeIndex l r h i,?_,Option.some.inj hi⟩
      rw [keptEdgeIndex_val]
      have hh : l.val < r.val := h
      split <;> omega
  · rintro ⟨i,hi,he⟩
    have eq := contractedLen_eq l r h
    have hl := left_lt_contracted l r h
    have hr : l.val < r.val := h
    have hii := i.isLt
    rcases hi with hi | hi
    · let j : Fin (P.contractedLen l r) := ⟨i.val,by omega⟩
      refine ⟨j,?_⟩
      have hj : j.val ≠ l.val := by dsimp [j]; omega
      change contractedEdge l r h j = some e
      rw [contractedEdge,ite_eq_right hj]
      have heq : keptEdgeIndex l r h j = i := by
        apply Fin.ext
        rw [keptEdgeIndex_val]
        exact ite_eq_left hi
      simp [heq,he]
    · let j : Fin (P.contractedLen l r) := ⟨i.val-(r.val-l.val-1),by omega⟩
      have hj : l.val < j.val := by dsimp [j]; omega
      refine ⟨j,?_⟩
      change contractedEdge l r h j = some e
      rw [contractedEdge,ite_eq_right (by omega : j.val ≠ l.val)]
      have heq : keptEdgeIndex l r h j = i := by
        apply Fin.ext
        rw [keptEdgeIndex_val,ite_eq_right (by omega : ¬ j.val < l.val)]
        dsimp [j]
        omega
      simp [heq,he]

#print axioms contractInterval
#print axioms mem_contractInterval_some
end Graph.Path

namespace K5Local

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}
variable (D : Subdivision Kind.K5.graph G) (j : Kind.K5.Edge)
variable (l r : Fin ((D.wire j).length+1)) (h : l<r)

abbrev leftMark : V := (D.wire j).vertex l
abbrev rightMark : V := (D.wire j).vertex r

def intervalEdges : Finset E :=
  (Finset.univ.filter (fun i : Fin (D.wire j).length => l.val ≤ i.val ∧ i.val < r.val)).map
    (D.wire j).edge

theorem mem_intervalEdges (e : E) :
    e ∈ intervalEdges D j l r ↔
      ∃ i : Fin (D.wire j).length, l.val ≤ i.val ∧ i.val < r.val ∧ (D.wire j).edge i=e := by
  simp [intervalEdges,and_assoc]

theorem intervalEdges_sub : intervalEdges D j l r ⊆ (D.wire j).edges := by
  intro e he
  obtain ⟨i,_,_,h⟩ := (mem_intervalEdges D j l r e).mp he
  exact ((D.wire j).mem_edges e).mpr ⟨i,h⟩

def replaceWire (k : Kind.K5.Edge) :
    (G.addVirtual (leftMark D j l) (rightMark D j r)).Path
      (D.branch (Kind.K5.graph.ends k).1) (D.branch (Kind.K5.graph.ends k).2) := by
  by_cases hk : j=k
  · exact hk ▸ Graph.Path.contractInterval l r h
  · exact (D.wire k).toVirtual (leftMark D j l) (rightMark D j r)

@[simp] theorem replaceWire_selected :
    replaceWire D j l r h j = Graph.Path.contractInterval l r h := by
  rw [replaceWire,dite_eq_left rfl]

theorem replaceWire_other {k : Kind.K5.Edge} (hk : j≠k) :
    replaceWire D j l r h k = (D.wire k).toVirtual (leftMark D j l) (rightMark D j r) := by
  rw [replaceWire,dite_eq_right hk]

theorem replaceWire_interior (k : Kind.K5.Edge) (x : V)
    (hi : (replaceWire D j l r h k).Interior x) : (D.wire k).Interior x := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected] at hi
    exact Graph.Path.contractInterval_interior l r h x hi
  · rwa [replaceWire_other D j l r h hk,Graph.Path.toVirtual_interior] at hi

theorem replaceWire_none (k : Kind.K5.Edge) :
    none ∈ (replaceWire D j l r h k).edges ↔ j=k := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected]
    exact ⟨fun _ => rfl,fun _ => Graph.Path.contractInterval_virtual l r h⟩
  · rw [replaceWire_other D j l r h hk]
    exact ⟨fun he => False.elim (Graph.Path.not_none_toVirtual _ _ _ he),fun hh => False.elim (hk hh)⟩

theorem replaceWire_some_old (k : Kind.K5.Edge) (e : E)
    (he : some e ∈ (replaceWire D j l r h k).edges) : e∈(D.wire k).edges := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected,Graph.Path.mem_contractInterval_some] at he
    obtain ⟨i,_,he⟩ := he
    exact ((D.wire j).mem_edges _).mpr ⟨i,he⟩
  · rwa [replaceWire_other D j l r h hk,Graph.Path.mem_toVirtual_some] at he

def contracted : Subdivision Kind.K5.graph (G.addVirtual (leftMark D j l) (rightMark D j r)) where
  branch := D.branch
  wire := replaceWire D j l r h
  interior_avoids_branch := fun k b hi =>
    D.interior_avoids_branch k b (replaceWire_interior D j l r h k _ hi)
  internal_disjoint := fun k m ne x hk hm =>
    D.internal_disjoint k m ne x (replaceWire_interior D j l r h k x hk)
      (replaceWire_interior D j l r h m x hm)
  edge_disjoint := by
    intro k m hkm
    apply Finset.disjoint_left.mpr
    intro e hk hm
    cases e with
    | none =>
      exact hkm (((replaceWire_none D j l r h k).mp hk).symm.trans
        ((replaceWire_none D j l r h m).mp hm))
    | some e =>
      exact Finset.disjoint_left.mp (D.edge_disjoint k m hkm)
        (replaceWire_some_old D j l r h k e hk) (replaceWire_some_old D j l r h m e hm)

theorem contracted_contains_virtual : none ∈ (contracted D j l r h).edges :=
  ((contracted D j l r h).mem_edges none).mpr ⟨j,(replaceWire_none D j l r h j).mpr rfl⟩

theorem contracted_real_exact :
    realPart (contracted D j l r h).edges = D.edges \ intervalEdges D j l r := by
  ext e
  rw [mem_realPart,Finset.mem_sdiff]
  constructor
  · intro he
    obtain ⟨k,hk⟩ := ((contracted D j l r h).mem_edges _).mp he
    have old := replaceWire_some_old D j l r h k e hk
    refine ⟨(D.mem_edges _).mpr ⟨k,old⟩,?_⟩
    intro hin
    by_cases hkj : j=k
    · subst k
      change some e ∈ (replaceWire D j l r h j).edges at hk
      rw [replaceWire_selected,Graph.Path.mem_contractInterval_some] at hk
      obtain ⟨i,hi,hei⟩ := hk
      obtain ⟨a,hal,har,hea⟩ := (mem_intervalEdges D j l r e).mp hin
      have hac := congrArg Fin.val ((D.wire j).edge.injective (hea.trans hei.symm))
      omega
    · exact Finset.disjoint_left.mp (D.edge_disjoint j k hkj)
        (intervalEdges_sub D j l r hin) old
  · rintro ⟨he,hno⟩
    obtain ⟨k,hk⟩ := (D.mem_edges _).mp he
    apply ((contracted D j l r h).mem_edges _).mpr
    refine ⟨k,?_⟩
    change some e ∈ (replaceWire D j l r h k).edges
    by_cases hkj : j=k
    · subst k
      rw [replaceWire_selected,Graph.Path.mem_contractInterval_some]
      obtain ⟨i,hi⟩ := ((D.wire j).mem_edges _).mp hk
      refine ⟨i,?_ ,hi⟩
      by_cases hl : l.val ≤ i.val
      · by_cases hr : i.val < r.val
        · exact False.elim (hno ((mem_intervalEdges D j l r e).mpr ⟨i,hl,hr,hi⟩))
        · exact .inr (by omega)
      · exact .inl (by omega)
    · rw [replaceWire_other D j l r h hkj,Graph.Path.mem_toVirtual_some]
      exact hk

include h in
/-- Literal (L): replace only the chosen old interval and include the whole
external path. The endpoint positions may be old branch nodes or marks. -/
theorem replace_local
    (P : G.Path (leftMark D j l) (rightMark D j r))
    (avoidEdges : Disjoint D.edges P.edges)
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K5.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x) :
    ∃ B : Subdivision Kind.K5.graph G, B.branch = D.branch ∧
      B.edges = (D.edges \ intervalEdges D j l r) ∪ P.edges := by
  let Z : TwoPole G :=
    { left := D.edges \ intervalEdges D j l r
      right := P.edges
      apart := avoidEdges.mono Finset.sdiff_subset (fun _ hx => hx)
      s := leftMark D j l
      t := rightMark D j r
      distinct := fun he => (Nat.ne_of_lt h) (congrArg Fin.val ((D.wire j).vertex.injective he))
      common := by
        intro x hl hr
        obtain ⟨e,he,hx⟩ := hl
        obtain ⟨f,hf,hy⟩ := hr
        obtain ⟨i,hi⟩ := P.incident_vertex hf hy
        rcases P.ends_or_interior i with h | h | h
        · rw [h,P.first] at hi
          exact .inl hi.symm
        · rw [h,P.last] at hi
          exact .inr hi.symm
        · obtain ⟨k,hk⟩ := (D.mem_edges _).mp (Finset.mem_sdiff.mp he).1
          obtain ⟨a,ha⟩ := (D.wire k).incident_vertex hk hx
          exact False.elim (avoidOld x (hi ▸ h) k a ha) }
  let C := contracted D j l r h
  have hc : C.edges ⊆ augmented Z.left := by
    intro e he
    cases e with
    | none => simp [augmented]
    | some e =>
      have hh := (mem_realPart C.edges e).mpr he
      rw [contracted_real_exact] at hh
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e,hh,rfl⟩)
  have hP : P.edges ∈ TwoPole.choices C.edges (pathSets G Z.right Z.s Z.t) := by
    rw [TwoPole.choices,ite_eq_left (contracted_contains_virtual D j l r h)]
    exact (mem_pathSets _ _ _ _ _).mpr ⟨fun _ h => h,P,rfl⟩
  obtain ⟨B,hB,he⟩ := Z.liftSubdivision C hc P.edges hP
  rw [contracted_real_exact] at he
  exact ⟨B,hB,he⟩

include h in
theorem replaces_preserves_marked_edge {e : E}
    (P : G.Path (leftMark D j l) (rightMark D j r))
    (avoidEdges : Disjoint D.edges P.edges)
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K5.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x)
    (he : e ∈ D.edges) (hkeep : e ∉ intervalEdges D j l r) :
    ∃ B : Subdivision Kind.K5.graph G, e ∈ B.edges ∧
      ∀ f, f ∈ B.edges ∧ f ∉ D.edges ↔ f ∈ P.edges := by
  obtain ⟨B,_,hB⟩ := replace_local D j l r h P avoidEdges avoidOld
  refine ⟨B,?_,?_⟩
  · rw [hB]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hkeep⟩)
  · intro f
    rw [hB,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ⟨h,hno⟩
      exact h.resolve_left (fun hm => hno hm.1)
    · intro hf
      exact ⟨.inr hf,fun hold => Finset.disjoint_left.mp avoidEdges hold hf⟩

#print axioms replace_local
#print axioms replaces_preserves_marked_edge

include h in
theorem retains_other_carrier
    (P : G.Path (leftMark D j l) (rightMark D j r))
    (avoidEdges : Disjoint D.edges P.edges)
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K5.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x)
    {k : Kind.K5.Edge} (hjk : j ≠ k) {e : E} (he : e ∈ (D.wire k).edges) :
    ∃ B : Subdivision Kind.K5.graph G, e ∈ B.edges ∧
      ∀ f, f ∈ B.edges ∧ f ∉ D.edges ↔ f ∈ P.edges := by
  apply replaces_preserves_marked_edge D j l r h P avoidEdges avoidOld
    ((D.mem_edges e).mpr ⟨k,he⟩)
  intro hno
  exact Finset.disjoint_left.mp (D.edge_disjoint j k hjk)
    (intervalEdges_sub D j l r hno) he

#print axioms retains_other_carrier

end K5Local


end
end Kuratowski
