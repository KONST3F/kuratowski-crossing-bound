import K5Local

/-! Local interval replacement in the bipartite core; no change of
witness kind or any additional exterior edge. -/
namespace Kuratowski
open Classical
noncomputable section

namespace K33Local

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}
variable (D : Subdivision Kind.K33.graph G) (j : Kind.K33.Edge)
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

def replaceWire (k : Kind.K33.Edge) :
    (G.addVirtual (leftMark D j l) (rightMark D j r)).Path
      (D.branch (Kind.K33.graph.ends k).1) (D.branch (Kind.K33.graph.ends k).2) := by
  by_cases hk : j=k
  · exact hk ▸ Graph.Path.contractInterval l r h
  · exact (D.wire k).toVirtual (leftMark D j l) (rightMark D j r)

@[simp] theorem replaceWire_selected :
    replaceWire D j l r h j = Graph.Path.contractInterval l r h := by
  rw [replaceWire,dite_eq_left rfl]

theorem replaceWire_other {k : Kind.K33.Edge} (hk : j≠k) :
    replaceWire D j l r h k = (D.wire k).toVirtual (leftMark D j l) (rightMark D j r) := by
  rw [replaceWire,dite_eq_right hk]

theorem replaceWire_interior (k : Kind.K33.Edge) (x : V)
    (hi : (replaceWire D j l r h k).Interior x) : (D.wire k).Interior x := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected] at hi
    exact Graph.Path.contractInterval_interior l r h x hi
  · rwa [replaceWire_other D j l r h hk,Graph.Path.toVirtual_interior] at hi

theorem replaceWire_none (k : Kind.K33.Edge) :
    none ∈ (replaceWire D j l r h k).edges ↔ j=k := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected]
    exact ⟨fun _ => rfl,fun _ => Graph.Path.contractInterval_virtual l r h⟩
  · rw [replaceWire_other D j l r h hk]
    exact ⟨fun he => False.elim (Graph.Path.not_none_toVirtual _ _ _ he),fun hh => False.elim (hk hh)⟩

theorem replaceWire_some_old (k : Kind.K33.Edge) (e : E)
    (he : some e ∈ (replaceWire D j l r h k).edges) : e∈(D.wire k).edges := by
  by_cases hk : j=k
  · subst k
    rw [replaceWire_selected,Graph.Path.mem_contractInterval_some] at he
    obtain ⟨i,_,he⟩ := he
    exact ((D.wire j).mem_edges _).mpr ⟨i,he⟩
  · rwa [replaceWire_other D j l r h hk,Graph.Path.mem_toVirtual_some] at he

def contracted : Subdivision Kind.K33.graph (G.addVirtual (leftMark D j l) (rightMark D j r)) where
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
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K33.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x) :
    ∃ B : Subdivision Kind.K33.graph G, B.branch = D.branch ∧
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
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K33.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x)
    (he : e ∈ D.edges) (hkeep : e ∉ intervalEdges D j l r) :
    ∃ B : Subdivision Kind.K33.graph G, e ∈ B.edges ∧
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
    (avoidOld : ∀ x, P.Interior x → ∀ k : Kind.K33.Edge,
      ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x)
    {k : Kind.K33.Edge} (hjk : j ≠ k) {e : E} (he : e ∈ (D.wire k).edges) :
    ∃ B : Subdivision Kind.K33.graph G, e ∈ B.edges ∧
      ∀ f, f ∈ B.edges ∧ f ∉ D.edges ↔ f ∈ P.edges := by
  apply replaces_preserves_marked_edge D j l r h P avoidEdges avoidOld
    ((D.mem_edges e).mpr ⟨k,he⟩)
  intro hno
  exact Finset.disjoint_left.mp (D.edge_disjoint j k hjk)
    (intervalEdges_sub D j l r hno) he

#print axioms retains_other_carrier

end K33Local

end
end Kuratowski
