import Kuratowski.BGExtensions

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}

private theorem eq_if_joins_same_ends {G : Graph V E} (hG : G.IsSimple)
    {e f : E} {a b : V} (he : G.Joins e a b) (hf : G.Joins f a b) : e=f := by
  apply hG.2 (ff:=f)
  rcases hf with h | h
  · simpa [h] using he
  · simpa [h] using he.symm

/-- If the entire old subdivision consists of one-edge wires, an omitted
actual edge on old ends is not parallel in its suppressed prototype. -/
theorem omitted_unit_wire_not_parallel [Fintype L]
    {H : Graph U L} {G : Graph V E} (D : Subdivision H G)
    (hG : G.IsSimple) (hUnit : ∀ j, (D.wire j).length=1)
    {e : E} (he : e∉D.edges) {a b : U}
    (hab : G.Joins e (D.branch a) (D.branch b)) :
    a≠b ∧ ∀ j, ¬H.Joins j a b := by
  constructor
  · intro h
    subst b
    rcases hab with h | h
    · exact hG.1 e (by simp [h])
    · exact hG.1 e (by simp [h])
  · intro j hj
    let P := D.wire j
    let i : Fin P.length := ⟨0,P.positive⟩
    have hi₀ : i.castSucc=0 := Fin.ext rfl
    have hi₁ : i.succ=Fin.last P.length := Fin.ext (hUnit j).symm
    have hP := P.adjacent i
    rw [hi₀,hi₁,P.first,P.last] at hP
    have hP' : G.Joins (P.edge i) (D.branch a) (D.branch b) := by
      rcases hj with h | h
      · simpa [h] using hP
      · simpa [h] using hP.symm
    exact he ((Subdivision.mem_edges D e).mpr ⟨j,
      (P.mem_edges e).mpr ⟨i,eq_if_joins_same_ends hG hP' hab⟩⟩)

theorem simple_add_fresh_old_edge {H : Graph U L} (hH : H.IsSimple) {a b : U}
    (hab : a≠b) (hfresh : ∀ j, ¬H.Joins j a b) : (H.addVirtual a b).IsSimple := by
  constructor
  · intro e
    cases e with
    | none => exact hab
    | some e => exact hH.1 e
  · intro e f h
    cases e with
    | none =>
      cases f with
      | none => rfl
      | some f =>
        exfalso
        apply hfresh f
        rcases h with h | h
        · exact Or.inl (Prod.ext (by exact (congrArg Prod.fst h).symm)
            (by exact (congrArg Prod.snd h).symm))
        · exact Or.inr (Prod.ext (by exact (congrArg Prod.snd h).symm)
            (by exact (congrArg Prod.fst h).symm))
    | some e =>
      cases f with
      | none => exact False.elim (hfresh e h)
      | some f => exact congrArg some (hH.2 h)

def keep_path_under_old_edge {H : Graph U L} {a b x y : U} (p : H.Path x y) :
    (H.addVirtual a b).Path x y where
  length := p.length
  positive := p.positive
  vertex := p.vertex
  edge := ⟨fun i => some (p.edge i),fun _ _ h => p.edge.injective (Option.some.inj h)⟩
  first := p.first
  last := p.last
  adjacent := fun i => p.adjacent i

theorem deletion_connectivity_add_old_edge [DecidableEq U] {H : Graph U L} (a b : U)
    (hc : ∀ X : Finset U, X.card<3 → ∀ x y, x∉X → y∉X → ConnectsWithout H X x y) :
    ∀ X : Finset U, X.card<3 → ∀ x y, x∉X → y∉X → ConnectsWithout (H.addVirtual a b) X x y := by
  intro X hx x y hX hY
  rcases hc X hx x y hX hY with h | ⟨p,hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨keep_path_under_old_edge p,hp⟩

theorem unit_wire_old_edge_extension [Fintype L] [DecidableEq U]
    {H : Graph U L} {G : Graph V E} (D : Subdivision H G)
    (hH : H.IsSimple) (hG : G.IsSimple) (hUnit : ∀ j, (D.wire j).length=1)
    (hc : ∀ X : Finset U, X.card<3 → ∀ x y, x∉X → y∉X → ConnectsWithout H X x y)
    {e : E} (he : e∉D.edges) {a b : U}
    (hab : G.Joins e (D.branch a) (D.branch b)) :
    (H.addVirtual a b).IsSimple ∧
      ∀ X : Finset U, X.card<3 → ∀ x y, x∉X → y∉X → ConnectsWithout (H.addVirtual a b) X x y := by
  obtain ⟨hne,hfresh⟩ := omitted_unit_wire_not_parallel D hG hUnit he hab
  exact ⟨simple_add_fresh_old_edge hH hne hfresh, deletion_connectivity_add_old_edge a b hc⟩

#print axioms omitted_unit_wire_not_parallel
#print axioms unit_wire_old_edge_extension

end Kuratowski.UnitRouting.Stage
