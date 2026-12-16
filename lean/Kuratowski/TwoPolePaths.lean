import Kuratowski.SplicePath

/-! The two-pole restriction itself guarantees no collision between a new
opposite-path interior and any real or virtual vertex used on the first side. -/
namespace Kuratowski
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

namespace Graph.Path
def retarget {a b c d : V} (Q : G.Path a b) (ha : a=c) (hb : b=d) : G.Path c d :=
  ha ▸ hb ▸ Q

@[simp] theorem retarget_edges {a b c d : V} (Q : G.Path a b) (ha : a=c) (hb : b=d) :
    (Q.retarget ha hb).edges=Q.edges := by subst c d; rfl

@[simp] theorem retarget_interior {a b c d : V} (Q : G.Path a b) (ha : a=c) (hb : b=d) (x : V) :
    (Q.retarget ha hb).Interior x ↔ Q.Interior x := by subst c d; rfl
end Graph.Path

namespace TwoPole

def reverseSides (Z : TwoPole G) : TwoPole G where
  left := Z.right
  right := Z.left
  apart := Z.apart.symm
  s := Z.s
  t := Z.t
  distinct := Z.distinct
  common x h h' := Z.common x h' h

theorem interior_avoids (Z : TwoPole G) {a b : V}
    (P : (G.addVirtual Z.s Z.t).Path a b) (Q : G.Path Z.s Z.t)
    (hp : P.edges⊆augmented Z.left) (hq : Q.edges⊆Z.right) :
    ∀ x : V, Q.Interior x → ∀ j, P.vertex j≠x := by
  intro x hx j he
  have hxs := Q.interior_ne_start hx
  have hxt := Q.interior_ne_end hx
  obtain ⟨f,hf,hi⟩ := P.vertex_has_incident j
  rw [he] at hi
  cases f with
  | none =>
    rcases hi with h|h
    · exact hxs h.symm
    · exact hxt h.symm
  | some e =>
    obtain ⟨k,_,_,hk⟩ := hx
    obtain ⟨f,hfQ,hif⟩ := Q.vertex_has_incident k
    rw [hk] at hif
    have hex : e∈Z.left := realPart_subset hp ((mem_realPart P.edges e).mpr hf)
    exact (Z.common x ⟨e,hex,hi⟩ ⟨f,hq hfQ,hif⟩).elim hxs hxt

theorem edge_ids_avoid (Z : TwoPole G) {a b : V}
    (P : (G.addVirtual Z.s Z.t).Path a b) (Q : G.Path Z.s Z.t)
    (hp : P.edges⊆augmented Z.left) (hq : Q.edges⊆Z.right) :
    ∀ i : Fin P.length, ∀ j : Fin Q.length, P.edge i≠some (Q.edge j) := by
  intro i j h
  have hP := (P.mem_edges _).mpr ⟨i,h⟩
  have hQ := hq ((Q.mem_edges _).mpr ⟨j,rfl⟩)
  exact Finset.disjoint_left.mp Z.apart (realPart_subset hp ((mem_realPart _ _).mpr hP)) hQ

/-- Replace the virtual edge, iff this wire actually uses it. -/
theorem liftPath (Z : TwoPole G) {a b : V}
    (P : (G.addVirtual Z.s Z.t).Path a b) (Q : G.Path Z.s Z.t)
    (hp : P.edges⊆augmented Z.left) (hq : Q.edges⊆Z.right) :
    ∃ R : G.Path a b,
      R.edges=realPart P.edges ∪ (if none∈P.edges then Q.edges else ∅) ∧
      ∀ x : V, R.Interior x → P.Interior x ∨ (none∈P.edges ∧ Q.Interior x) := by
  by_cases hv : none∈P.edges
  · obtain ⟨i,hi⟩ := (P.mem_edges none).mp hv
    have had := P.adjacent i
    rw [hi] at had
    change (Z.s,Z.t)=(P.vertex i.castSucc,P.vertex i.succ) ∨
      (Z.s,Z.t)=(P.vertex i.succ,P.vertex i.castSucc) at had
    have hW : ∃ W : G.Path (P.vertex i.castSucc) (P.vertex i.succ),
        W.edges=Q.edges ∧ ∀ x : V, W.Interior x ↔ Q.Interior x := by
      rcases had with had|had
      · exact ⟨Q.retarget (congrArg Prod.fst had) (congrArg Prod.snd had),by simp⟩
      · exact ⟨Q.reverse.retarget (congrArg Prod.snd had) (congrArg Prod.fst had),by simp⟩
    obtain ⟨W,hWe,hWi⟩ := hW
    have havo := Z.interior_avoids P Q hp hq
    have havo' : ∀ x : V, W.Interior x → ∀ j, P.vertex j≠x :=
      fun x h => havo x ((hWi x).mp h)
    have hdis : ∀ j : Fin P.length, ∀ k : Fin W.length, P.edge j ≠ some (W.edge k) := by
      intro j k he
      have hw : W.edge k∈W.edges := (W.mem_edges _).mpr ⟨k,rfl⟩
      rw [hWe] at hw
      obtain ⟨l,hl⟩ := (Q.mem_edges _).mp hw
      exact Z.edge_ids_avoid P Q hp hq j l (he.trans (congrArg some hl.symm))
    refine ⟨P.splice i W hi havo' hdis,?_,?_⟩
    · rw [P.splice_edges,hWe,ite_eq_left hv]
    · intro x hx
      rcases P.splice_interior _ _ _ _ _ hx with h|h
      · exact Or.inl h
      · exact Or.inr ⟨hv,(hWi x).mp h⟩
  · refine ⟨P.dropVirtual hv,?_,fun x hx=>Or.inl ((P.dropVirtual_interior hv x).mp hx)⟩
    rw [P.dropVirtual_edges,ite_eq_right hv,Finset.union_empty]

end TwoPole
end
end Kuratowski

