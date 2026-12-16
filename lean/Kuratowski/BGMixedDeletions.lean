import Kuratowski.BGEar

namespace Kuratowski.UnitRouting.Stage

universe u v
open Split
variable {V : Type u} {E : Type v}
variable [DecidableEq V]
variable (G : Graph V E)

private theorem cases_injective {T : Type _} {n : ℕ} (a : T) (f : Fin n → T)
    (hi : Function.Injective f) (hn : ∀ i, f i≠a) :
    Function.Injective (Fin.cases a f : Fin (n+1) → T) := by
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · intro _
      rfl
    · intro h
      exact False.elim (hn l h.symm)
  · refine Fin.cases ?_ (fun l => ?_) j
    · intro h
      exact False.elim (hn k h)
    · intro h
      exact congrArg Fin.succ (hi h)

def prepend {a z b : V} {e : E} (P : G.Path z b) (he : G.Joins e a z)
    (ha : ∀ i, P.vertex i≠a) : G.Path a b where
  length := P.length+1
  positive := Nat.succ_pos _
  vertex := ⟨Fin.cases a P.vertex,cases_injective a P.vertex P.vertex.injective ha⟩
  edge := ⟨Fin.cases e P.edge,cases_injective e P.edge P.edge.injective (fun i hi => by
    obtain ⟨j,hj⟩ := P.incident_vertex ((P.mem_edges e).mpr ⟨i,hi⟩) he.incident_left
    exact ha j hj)⟩
  first := rfl
  last := by
    change Fin.cases a P.vertex (Fin.last (P.length+1))=b
    rw [← Fin.succ_last,Fin.cases_succ]
    exact P.last
  adjacent := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · change G.Joins e a (P.vertex 0)
      rw [P.first]
      exact he
    · exact P.adjacent j

omit [DecidableEq V] in
theorem prepend_vertex_cases {a z b : V} {e : E} (P : G.Path z b) (he : G.Joins e a z)
    (ha : ∀ i, P.vertex i≠a) (i : Fin ((prepend G P he ha).length+1)) :
    (prepend G P he ha).vertex i=a ∨ ∃ j, (prepend G P he ha).vertex i=P.vertex j := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl rfl
  · exact Or.inr ⟨j,rfl⟩

omit [DecidableEq V] in
theorem prepend_edge_cases {a z b : V} {e : E} (P : G.Path z b) (he : G.Joins e a z)
    (ha : ∀ i, P.vertex i≠a) (i : Fin (prepend G P he ha).length) :
    (prepend G P he ha).edge i=e ∨ ∃ j, (prepend G P he ha).edge i=P.edge j := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl rfl
  · exact Or.inr ⟨j,rfl⟩

private def pickEnd (a b : V) (e : E) : V :=
  if (G.ends e).1≠a ∧ (G.ends e).1≠b then (G.ends e).1 else (G.ends e).2

private theorem picked_incident (a b : V) (e : E) : G.Incident e (pickEnd G a b e) := by
  unfold pickEnd
  split <;> simp [Graph.Incident]

private theorem pickEnd_ne (hloop : G.Loopless) (a b : V) (e : E)
    (he : ¬G.Joins e a b) : pickEnd G a b e≠a ∧ pickEnd G a b e≠b := by
  unfold pickEnd
  by_cases h : (G.ends e).1≠a ∧ (G.ends e).1≠b
  · simp [h]
  · rw [ite_eq_right h]
    have hfst : (G.ends e).1=a ∨ (G.ends e).1=b := by
      by_cases ha : (G.ends e).1=a
      · exact Or.inl ha
      · exact Or.inr (by by_contra hb; exact h ⟨ha,hb⟩)
    rcases hfst with ha | hb
    · exact ⟨fun hc => hloop e (ha.trans hc.symm),
             fun hc => he (Or.inl (Prod.ext ha hc))⟩
    · exact ⟨fun hc => he (Or.inr (Prod.ext hb hc)),
             fun hc => hloop e (hb.trans hc.symm)⟩

/-- Two deletions can be shared between vertices and edges. The proof uses
a special handling only for edges directly joining the designated survivors. -/
theorem mixed_deletion_path [Fintype V] [DecidableEq E] (hloop : G.Loopless)
    (hsize : 4≤Fintype.card V)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b)
    (X : Finset V) (Y : Finset E) (hXY : X.card+Y.card≤2)
    (a b : V) (ha : a∉X) (hb : b∉X) (hab : a≠b) :
    ∃ p : G.Path a b, (∀ i, p.vertex i∉X) ∧ Disjoint p.edges Y := by
  classical
  let Y₀ := Y.filter (fun e => ¬G.Joins e a b)
  let Z := X ∪ Y₀.image (pickEnd G a b)
  have mY (e : E) : e∈Y₀ ↔ e∈Y ∧ ¬G.Joins e a b := by simp [Y₀]
  have hXZ : X⊆Z := fun _ h => Finset.mem_union_left _ h
  have hZ : Z.card ≤ X.card + Y₀.card := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have habZ : a∉Z ∧ b∉Z := by
    constructor
    · intro hh
      rcases Finset.mem_union.mp hh with hx | hx
      · exact ha hx
      · obtain ⟨e,he,heA⟩ := Finset.mem_image.mp hx
        exact (pickEnd_ne G hloop a b e ((mY e).mp he).2).1 heA
    · intro hh
      rcases Finset.mem_union.mp hh with hx | hx
      · exact hb hx
      · obtain ⟨e,he,heB⟩ := Finset.mem_image.mp hx
        exact (pickEnd_ne G hloop a b e ((mY e).mp he).2).2 heB
  have avoids₀ {s t : V} (P : G.Path s t) (hP : ∀ i, P.vertex i∉Z)
      {f : E} (hf : f∈P.edges) : f∉Y₀ := by
    intro hy
    obtain ⟨i,hi⟩ := P.incident_vertex hf (picked_incident G a b f)
    have hZ' : pickEnd G a b f∈Z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    exact hP i (hi ▸ hZ')
  by_cases he : ∃ e∈Y, G.Joins e a b
  · obtain ⟨e,heY,heAB⟩ := he
    have hY₀ : Y₀.card<Y.card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
      exact ((mY e).mp (h.symm ▸ heY)).2 heAB
    have hZ₁ : Z.card≤1 := by omega
    let W := insert b Z
    let W' := insert a Z
    have hW : W.card≤2 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hZ₁)
    have hW' : W'.card≤2 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hZ₁)
    have haW : a∉W := by simp [W,hab,habZ.1]
    have hbW' : b∉W' := by simp [W',hab.symm,habZ.2]
    have hx : ∃ x : V, x≠a ∧ x∉W := by
      by_contra hh
      have hsub : (Finset.univ : Finset V)⊆insert a W := by
        intro x _
        by_cases hx : x=a
        · exact Finset.mem_insert.mpr (Or.inl hx)
        · exact Finset.mem_insert.mpr (Or.inr (by by_contra hx'; exact hh ⟨x,hx,hx'⟩))
      have hh' := Finset.card_le_card hsub
      rw [Finset.card_univ] at hh'
      have hl := Finset.card_insert_le a W
      omega
    obtain ⟨x,hxa,hxW⟩ := hx
    rcases hc W (by omega) a x haW hxW with hax | ⟨P,hP⟩
    · exact False.elim (hxa hax.1.symm)
    let i : Fin P.length := ⟨0,P.positive⟩
    let z := P.vertex i.succ
    have hzW : z∉W := hP _
    have hzZ : z∉Z := fun h => hzW (Finset.mem_insert_of_mem h)
    have hzb : z≠b := fun h => hzW (h.symm ▸ Finset.mem_insert_self _ _)
    have hza : z≠a := by
      intro h
      have hh := P.vertex.injective (h.trans P.first.symm)
      have hh' := congrArg (fun j : Fin (P.length+1) => j.val) hh
      change 1=0 at hh'
      omega
    have hzW' : z∉W' := by simp [W',hza,hzZ]
    let f := P.edge i
    have hf : G.Joins f a z := by
      have h := P.adjacent i
      have hi : i.castSucc=0 := Fin.ext rfl
      rwa [hi,P.first] at h
    have hfY : f∉Y := by
      intro h
      by_cases hfAB : G.Joins f a b
      · have hv := hf.incident_right
        rcases hfAB with hh | hh <;> rw [Graph.Incident,hh] at hv
        · exact hv.elim (fun h => hza h.symm) (fun h => hzb h.symm)
        · exact hv.elim (fun h => hzb h.symm) (fun h => hza h.symm)
      · have hP' : ∀ i, P.vertex i∉Z := fun j h => hP j (Finset.mem_insert_of_mem h)
        exact avoids₀ P hP' ((P.mem_edges f).mpr ⟨i,rfl⟩) ((mY f).mpr ⟨h,hfAB⟩)
    rcases hc W' (by omega) z b hzW' hbW' with hzb' | ⟨Q,hQ⟩
    · exact False.elim (hzb hzb'.1)
    have hQa : ∀ i, Q.vertex i≠a :=
      fun j hh => hQ j (hh.symm ▸ Finset.mem_insert_self _ _)
    have hQZ : ∀ i, Q.vertex i∉Z := fun j h => hQ j (Finset.mem_insert_of_mem h)
    have hQY {g : E} (hg : g∈Q.edges) : g∉Y := by
      intro hy
      by_cases hAB : G.Joins g a b
      · obtain ⟨j,hj⟩ := Q.incident_vertex hg hAB.incident_left
        exact hQa j hj
      · exact avoids₀ Q hQZ hg ((mY g).mpr ⟨hy,hAB⟩)
    let R := prepend G Q hf hQa
    refine ⟨R,?_,Finset.disjoint_left.mpr ?_⟩
    · intro j hj
      rcases prepend_vertex_cases G Q hf hQa j with h | ⟨i,h⟩
      · exact ha (h ▸ hj)
      · exact hQZ i (hXZ (h ▸ hj))
    · intro g hg hgY
      obtain ⟨j,hj⟩ := (R.mem_edges g).mp hg
      rcases prepend_edge_cases G Q hf hQa j with h | ⟨i,h⟩
      · exact hfY (h ▸ hj ▸ hgY)
      · exact hQY ((Q.mem_edges g).mpr ⟨i,h.symm.trans hj⟩) hgY
  · have hY₀ : Y₀.card≤Y.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hZ₂ : Z.card<3 := by omega
    rcases hc Z hZ₂ a b habZ.1 habZ.2 with hh | ⟨P,hP⟩
    · exact False.elim (hab hh.1)
    refine ⟨P,fun i hi => hP i (hXZ hi),Finset.disjoint_left.mpr ?_⟩
    intro e hp hY
    have heAB : ¬G.Joins e a b := fun h => he ⟨e,hY,h⟩
    exact avoids₀ P hP hp ((mY e).mpr ⟨hY,heAB⟩)

#print axioms prepend
#print axioms mixed_deletion_path

end Kuratowski.UnitRouting.Stage
