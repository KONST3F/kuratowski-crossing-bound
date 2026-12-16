import Kuratowski.OpenEar
import PathConcatenate

/-! Ears extracted from native graph deletion connectivity and a first-contact pair.
This file uses no disjoint-path or max-flow black box. -/
namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {s t : V} (P : G.Path s t)

def segment (a b : Fin (P.length+1)) (h : a < b) : G.Path (P.vertex a) (P.vertex b) where
  length := Ramp.segLength P a b
  positive := Nat.sub_pos_of_lt h
  vertex := ⟨fun i => P.vertex (Ramp.segV P a b i), fun i j he => by
    have hh := congrArg Fin.val (P.vertex.injective he)
    exact Fin.ext (Nat.add_left_cancel hh)⟩
  edge := ⟨fun i => P.edge (Ramp.segE P a b i), fun i j he => by
    have hh := congrArg Fin.val (P.edge.injective he)
    exact Fin.ext (Nat.add_left_cancel hh)⟩
  first := congrArg P.vertex (Ramp.segFirst P a b)
  last := congrArg P.vertex (Ramp.segLast P a b h.le)
  adjacent := Ramp.segStep P a b

theorem segment_vertex (a b : Fin (P.length+1)) (h : a < b)
    (i : Fin ((P.segment a b h).length+1)) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ P.vertex j = (P.segment a b h).vertex i := by
  refine ⟨Ramp.segV P a b i, ?_, ?_, rfl⟩
  · change a.val ≤ a.val+i.val
    omega
  · change a.val+i.val ≤ b.val
    have hi := i.isLt
    change i.val < b.val-a.val+1 at hi
    have hab : a.val < b.val := h
    omega

def adjust {a b : V} (ha : s=a) (hb : t=b) : G.Path a b := ha ▸ hb ▸ P
@[simp] theorem adjust_edges {a b : V} (ha : s=a) (hb : t=b) :
    (P.adjust ha hb).edges = P.edges := by subst a; subst b; rfl

theorem adjust_vertex {a b : V} (ha : s=a) (hb : t=b)
    (i : Fin ((P.adjust ha hb).length+1)) :
    ∃ j, P.vertex j = (P.adjust ha hb).vertex i := by subst a; subst b; exact ⟨i,rfl⟩

@[simp] theorem adjust_interior {a b : V} (ha : s=a) (hb : t=b) (w : V) :
    (P.adjust ha hb).Interior w ↔ P.Interior w := by subst a; subst b; rfl

/-- Among vertices of a path from outside S, its first contact with S is well-defined. -/
def firstHit (S : Finset V) (ht : t ∈ S) : Fin (P.length+1) :=
  ((Finset.univ : Finset (Fin (P.length+1))).filter fun i => P.vertex i ∈ S).min'
    ⟨Fin.last _, by simp [P.last,ht]⟩

theorem firstHit_mem (S : Finset V) (ht : t ∈ S) : P.vertex (P.firstHit S ht) ∈ S := by
  unfold firstHit
  exact (Finset.mem_filter.mp (Finset.min'_mem
    ((Finset.univ : Finset (Fin (P.length+1))).filter fun i => P.vertex i ∈ S)
    ⟨Fin.last _, by simp [P.last,ht]⟩)).2

theorem before_firstHit (S : Finset V) (ht : t ∈ S) {i : Fin (P.length+1)}
    (hi : i < P.firstHit S ht) : P.vertex i ∉ S := by
  intro hc
  exact (not_lt_of_ge (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))) hi

theorem firstHit_pos (S : Finset V) (ht : t ∈ S) (hs : s ∉ S) : 0 < P.firstHit S ht := by
  apply Fin.pos_iff_ne_zero.mpr
  intro h
  have hm := P.firstHit_mem S ht
  rw [h,P.first] at hm
  exact hs hm

end
end Kuratowski.Graph.Path

namespace Kuratowski.Graph.OpenEar
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} [DecidableEq V] [DecidableEq E]

/-- Native connectivity hypotheses, exactly the deletion form used by the paper. -/
structure VertexConnection (G : Graph V E) : Prop where
  hasPath : ∀ a b, a ≠ b → Nonempty (G.Path a b)
  avoiding : ∀ c a b, a ≠ b → a ≠ c → b ≠ c →
    ∃ P : G.Path a b, ∀ i, P.vertex i ≠ c

omit [DecidableEq V] [DecidableEq E] in
private theorem disjoint_edges_of_onlyJoin (hG : G.Loopless) {a b c : V}
    (P : G.Path a b) (Q : G.Path b c)
    (hm : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b) :
    Disjoint P.edges Q.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi⟩ := P.incident_vertex he (Or.inl rfl)
  obtain ⟨j,hj⟩ := Q.incident_vertex hf (Or.inl rfl)
  obtain ⟨k,hk⟩ := P.incident_vertex he (Or.inr rfl)
  obtain ⟨l,hl⟩ := Q.incident_vertex hf (Or.inr rfl)
  exact hG e ((hi.symm.trans (hm i j (hi.trans hj.symm))).trans
    (hk.symm.trans (hm k l (hk.trans hl.symm))).symm)

theorem ear_of_outside (G : Graph V E) (hG : G.Loopless) (conn : VertexConnection G)
    (S : Finset V) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    {x : V} (hx : x ∉ S) (f : E) (hf₁ : (G.ends f).1 ∈ S) (hf₂ : (G.ends f).2 ∈ S) :
    ∃ (a b : V) (P : G.Path a b), a ∈ S ∧ b ∈ S ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S) ∧
      f ∉ P.edges ∧ ∃ x ∉ S, P.Interior x := by
  obtain ⟨P₀⟩ := conn.hasPath x s (fun h => hx (h ▸ hs))
  let pEnd := P₀.firstHit S hs
  let a := P₀.vertex pEnd
  have ha : a ∈ S := P₀.firstHit_mem S hs
  obtain ⟨t₀,ht₀,ht₀a⟩ : ∃ b ∈ S, b ≠ a := by
    by_cases h : s = a
    · exact ⟨t,ht,fun h' => hst (h.trans h'.symm)⟩
    · exact ⟨s,hs,h⟩
  obtain ⟨Q₀,hQ₀⟩ := conn.avoiding a x t₀ (fun h => hx (h ▸ ht₀))
    (fun h => hx (h ▸ ha)) ht₀a
  let qEnd := Q₀.firstHit S ht₀
  let b := Q₀.vertex qEnd
  have hb : b ∈ S := Q₀.firstHit_mem S ht₀
  let meets (i : Fin (P₀.length+1)) := i ≤ pEnd ∧
    ∃ j, j ≤ qEnd ∧ P₀.vertex i = Q₀.vertex j
  let contacts := (Finset.univ : Finset (Fin (P₀.length+1))).filter meets
  have hc : contacts.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.zero_le _,0,Fin.zero_le _,?_⟩⟩
    rw [P₀.first,Q₀.first]
  let i := contacts.max' hc
  obtain ⟨hi, j, hj, hjoin⟩ : meets i := (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
  have hi' : i < pEnd := hi.lt_of_ne (fun h => hQ₀ j (hjoin.symm.trans (congrArg P₀.vertex h)))
  have hmid : P₀.vertex i ∉ S := P₀.before_firstHit S hs hi'
  have hj' : j < qEnd := hj.lt_of_ne (fun h => hmid (hjoin ▸ (h ▸ hb)))
  let P := P₀.segment i pEnd hi'
  let Q := Q₀.segment j qEnd hj'
  let T := P.reverse
  let U := Q.adjust hjoin.symm rfl
  have Pactive (k) (hk : P.vertex k ∈ S) : P.vertex k = a := by
    obtain ⟨k',_,hbound,he⟩ := P₀.segment_vertex i pEnd hi' k
    have hn : ¬ k' < pEnd := fun h => P₀.before_firstHit S hs h (he ▸ hk)
    have h' : k' = pEnd := le_antisymm hbound (le_of_not_gt hn)
    exact he.symm.trans (congrArg P₀.vertex h')
  have Qactive (l) (hl : Q.vertex l ∈ S) : Q.vertex l = b := by
    obtain ⟨l',_,hbound,he⟩ := Q₀.segment_vertex j qEnd hj' l
    have hn : ¬ l' < qEnd := fun h => Q₀.before_firstHit S ht₀ h (he ▸ hl)
    have h' : l' = qEnd := le_antisymm hbound (le_of_not_gt hn)
    exact he.symm.trans (congrArg Q₀.vertex h')
  have hmeet (k l) (he : T.vertex k = U.vertex l) : T.vertex k = P₀.vertex i := by
    obtain ⟨l₁,hl₁⟩ := Q.adjust_vertex hjoin.symm rfl l
    obtain ⟨l',_,hl',hL⟩ := Q₀.segment_vertex j qEnd hj' l₁
    obtain ⟨k',hk',hkbound,hK⟩ := P₀.segment_vertex i pEnd hi' k.rev
    have hKt : P₀.vertex k' = T.vertex k := hK
    have hkcontact : k' ∈ contacts := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hkbound,l',hl',hKt.trans (he.trans (hL.trans hl₁).symm)⟩
    have hki : k' = i := le_antisymm (Finset.le_max' _ _ hkcontact) hk'
    exact hKt.symm.trans (congrArg P₀.vertex hki)
  have hjoint : T.OnlyJoin U := by
    intro k l he
    have h := hmeet k l he
    exact ⟨T.vertex.injective (h.trans T.last.symm),
      U.vertex.injective ((he.symm.trans h).trans U.first.symm)⟩
  have hdis : Disjoint T.edges U.edges := disjoint_edges_of_onlyJoin hG T U hmeet
  let R := T.appendDisjoint U hjoint hdis
  have Tactive (k) (hk : T.vertex k ∈ S) : T.vertex k = a := Pactive k.rev hk
  have Uactive (k) (hk : U.vertex k ∈ S) : U.vertex k = b := by
    obtain ⟨q,hq⟩ := Q.adjust_vertex hjoin.symm rfl k
    exact hq.symm.trans (Qactive q (hq.symm ▸ hk))
  have noT : f ∉ T.edges := by
    intro hf
    obtain ⟨k,hk⟩ := T.incident_vertex hf (Or.inl rfl)
    obtain ⟨l,hl⟩ := T.incident_vertex hf (Or.inr rfl)
    exact hG f ((hk.symm.trans (Tactive k (hk ▸ hf₁))).trans
      (hl.symm.trans (Tactive l (hl ▸ hf₂))).symm)
  have noU : f ∉ U.edges := by
    intro hf
    obtain ⟨k,hk⟩ := U.incident_vertex hf (Or.inl rfl)
    obtain ⟨l,hl⟩ := U.incident_vertex hf (Or.inr rfl)
    exact hG f ((hk.symm.trans (Uactive k (hk ▸ hf₁))).trans
      (hl.symm.trans (Uactive l (hl ▸ hf₂))).symm)
  refine ⟨a,b,R,ha,hb,?_,?_,P₀.vertex i,hmid,?_⟩
  · intro l hl hl' hmem
    rcases (T.appendDisjoint_interior U hjoint hdis (R.vertex l)).mp ⟨l,hl,hl',rfl⟩ with
      hT | hM | hU
    · have hne := T.interior_ne_start hT
      obtain ⟨k,_,_,hk⟩ := hT
      exact hne (hk.symm.trans (Tactive k (hk ▸ hmem)))
    · exact hmid (hM ▸ hmem)
    · have hne := U.interior_ne_end hU
      obtain ⟨k,_,_,hk⟩ := hU
      exact hne (hk.symm.trans (Uactive k (hk ▸ hmem)))
  · rw [Path.appendDisjoint_edges]
    simp [noT,noU]
  · exact (T.appendDisjoint_interior U hjoint hdis _).mpr (Or.inr (Or.inl rfl))

theorem Cover.contains_ends {S : Finset V} {s t : V} {f : E}
    (C : Cover (G := G) s t f S) : s ∈ S ∧ t ∈ S := by
  induction C with
  | initial P hf =>
      exact ⟨(mem_vertices P _).mpr ⟨0,P.first⟩,
        (mem_vertices P _).mpr ⟨Fin.last _,P.last⟩⟩
  | add C P ha hb fresh avoid ih =>
      exact ⟨Finset.mem_union_left _ ih.1, Finset.mem_union_left _ ih.2⟩

theorem cover_of_vertexConnection [Fintype V] (f : E) (hG : G.Loopless) (conn : VertexConnection G)
    (P : G.Path (G.ends f).1 (G.ends f).2) (hf : f ∉ P.edges) :
    Nonempty (Cover (G := G) (G.ends f).1 (G.ends f).2 f Finset.univ) := by
  let choices := (Finset.univ : Finset (Finset V)).filter
    (fun S => Nonempty (Cover (G := G) (G.ends f).1 (G.ends f).2 f S))
  have hi : choices.Nonempty := by
    refine ⟨vertices P,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact ⟨.initial P hf⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image choices Finset.card hi
  obtain ⟨C⟩ := (Finset.mem_filter.mp hS).2
  by_cases h : S = Finset.univ
  · exact h ▸ ⟨C⟩
  · have hx : ∃ x, x ∉ S := by
      by_contra! hAll
      exact h (Finset.eq_univ_of_forall hAll)
    obtain ⟨x,hx⟩ := hx
    obtain ⟨a,b,Q,ha,hb,hfresh,hQ,z,hz,hint⟩ :=
      ear_of_outside G hG conn S C.contains_ends.1 C.contains_ends.2 (hG f) hx f
        C.contains_ends.1 C.contains_ends.2
    let T := S ∪ vertices Q
    have hc : T ∈ choices := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨.add C Q ha hb hfresh hQ⟩⟩
    have hlt : S ⊂ T := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_union_left,?_⟩
      intro he
      apply hz
      obtain ⟨i,_,_,hi⟩ := hint
      have hm : z ∈ T := Finset.mem_union_right _ ((mem_vertices Q _).mpr ⟨i,hi⟩)
      exact he.symm ▸ hm
    exact False.elim ((not_lt_of_ge (hmax T hc)) (Finset.card_lt_card hlt))

/-- The fixed-edge spanning lemma in the native 2-connected-path formulation.
The explicit alternate path condition excludes a bridge and handles the order-two
multigraph case without imposing any simplicity assumption. -/
theorem cycles_of_vertexConnection [Fintype V] [Fintype E] (f : E) (hG : G.Loopless)
    (conn : VertexConnection G)
    (P : G.Path (G.ends f).1 (G.ends f).2) (hf : f ∉ P.edges) :
    BinaryCycles.fixedEdgeCycles G f = BinaryCycles.cycle G := by
  obtain ⟨C⟩ := cover_of_vertexConnection f hG conn P hf
  exact cycles_of_cover f hG C

/-- If there is a third vertex, the alternate root path can itself be extracted as
an ear from the two endpoints of the fixed edge. -/
theorem root_alternate_of_third (f : E) (hG : G.Loopless) (conn : VertexConnection G)
    (x : V) (hx₁ : x ≠ (G.ends f).1) (hx₂ : x ≠ (G.ends f).2) :
    ∃ P : G.Path (G.ends f).1 (G.ends f).2, f ∉ P.edges := by
  let s := (G.ends f).1
  let t := (G.ends f).2
  let S : Finset V := {s,t}
  have hs : s ∈ S := by simp [S]
  have ht : t ∈ S := by simp [S]
  have hx : x ∉ S := by simp [S,s,t,hx₁,hx₂]
  obtain ⟨a,b,P,ha,hb,_,hP,_⟩ := ear_of_outside G hG conn S hs ht (hG f) hx f hs ht
  change a ∈ {s,t} at ha
  change b ∈ {s,t} at hb
  rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp hb with k | k
  · exact False.elim (P.endpoints_ne (h.trans k.symm))
  · have k' := Finset.mem_singleton.mp k
    exact ⟨P.adjust h k',by simpa using hP⟩
  · have h' := Finset.mem_singleton.mp h
    exact ⟨P.reverse.adjust k h',by simpa using hP⟩
  · exact False.elim (P.endpoints_ne ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp k).symm))

theorem cycles_of_vertexConnection_third [Fintype V] [Fintype E] (f : E)
    (hG : G.Loopless) (conn : VertexConnection G)
    (x : V) (hx₁ : x ≠ (G.ends f).1) (hx₂ : x ≠ (G.ends f).2) :
    BinaryCycles.fixedEdgeCycles G f = BinaryCycles.cycle G := by
  obtain ⟨P,hP⟩ := root_alternate_of_third f hG conn x hx₁ hx₂
  exact cycles_of_vertexConnection f hG conn P hP

end
end Kuratowski.Graph.OpenEar
