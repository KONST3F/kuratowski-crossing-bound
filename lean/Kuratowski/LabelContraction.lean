import Kuratowski.EarConnectivity

/-! Terminal contraction restricted to actual path prefixes; no auxiliary clique edge can
occur before the first label, and edge identities are not conflated. -/
namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {a b c : V}

theorem good_reverse (P : G.Path a b) (good : V → Prop)
    (h : ∀ i, good (P.vertex i)) : ∀ i, good (P.reverse.vertex i) := fun i => h i.rev

theorem good_adjust (P : G.Path a b) {u v : V} (ha : a = u) (hb : b = v) (good : V → Prop)
    (h : ∀ i, good (P.vertex i)) : ∀ i, good ((P.adjust ha hb).vertex i) := by
  subst u; subst v; exact h

theorem good_segment (P : G.Path a b) (i j : Fin (P.length+1)) (hij : i < j)
    (good : V → Prop) (h : ∀ i, good (P.vertex i)) :
    ∀ k, good ((P.segment i j hij).vertex k) := fun k => h (Ramp.segV P i j k)

theorem good_all (P : G.Path a b) (good : V → Prop)
    (ha : good a) (hb : good b) (hi : ∀ x, P.Interior x → good x) :
    ∀ i, good (P.vertex i) := by
  intro i
  by_cases h : i = 0
  · rw [h,P.first]
    exact ha
  · by_cases h' : i = Fin.last P.length
    · rw [h',P.last]
      exact hb
    · exact hi _ ⟨i,h,h',rfl⟩

private theorem join_disjoint_edges (hG : G.Loopless) (P : G.Path a b) (Q : G.Path b c)
    (only : P.OnlyJoin Q) : Disjoint P.edges Q.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have common (v : V) (hv : G.Incident e v) : v = b := by
    obtain ⟨i,hi⟩ := P.incident_vertex he hv
    obtain ⟨j,hj⟩ := Q.incident_vertex hf hv
    have hc := (only i j (hi.trans hj.symm)).1
    exact hi.symm.trans ((congrArg P.vertex hc).trans P.last)
  exact hG e ((common _ (Or.inl rfl)).trans (common _ (Or.inr rfl)).symm)

/-- Join two paths to one root at their first intersection, keeping any vertex avoidance. -/
theorem between_of_common_end [DecidableEq E] (hG : G.Loopless) (P : G.Path a c) (Q : G.Path b c)
    (hne : a ≠ b) (good : V → Prop) (hP : ∀ i, good (P.vertex i)) (hQ : ∀ i, good (Q.vertex i)) :
    ∃ R : G.Path a b, ∀ i, good (R.vertex i) := by
  let meet (i : Fin (P.length+1)) := ∃ j, P.vertex i = Q.vertex j
  let meetSet := (Finset.univ : Finset (Fin (P.length+1))).filter meet
  have hM : meetSet.Nonempty := ⟨Fin.last _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Fin.last _,P.last.trans Q.last.symm⟩⟩
  let i := meetSet.min' hM
  obtain ⟨j,hij⟩ : meet i := (Finset.mem_filter.mp (Finset.min'_mem meetSet hM)).2
  by_cases hi : i = 0
  · have he : a = Q.vertex j := P.first.symm.trans ((congrArg P.vertex hi.symm).trans hij)
    have hj : 0 < j := Fin.pos_iff_ne_zero.mpr (fun h => hne (he.trans (h ▸ Q.first)))
    let R := (Q.segment 0 j hj).reverse
    exact ⟨R.adjust he.symm Q.first,good_adjust R _ _ good
      (good_reverse _ good (good_segment Q 0 j hj good hQ))⟩
  · have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
    by_cases hj : j = 0
    · let R := P.segment 0 i hi'
      have hs : P.vertex i = b := hij.trans ((congrArg Q.vertex hj).trans Q.first)
      exact ⟨R.adjust P.first hs,good_adjust R _ _ good (good_segment P 0 i hi' good hP)⟩
    · have hj' : 0 < j := Fin.pos_iff_ne_zero.mpr hj
      let S := (P.segment 0 i hi').adjust P.first rfl
      let T := (Q.segment 0 j hj').reverse.adjust hij.symm Q.first
      have hjoin : S.OnlyJoin T := by
        intro k l he
        obtain ⟨k₁,hk₁⟩ := (P.segment 0 i hi').adjust_vertex P.first rfl k
        obtain ⟨l₁,hl₁⟩ := (Q.segment 0 j hj').reverse.adjust_vertex hij.symm Q.first l
        obtain ⟨p,_,hp,hhP⟩ := P.segment_vertex 0 i hi' k₁
        obtain ⟨q,_,_,hhQ⟩ := Q.segment_vertex 0 j hj' l₁.rev
        have hQt : Q.vertex q = T.vertex l := hhQ.trans hl₁
        have hc : p ∈ meetSet := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,q,(hhP.trans hk₁).trans (he.trans hQt.symm)⟩
        have hpi : p = i := le_antisymm hp (Finset.min'_le _ _ hc)
        have hSi : S.vertex k = P.vertex i := (hhP.trans hk₁).symm.trans (congrArg P.vertex hpi)
        exact ⟨S.vertex.injective (hSi.trans S.last.symm),
          T.vertex.injective ((he.symm.trans hSi).trans T.first.symm)⟩
      have hdis : Disjoint S.edges T.edges := join_disjoint_edges hG S T hjoin
      have hS := good_adjust (P.segment 0 i hi') P.first rfl good
        (good_segment P 0 i hi' good hP)
      have hT := good_adjust (Q.segment 0 j hj').reverse hij.symm Q.first good
        (good_reverse _ good (good_segment Q 0 j hj' good hQ))
      let R := S.appendDisjoint T hjoin hdis
      refine ⟨R,R.good_all good (S.first ▸ hS 0) (T.last ▸ hT (Fin.last T.length)) ?_⟩
      intro x hx
      rcases (S.appendDisjoint_interior T hjoin hdis _).mp hx with h|h|h
      · obtain ⟨i,_,_,hi⟩ := h
        exact hi ▸ hS i
      · exact h.symm ▸ (S.last ▸ hS (Fin.last S.length))
      · obtain ⟨i,_,_,hi⟩ := h
        exact hi ▸ hT i

end
end Kuratowski.Graph.Path

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}

structure Frame (U : Type u) (C : Type v) (E : Type e) (F : Type w) where
  inside : Graph U E
  foot : F → U × C

variable [LinearOrder C] (D : Frame U C E F) (a : F)

abbrev FullEdge := E ⊕ (F ⊕ {p : C × C // p.1 < p.2})

def full : Graph (U ⊕ C) (FullEdge (C:=C) (E:=E) (F:=F)) where
  ends
  | .inl e => (.inl (D.inside.ends e).1, .inl (D.inside.ends e).2)
  | .inr (.inl l) => (.inl (D.foot l).1, .inr (D.foot l).2)
  | .inr (.inr c) => (.inr c.val.1, .inr c.val.2)

def keep : E ⊕ F → Prop
  | .inl _ => True
  | .inr l => (D.foot l).2 ≠ (D.foot a).2 ∨ l = a

abbrev Kept := {l : E ⊕ F // keep D a l}

def kept : Graph (Option U) (Kept D a) where
  ends i := match i.val with
  | .inl e => (some (D.inside.ends e).1, some (D.inside.ends e).2)
  | .inr l => (some (D.foot l).1, none)

def insideId (e : E) : Kept D a := ⟨.inl e,trivial⟩
def rootId : Kept D a := ⟨.inr a,Or.inr rfl⟩

def expandEdge (i : Kept D a) : FullEdge (C:=C) (E:=E) (F:=F) :=
  i.val.elim Sum.inl (Sum.inr ∘ Sum.inl)

def contract : U ⊕ C → Option U := Sum.elim some (fun _ => none)

theorem contract_join (i : Kept D a) {x y : U ⊕ C}
    (h : (full D).Joins (expandEdge D a i) x y) :
    (kept D a).Joins i (contract x) (contract y) := by
  have he : (kept D a).ends i =
      (contract ((full D).ends (expandEdge D a i)).1,
       contract ((full D).ends (expandEdge D a i)).2) := by
    rcases i with ⟨e,he⟩
    cases e <;> rfl
  change _ ∨ _ at h ⊢
  rcases h with h | h <;> rw [he,h] <;> simp

omit [LinearOrder C] in
theorem kept_loopless (h : D.inside.Loopless) : (kept D a).Loopless := by
  intro i
  rcases i with ⟨e,he⟩
  cases e with
  | inl e => exact fun hh => h e (Option.some.inj hh)
  | inr l => simp [kept]

def insidePath {x y : U} (P : D.inside.Path x y) : (kept D a).Path (some x) (some y) where
  length := P.length
  positive := P.positive
  vertex := ⟨fun i => some (P.vertex i),fun _ _ h => P.vertex.injective (Option.some.inj h)⟩
  edge := ⟨fun i => insideId D a (P.edge i),fun _ _ h => P.edge.injective
    (Sum.inl.inj (congrArg Subtype.val h))⟩
  first := congrArg some P.first
  last := congrArg some P.last
  adjacent := fun i => by
    change (kept D a).Joins (insideId D a (P.edge i))
      (some (P.vertex i.castSucc)) (some (P.vertex i.succ))
    have h := P.adjacent i
    rcases h with h | h
    · exact Or.inl (congrArg (Prod.map some some) h)
    · exact Or.inr (congrArg (Prod.map some some) h)

variable [DecidableEq U] [DecidableEq C]

/-- Every prefix vertex is still an interior vertex except the unique last label.
The deleted label c is absent even there. -/
def PrefixOK {u : U} {c : C} (P : (full D).Path (.inl u) (.inr c)) : Prop :=
  (∀ i, P.vertex i ≠ .inr (D.foot a).2) ∧
  (∀ i l, P.vertex i = .inr l → i = Fin.last P.length)

omit [DecidableEq U] [DecidableEq C] in
theorem prefix_edge {u : U} {c : C} (P : (full D).Path (.inl u) (.inr c))
    (hP : PrefixOK D a P) (i : Fin P.length) :
    ∃ k : Kept D a, expandEdge D a k = P.edge i := by
  have h := P.adjacent i
  cases he : P.edge i with
  | inl e => exact ⟨insideId D a e,rfl⟩
  | inr m =>
      cases m with
      | inl l =>
          have hf : (D.foot l).2 ≠ (D.foot a).2 := by
            intro eq
            rw [he,Graph.Joins] at h
            rcases h with h | h
            · exact hP.1 i.succ ((congrArg Prod.snd h).symm.trans (congrArg Sum.inr eq))
            · exact hP.1 i.castSucc ((congrArg Prod.snd h).symm.trans (congrArg Sum.inr eq))
          exact ⟨⟨.inr l,Or.inl hf⟩,rfl⟩
      | inr cl =>
          exfalso
          rw [he,Graph.Joins] at h
          have hlast : i.castSucc = Fin.last P.length ∧ i.succ = Fin.last P.length := by
            rcases h with h | h
            · exact ⟨hP.2 _ _ (congrArg Prod.fst h).symm, hP.2 _ _ (congrArg Prod.snd h).symm⟩
            · exact ⟨hP.2 _ _ (congrArg Prod.snd h).symm, hP.2 _ _ (congrArg Prod.fst h).symm⟩
          exact (ne_of_lt Fin.castSucc_lt_succ) (hlast.1.trans hlast.2.symm)

def contractPrefix {u : U} {c : C} (P : (full D).Path (.inl u) (.inr c)) (hP : PrefixOK D a P) :
    (kept D a).Path (some u) none where
  length := P.length
  positive := P.positive
  vertex := ⟨fun i => contract (P.vertex i), by
    intro i j h
    change contract (P.vertex i) = contract (P.vertex j) at h
    cases hi : P.vertex i with
    | inl x =>
        cases hj : P.vertex j with
        | inl y =>
            rw [hi,hj] at h
            exact P.vertex.injective (hi.trans ((congrArg Sum.inl (Option.some.inj h)).trans hj.symm))
        | inr b => rw [hi,hj] at h; contradiction
    | inr b =>
        cases hj : P.vertex j with
        | inl y => rw [hi,hj] at h; contradiction
        | inr d => exact (hP.2 _ _ hi).trans (hP.2 _ _ hj).symm⟩
  edge := ⟨fun i => Classical.choose (prefix_edge D a P hP i), by
    intro i j h
    apply P.edge.injective
    exact (Classical.choose_spec (prefix_edge D a P hP i)).symm.trans
      ((congrArg (expandEdge D a) h).trans (Classical.choose_spec (prefix_edge D a P hP j)))⟩
  first := congrArg contract P.first
  last := congrArg contract P.last
  adjacent := fun i => contract_join D a _ ((Classical.choose_spec (prefix_edge D a P hP i)).symm ▸
    P.adjacent i)

omit [DecidableEq U] [DecidableEq C] in
omit [DecidableEq U] [DecidableEq C] in
theorem contractPrefix_edge {u : U} {c : C} (P : (full D).Path (.inl u) (.inr c)) (hP : PrefixOK D a P)
    (i : Fin P.length) : expandEdge D a ((contractPrefix D a P hP).edge i) = P.edge i :=
  Classical.choose_spec (prefix_edge D a P hP i)

omit [LinearOrder C] [DecidableEq U] [DecidableEq C] in
omit [LinearOrder C] [DecidableEq U] [DecidableEq C] in
@[simp] theorem contract_some (x : U ⊕ C) (u : U) : contract x = some u ↔ x = .inl u := by
  cases x <;> simp [contract]

omit [DecidableEq U] [DecidableEq C] in
theorem contracted_first_hit [Fintype C] {u : U} {c : C}
    (P : (full D).Path (.inl u) (.inr c))
    (hNoC : ∀ i, P.vertex i ≠ .inr (D.foot a).2)
    (good : U ⊕ C → Prop) (hP : ∀ i, good (P.vertex i)) :
    ∃ Q : (kept D a).Path (some u) none, rootId D a ∉ Q.edges ∧
        ∀ i w, Q.vertex i = some w → good (.inl w) := by
  let labels : Finset (U ⊕ C) := Finset.univ.map Function.Embedding.inr
  have lab (v : U ⊕ C) : v ∈ labels ↔ ∃ b, v = .inr b := by
    cases v <;> simp [labels]
  have hc : (Sum.inr c : U ⊕ C) ∈ labels := (lab _).mpr ⟨c,rfl⟩
  let j := P.firstHit labels hc
  have hj : 0 < j := P.firstHit_pos _ _ (by simp [lab])
  obtain ⟨b,hb⟩ := (lab _).mp (P.firstHit_mem labels hc)
  let Raw := P.segment 0 j hj
  let T := Raw.adjust P.first hb
  have pick (i : Fin (T.length+1)) :
      ∃ k, k ≤ j ∧ P.vertex k = T.vertex i := by
    obtain ⟨l,hl⟩ := Raw.adjust_vertex P.first hb i
    obtain ⟨k,_,hk,h⟩ := P.segment_vertex 0 j hj l
    exact ⟨k,hk,h.trans hl⟩
  have hT : PrefixOK D a T := by
    constructor
    · intro i he
      obtain ⟨k,_,hk⟩ := pick i
      exact hNoC k (hk.trans he)
    · intro i l he
      obtain ⟨k,hk,hV⟩ := pick i
      have hh : ¬ k < j := fun h =>
        P.before_firstHit labels hc h ((lab _).mpr ⟨l,hV.trans he⟩)
      have hk' : k = j := le_antisymm hk (le_of_not_gt hh)
      exact T.vertex.injective (hV.symm.trans ((congrArg P.vertex hk').trans (hb.trans T.last.symm)))
  let Q := contractPrefix D a T hT
  refine ⟨Q,?_,?_⟩
  · intro hm
    obtain ⟨i,hi⟩ := (Q.mem_edges _).mp hm
    have hh := contractPrefix_edge D a T hT i
    change expandEdge D a (Q.edge i) = T.edge i at hh
    rw [hi] at hh
    have he := T.adjacent i
    rw [← hh,Graph.Joins] at he
    rcases he with he | he
    · exact hT.1 _ (congrArg Prod.snd he).symm
    · exact hT.1 _ (congrArg Prod.snd he).symm
  · intro i w hi
    have he : T.vertex i = .inl w := (contract_some _ _).mp hi
    obtain ⟨k,_,hk⟩ := pick i
    exact (hk.trans he) ▸ hP k

structure FullConnection : Prop where
  avoiding (kill : Finset (U ⊕ C)) (hkill : kill.card ≤ 2)
    (u v : U ⊕ C) (hne : u ≠ v) (hu : u ∉ kill) (hv : v ∉ kill) :
    ∃ P : (full D).Path u v, ∀ i, P.vertex i ∉ kill

/-- Deleting at most one original interior vertex and always the anchor label leaves
a path to the merged root. Non-anchor legs at the deleted label cannot be used. -/
theorem root_without [Fintype C] (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (X : Finset U) (hX : X.card ≤ 1) (u : U) (hu : u ∉ X) :
    ∃ Q : (kept D a).Path (some u) none, rootId D a ∉ Q.edges ∧
      ∀ i w, Q.vertex i = some w → w ∉ X := by
  let kill : Finset (U ⊕ C) := insert (.inr (D.foot a).2) (X.map Function.Embedding.inl)
  have hc : (.inr (D.foot a).2 : U ⊕ C) ∉ X.map Function.Embedding.inl := by simp
  have hk : kill.card ≤ 2 := by
    unfold kill
    rw [Finset.card_insert_of_notMem hc,Finset.card_map]
    omega
  have hu' : (.inl u : U ⊕ C) ∉ kill := by simp [kill,hu]
  have hb' : (.inr b : U ⊕ C) ∉ kill := by simp [kill,hb]
  obtain ⟨P,hP⟩ := conn.avoiding kill hk (.inl u) (.inr b) (by simp) hu' hb'
  have hc' (i) : P.vertex i ≠ .inr (D.foot a).2 := by
    intro he
    exact hP i (he ▸ Finset.mem_insert_self _ _)
  obtain ⟨Q,hQ,havoid⟩ := contracted_first_hit D a P hc' (fun x => x ∉ kill) hP
  refine ⟨Q,hQ,?_⟩
  intro i w hi hw
  exact havoid i w hi (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w,hw,rfl⟩))

theorem connected_retained_avoiding [Fintype C]
    (hG : D.inside.Loopless) (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (X : Finset U) (hX : X.card ≤ 1) (u v : Option U) (hne : u ≠ v)
    (hu : ∀ w, u = some w → w ∉ X) (hv : ∀ w, v = some w → w ∉ X) :
    ∃ Q : (kept D a).Path u v, ∀ i w, Q.vertex i = some w → w ∉ X := by
  cases u with
  | none =>
      cases v with
      | none => exact False.elim (hne rfl)
      | some v =>
          obtain ⟨P,_,hP⟩ := root_without D a conn b hb X hX v (hv v rfl)
          exact ⟨P.reverse,fun i w hi => hP i.rev w hi⟩
  | some u =>
      cases v with
      | none =>
          obtain ⟨P,_,hP⟩ := root_without D a conn b hb X hX u (hu u rfl)
          exact ⟨P,hP⟩
      | some v =>
          obtain ⟨P,_,hP⟩ := root_without D a conn b hb X hX u (hu u rfl)
          obtain ⟨Q,_,hQ⟩ := root_without D a conn b hb X hX v (hv v rfl)
          exact Graph.Path.between_of_common_end (kept_loopless D a hG) P Q hne
            (fun v => ∀ w, v = some w → w ∉ X) hP hQ

theorem retained_vertexConnection [Fintype C]
    (hG : D.inside.Loopless) (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (hin : ∀ x y, x ≠ y → Nonempty (D.inside.Path x y)) :
    Graph.OpenEar.VertexConnection (kept D a) where
  hasPath := fun u v hne => by
    obtain ⟨P,_⟩ := connected_retained_avoiding D a hG conn b hb ∅ (by simp) u v hne
      (by simp) (by simp)
    exact ⟨P⟩
  avoiding := fun c u v huv huc hvc => by
    cases c with
    | none =>
        cases u with
        | none => contradiction
        | some u =>
            cases v with
            | none => contradiction
            | some v =>
                obtain ⟨P⟩ := hin u v (fun h => huv (congrArg some h))
                exact ⟨insidePath D a P, fun _ => Option.some_ne_none _⟩
    | some c =>
        have hu : ∀ w, u = some w → w ∉ ({c} : Finset U) := by
          intro w hw he
          exact huc (hw.trans (congrArg some (Finset.mem_singleton.mp he)))
        have hv : ∀ w, v = some w → w ∉ ({c} : Finset U) := by
          intro w hw he
          exact hvc (hw.trans (congrArg some (Finset.mem_singleton.mp he)))
        obtain ⟨P,hP⟩ := connected_retained_avoiding D a hG conn b hb {c} (by simp) u v huv hu hv
        exact ⟨P,fun i hi => hP i c hi (Finset.mem_singleton_self _)⟩

/-- C3.2 at the graph-theoretic kept-edge level: after the other same-label feet
are deleted, cycles containing the anchor foot span its entire binary cycle space.
No appeal to a generic connectivity lemma for contractions is used. -/
theorem kept_root_cycles_span [Fintype U] [Fintype C] [DecidableEq (Kept D a)] [Fintype (Kept D a)]
    (hG : D.inside.Loopless) (conn : FullConnection D) (b : C) (hb : b ≠ (D.foot a).2)
    (hin : ∀ x y, x ≠ y → Nonempty (D.inside.Path x y)) :
    BinaryCycles.fixedEdgeCycles (kept D a) (rootId D a) = BinaryCycles.cycle (kept D a) := by
  obtain ⟨P,hP,_⟩ := root_without D a conn b hb ∅ (by simp) (D.foot a).1 (by simp)
  exact Graph.OpenEar.cycles_of_vertexConnection (rootId D a) (kept_loopless D a hG)
    (retained_vertexConnection D a hG conn b hb hin) P hP

omit [LinearOrder C] [DecidableEq U] [DecidableEq C] in
/-- A simple alternate path can use a foot only at its final edge, because z is
the final vertex and never an interior vertex. -/
theorem retained_foot_at_end (P : (kept D a).Path (some (D.foot a).1) none)
    (i : Fin P.length) (l : F) (hl : (P.edge i).val = .inr l) :
    i.succ = Fin.last P.length := by
  have hh := P.adjacent i
  change (kept D a).ends (P.edge i) = _ ∨ (kept D a).ends (P.edge i) = _ at hh
  have he : (kept D a).ends (P.edge i) = (some (D.foot l).1,none) := by simp [kept,hl]
  rw [he] at hh
  rcases hh with hh | hh
  · exact P.vertex.injective ((congrArg Prod.snd hh).symm.trans P.last.symm)
  · have hi := P.vertex.injective ((congrArg Prod.snd hh).symm.trans P.last.symm)
    exfalso
    have hu := Fin.le_last i.succ
    rw [← hi] at hu
    exact (not_lt_of_ge hu) Fin.castSucc_lt_succ

omit [LinearOrder C] [DecidableEq U] [DecidableEq C] in
theorem other_retained_foot (P : (kept D a).Path (some (D.foot a).1) none)
    (hP : rootId D a ∉ P.edges) :
    ∃ (i : Fin P.length) (l : F), (P.edge i).val = .inr l ∧
      (D.foot l).2 ≠ (D.foot a).2 ∧ i.succ = Fin.last P.length := by
  let i : Fin P.length := ⟨P.length-1, by have h := P.positive; omega⟩
  have hi : i.succ = Fin.last P.length := Fin.ext (by
    change P.length-1+1 = P.length
    have h := P.positive
    omega)
  have he := P.adjacent i
  rw [hi,P.last] at he
  cases hp : (P.edge i).val with
  | inl e =>
      change (kept D a).ends (P.edge i) = _ ∨ (kept D a).ends (P.edge i) = _ at he
      simp [kept,hp] at he
  | inr l =>
      have hr : keep D a (.inr l) := hp ▸ (P.edge i).property
      refine ⟨i,l,hp,?_,hi⟩
      rcases hr with h | h
      · exact h
      · subst l
        exact False.elim (hP ((P.mem_edges _).mpr ⟨i,Subtype.ext hp⟩))

end
end Kuratowski.LabelContraction
