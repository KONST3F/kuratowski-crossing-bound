import K5Local
import PathSlices

/-! Native two-exterior-path replacements in a subdivided base.

The old wires and supplied external paths are actual simple graph paths.
A replacement preserves explicit edge labels. No subdivision using the
external paths as wires is an input to the witness theorems. -/
namespace Kuratowski.TwoPartWitness
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

section Interval

variable {a b : V} (W : G.Path a b) {l r : Fin (W.length+1)} (lt : l < r)

theorem slice_edges_sub : (W.slice l r lt).edges ⊆ W.edges := by
  intro e he
  obtain ⟨i,_,_,hi⟩ := (W.mem_slice_edges lt e).mp he
  exact (W.mem_edges e).mpr ⟨i,hi⟩

theorem real_contracted_exact :
    realPart (Graph.Path.contractInterval l r lt).edges = W.edges \ (W.slice l r lt).edges := by
  ext e
  rw [mem_realPart, Graph.Path.mem_contractInterval_some, Finset.mem_sdiff]
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨(W.mem_edges e).mpr ⟨i,he⟩,?_⟩
    intro h
    obtain ⟨j,hjl,hjr,he'⟩ := (W.mem_slice_edges lt e).mp h
    have hij := congrArg Fin.val (W.edge.injective (he.trans he'.symm))
    omega
  · rintro ⟨h,hno⟩
    obtain ⟨i,he⟩ := (W.mem_edges e).mp h
    refine ⟨i,?_,he⟩
    by_cases h₁ : i.val < l.val
    · exact .inl h₁
    · by_cases h₂ : i.val < r.val
      · exact False.elim (hno ((W.mem_slice_edges lt e).mpr ⟨i,by omega,h₂,he⟩))
      · exact .inr (by omega)

/-- Old vertices strictly inside the removed interval may reappear in
the replacement. This is used in the alternating common-wire case. -/
theorem splice_interval
    (P : G.Path (W.vertex l) (W.vertex r))
    (apart : Disjoint (W.edges \ (W.slice l r lt).edges) P.edges)
    (overlap : ∀ x, P.Interior x → ∀ i : Fin (W.length+1),
      W.vertex i = x → l.val < i.val ∧ i.val < r.val) :
    ∃ R : G.Path a b,
      R.edges = (W.edges \ (W.slice l r lt).edges) ∪ P.edges ∧
      ∀ x, R.Interior x → W.Interior x ∨ P.Interior x := by
  let Z : TwoPole G :=
    { left := W.edges \ (W.slice l r lt).edges
      right := P.edges
      apart := apart
      s := W.vertex l
      t := W.vertex r
      distinct := fun eq => (ne_of_lt lt) (W.vertex.injective eq)
      common := by
        intro x hl hr
        obtain ⟨e,he,heInc⟩ := hl
        obtain ⟨f,hf,hfInc⟩ := hr
        obtain ⟨i,hi⟩ := P.incident_vertex hf hfInc
        rcases P.ends_or_interior i with h | h | h
        · rw [h,P.first] at hi
          exact .inl hi.symm
        · rw [h,P.last] at hi
          exact .inr hi.symm
        · have hx : P.Interior x := hi ▸ h
          obtain ⟨j,hj⟩ := (W.mem_edges e).mp (Finset.mem_sdiff.mp he).1
          have hno : ¬ (l.val ≤ j.val ∧ j.val < r.val) := by
            intro hh
            exact (Finset.mem_sdiff.mp he).2 ((W.mem_slice_edges lt e).mpr ⟨j,hh.1,hh.2,hj⟩)
          have he' : G.Incident (W.edge j) x := hj.symm ▸ heInc
          rcases W.incident_at he' with hJ | hJ
          · have hJ' := overlap x hx j.castSucc hJ
            change l.val < j.val ∧ j.val < r.val at hJ'
            exact False.elim (hno ⟨by omega,hJ'.2⟩)
          · have hJ' := overlap x hx j.succ hJ
            change l.val < j.val + 1 ∧ j.val + 1 < r.val at hJ'
            exact False.elim (hno ⟨by omega,by omega⟩) }
  let C := Graph.Path.contractInterval l r lt
  have hc : C.edges ⊆ augmented Z.left := by
    intro e he
    cases e with
    | none => simp [augmented]
    | some e =>
      have hh := (mem_realPart C.edges e).mpr he
      change e ∈ realPart (Graph.Path.contractInterval l r lt).edges at hh
      rw [real_contracted_exact W lt] at hh
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e,hh,rfl⟩)
  obtain ⟨R,he,hi⟩ := Z.liftPath C P hc (fun _ hx => hx)
  change R.edges = realPart (Graph.Path.contractInterval l r lt).edges ∪
    (if none ∈ (Graph.Path.contractInterval l r lt).edges then P.edges else ∅) at he
  rw [real_contracted_exact W lt, ite_eq_left (Graph.Path.contractInterval_virtual l r lt)] at he
  exact ⟨R,he,fun x hx => (hi x hx).imp (Graph.Path.contractInterval_interior l r lt x) And.right⟩

/-- An ordinary exterior path has no old wire vertices in its interior. -/
theorem splice_exterior (P : G.Path (W.vertex l) (W.vertex r))
    (apart : Disjoint W.edges P.edges)
    (outside : ∀ x, P.Interior x → ∀ i : Fin (W.length+1), W.vertex i ≠ x) :
    ∃ R : G.Path a b,
      R.edges = (W.edges \ (W.slice l r lt).edges) ∪ P.edges ∧
      ∀ x, R.Interior x → W.Interior x ∨ P.Interior x :=
  splice_interval W lt P (apart.mono Finset.sdiff_subset (fun _ h => h))
    (fun x hx i h => (outside x hx i h).elim)

end Interval

section Rebuild

variable {K : Kind} (D : Subdivision K.graph G)

def OldVertex (x : V) : Prop :=
  ∃ j : K.Edge, ∃ i : Fin ((D.wire j).length+1), (D.wire j).vertex i = x

theorem branch_old (b : K.Vertex) : OldVertex D (D.branch b) := by
  have hg := D.kuratowski_branch_degree b
  rw [Graph.degreeOn_eq] at hg
  have hp : 0 < (D.edges.filter fun e => G.Incident e (D.branch b)).card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  obtain ⟨j,hj⟩ := (D.mem_edges e).mp (Finset.mem_filter.mp he).1
  exact ⟨j,(D.wire j).incident_vertex hj (Finset.mem_filter.mp he).2⟩

/-- Assemble explicitly produced wires. Per-wire external interiors
and external edge sets must be genuinely disjoint; retained old
pieces may meet only as allowed in the original subdivision. -/
theorem rebuild
    (R : ∀ j : K.Edge, G.Path (D.branch (K.graph.ends j).1) (D.branch (K.graph.ends j).2))
    (removed added : K.Edge → Finset E) (extraInterior : K.Edge → V → Prop)
    (wireEdges : ∀ j, (R j).edges = ((D.wire j).edges \ removed j) ∪ added j)
    (wireInterior : ∀ j x, (R j).Interior x → (D.wire j).Interior x ∨ extraInterior j x)
    (noOld : ∀ j x, extraInterior j x → ¬ OldVertex D x)
    (noCommonInterior : ∀ j k, j ≠ k → ∀ x, extraInterior j x → ¬ extraInterior k x)
    (addedOutside : ∀ j, Disjoint D.edges (added j))
    (addedApart : ∀ j k, j ≠ k → Disjoint (added j) (added k)) :
    ∃ B : Subdivision K.graph G, B.branch = D.branch ∧
      B.edges \ D.edges = Finset.univ.biUnion added := by
  have incid (j : K.Edge) (e : E) (he : e ∈ (R j).edges) :
      e ∈ (D.wire j).edges ∨ e ∈ added j := by
    rw [wireEdges] at he
    exact (Finset.mem_union.mp he).imp (fun h => (Finset.mem_sdiff.mp h).1) id
  let B : Subdivision K.graph G :=
    { branch := D.branch
      wire := R
      interior_avoids_branch := by
        intro j b hx
        rcases wireInterior j _ hx with h|h
        · exact D.interior_avoids_branch j b h
        · exact noOld j _ h (branch_old D b)
      internal_disjoint := by
        intro j k njk x hJ hK
        rcases wireInterior j x hJ with h|h <;> rcases wireInterior k x hK with g|g
        · exact D.internal_disjoint j k njk x h g
        · exact noOld k x g ⟨j,h.choose,h.choose_spec.2.2⟩
        · exact noOld j x h ⟨k,g.choose,g.choose_spec.2.2⟩
        · exact noCommonInterior j k njk x h g
      edge_disjoint := by
        intro j k njk
        apply Finset.disjoint_left.mpr
        intro e hJ hK
        rcases incid j e hJ with h|h <;> rcases incid k e hK with g|g
        · exact Finset.disjoint_left.mp (D.edge_disjoint j k njk) h g
        · exact Finset.disjoint_left.mp (addedOutside k) ((D.mem_edges _).mpr ⟨j,h⟩) g
        · exact Finset.disjoint_left.mp (addedOutside j) ((D.mem_edges _).mpr ⟨k,g⟩) h
        · exact Finset.disjoint_left.mp (addedApart j k njk) h g }
  refine ⟨B,rfl,?_⟩
  ext e
  rw [Finset.mem_sdiff,Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (B.mem_edges e).mp h.1
    refine ⟨j,Finset.mem_univ _,?_⟩
    exact (incid j e hj).resolve_left (fun hm => h.2 ((D.mem_edges _).mpr ⟨j,hm⟩))
  · rintro ⟨j,_,hj⟩
    refine ⟨(B.mem_edges e).mpr ⟨j,?_⟩,fun h => Finset.disjoint_left.mp (addedOutside j) h hj⟩
    change e ∈ (R j).edges
    rw [wireEdges]
    exact Finset.mem_union_right _ hj


end Rebuild

section DistinctCarriers

variable {K : Kind} (D : Subdivision K.graph G)
variable {j k : K.Edge}

def afterTwo
    (first : G.Path (D.branch (K.graph.ends j).1) (D.branch (K.graph.ends j).2))
    (second : G.Path (D.branch (K.graph.ends k).1) (D.branch (K.graph.ends k).2))
    (i : K.Edge) : G.Path (D.branch (K.graph.ends i).1) (D.branch (K.graph.ends i).2) :=
  if h : i = j then h.symm ▸ first else
  if h : i = k then h.symm ▸ second else D.wire i

/-- Two ordinary local substitutions on distinct carriers in one
subdivision. The paths in distinct parts retain every external edge.
The conclusion holds for either Kuratowski prototype. -/
theorem distinct_carriers_local (ne : j ≠ k)
    {l₁ r₁ : Fin ((D.wire j).length+1)} (lt₁ : l₁ < r₁)
    {l₂ r₂ : Fin ((D.wire k).length+1)} (lt₂ : l₂ < r₂)
    (P : G.Path ((D.wire j).vertex l₁) ((D.wire j).vertex r₁))
    (Q : G.Path ((D.wire k).vertex l₂) ((D.wire k).vertex r₂))
    (pOld : Disjoint D.edges P.edges) (qOld : Disjoint D.edges Q.edges)
    (pqEdges : Disjoint P.edges Q.edges)
    (pExt : ∀ x, P.Interior x → ¬ OldVertex D x)
    (qExt : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (pqInteriors : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∃ B : Subdivision K.graph G, B.branch = D.branch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges := by
  obtain ⟨U,hUE,hUI⟩ := splice_exterior (D.wire j) lt₁ P
    (pOld.mono (fun e he => (D.mem_edges e).mpr ⟨j,he⟩) (fun _ hx => hx))
    (fun x hx i eq => pExt x hx ⟨j,i,eq⟩)
  obtain ⟨W,hWE,hWI⟩ := splice_exterior (D.wire k) lt₂ Q
    (qOld.mono (fun e he => (D.mem_edges e).mpr ⟨k,he⟩) (fun _ hx => hx))
    (fun x hx i eq => qExt x hx ⟨k,i,eq⟩)
  let R := afterTwo D U W
  let removed (i : K.Edge) :=
    if i = j then ((D.wire j).slice l₁ r₁ lt₁).edges else
    if i = k then ((D.wire k).slice l₂ r₂ lt₂).edges else ∅
  let added (i : K.Edge) := if i = j then P.edges else if i = k then Q.edges else ∅
  let extI (i : K.Edge) (x : V) := (i = j ∧ P.Interior x) ∨ (i = k ∧ Q.Interior x)
  have he (i : K.Edge) : (R i).edges = ((D.wire i).edges \ removed i) ∪ added i := by
    by_cases hj : i = j
    · subst i
      simpa [R,afterTwo,removed,added] using hUE
    · by_cases hk : i = k
      · subst i
        simpa [R,afterTwo,removed,added,ne.symm] using hWE
      · simp [R,afterTwo,removed,added,hj,hk]
  have hi (i : K.Edge) (x : V) :
      (R i).Interior x → (D.wire i).Interior x ∨ extI i x := by
    by_cases hj : i = j
    · subst i
      intro hx
      have hh := hUI x (by simpa [R,afterTwo] using hx)
      exact hh.imp id (fun hp => .inl ⟨rfl,hp⟩)
    · by_cases hk : i = k
      · subst i
        intro hx
        have hh := hWI x (by simpa [R,afterTwo,ne.symm] using hx)
        exact hh.imp id (fun hq => .inr ⟨rfl,hq⟩)
      · intro hx
        exact .inl (by simpa [R,afterTwo,hj,hk] using hx)
  have hno (i : K.Edge) x (hx : extI i x) : ¬ OldVertex D x := by
    rcases hx with hp|hq
    · exact pExt x hp.2
    · exact qExt x hq.2
  have ha (i : K.Edge) (e : E) (h : e ∈ added i) :
      (i=j ∧ e∈P.edges) ∨ (i=k ∧ e∈Q.edges) := by
    by_cases hj : i=j
    · exact .inl ⟨hj,by simpa [added,hj] using h⟩
    · by_cases hk : i=k
      · change e ∈ (if i = j then P.edges else if i = k then Q.edges else ∅) at h
        rw [ite_eq_right hj, ite_eq_left hk] at h
        exact .inr ⟨hk,h⟩
      · simp [added,hj,hk] at h
  have hAdd (i : K.Edge) : Disjoint D.edges (added i) := by
    apply Finset.disjoint_left.mpr
    intro e he hx
    rcases ha i e hx with h|h
    · exact Finset.disjoint_left.mp pOld he h.2
    · exact Finset.disjoint_left.mp qOld he h.2
  have hAdd2 (i m : K.Edge) (hn : i ≠ m) : Disjoint (added i) (added m) := by
    apply Finset.disjoint_left.mpr
    intro e hi hm
    rcases ha i e hi with h|h <;> rcases ha m e hm with hh|hh
    · exact hn (h.1.trans hh.1.symm)
    · exact Finset.disjoint_left.mp pqEdges h.2 hh.2
    · exact Finset.disjoint_left.mp pqEdges hh.2 h.2
    · exact hn (h.1.trans hh.1.symm)
  have hxApart (i m : K.Edge) (hn : i ≠ m) (x : V) (hi : extI i x) : ¬ extI m x := by
    intro hm
    rcases hi with h|h <;> rcases hm with hh|hh
    · exact hn (h.1.trans hh.1.symm)
    · exact pqInteriors x h.2 hh.2
    · exact pqInteriors x hh.2 h.2
    · exact hn (h.1.trans hh.1.symm)
  obtain ⟨B,hB,hBE⟩ := rebuild D R removed added extI he hi hno hxApart hAdd hAdd2
  refine ⟨B,hB,?_⟩
  rw [hBE]
  ext e
  rw [Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨i,_,h⟩
    exact (ha i e h).imp And.right And.right
  · rintro (h|h)
    · exact ⟨j,Finset.mem_univ _,by simpa [added] using h⟩
    · refine ⟨k,Finset.mem_univ _,?_⟩
      change e ∈ (if k = j then P.edges else if k = k then Q.edges else ∅)
      rw [ite_eq_right (Ne.symm ne),ite_eq_left rfl]
      exact h


end DistinctCarriers

section Concatenate

variable {a b c : V}

theorem onlyJoin_of_separate (P : G.Path a b) (Q : G.Path b c)
    (ends : a ≠ c) (leftAvoid : ¬ P.Interior c) (rightAvoid : ¬ Q.Interior a)
    (apart : ∀ x, P.Interior x → ¬ Q.Interior x) : P.OnlyJoin Q := by
  intro i j h
  rcases P.ends_or_interior i with rfl|rfl|hi
  · rw [P.first] at h
    rcases Q.ends_or_interior j with rfl|rfl|hj
    · exact False.elim (P.endpoints_ne (h.trans Q.first))
    · exact False.elim (ends (h.trans Q.last))
    · exact False.elim (rightAvoid (h.symm ▸ hj))
  · rw [P.last] at h
    rcases Q.ends_or_interior j with rfl|rfl|hj
    · exact ⟨rfl,rfl⟩
    · exact False.elim (Q.endpoints_ne (h.trans Q.last))
    · have hJ : Q.Interior b := Eq.mp (congrArg (fun x : V => Q.Interior x) h.symm) hj
      exact False.elim (Q.interior_ne_start hJ rfl)
  · rcases Q.ends_or_interior j with rfl|rfl|hj
    · rw [Q.first] at h
      have hI : P.Interior b := Eq.mp (congrArg (fun x : V => P.Interior x) h) hi
      exact False.elim (P.interior_ne_end hI rfl)
    · rw [Q.last] at h
      exact False.elim (leftAvoid (h ▸ hi))
    · exact False.elim (apart _ hi (h.symm ▸ hj))

variable (W : G.Path a b) {l r : Fin (W.length+1)}

def Inner (W : G.Path a b) (l r : Fin (W.length+1)) (x : V) : Prop :=
  ∃ i : Fin (W.length+1), l.val < i.val ∧ i.val < r.val ∧ W.vertex i = x

theorem inner_ne_left {x : V} (hx : Inner W l r x) : x ≠ W.vertex l := by
  obtain ⟨i,hi,_,h⟩ := hx
  intro he
  exact (Nat.ne_of_lt hi) (congrArg Fin.val (W.vertex.injective (h.trans he))).symm

theorem inner_ne_right {x : V} (hx : Inner W l r x) : x ≠ W.vertex r := by
  obtain ⟨i,_,hi,h⟩ := hx
  intro he
  exact (Nat.ne_of_lt hi) (congrArg Fin.val (W.vertex.injective (h.trans he)))

theorem inner_old_interior {x : V} (hx : Inner W l r x) : W.Interior x := by
  obtain ⟨i,hi,hr,he⟩ := hx
  have hr' := r.isLt
  refine ⟨i,fun h => ?_,fun h => ?_,he⟩
  · have hh := congrArg Fin.val h
    change i.val = 0 at hh
    omega
  · have hh := congrArg Fin.val h
    change i.val = W.length at hh
    omega

/-- Concatenate two physical exterior paths by a short old internal
connector; then splice the whole composite into the containing interval.
The connector can run in either direction. -/
theorem splice_two_via_internal_path (lt : l < r) {m n : V}
    (M : G.Path m n) (P : G.Path (W.vertex l) m) (Q : G.Path n (W.vertex r))
    (mInner : Inner W l r m) (nInner : Inner W l r n)
    (mids : ∀ x, M.Interior x → Inner W l r x)
    (midEdges : M.edges ⊆ (W.slice l r lt).edges)
    (pOld : Disjoint W.edges P.edges) (qOld : Disjoint W.edges Q.edges)
    (pqEdges : Disjoint P.edges Q.edges)
    (pExt : ∀ x, P.Interior x → ∀ i : Fin (W.length+1), W.vertex i ≠ x)
    (qExt : ∀ x, Q.Interior x → ∀ i : Fin (W.length+1), W.vertex i ≠ x)
    (pqInteriors : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∃ B : G.Path a b,
      B.edges = (W.edges \ ((W.slice l r lt).edges \ M.edges)) ∪ (P.edges ∪ Q.edges) ∧
      ∀ x, B.Interior x → W.Interior x ∨ P.Interior x ∨ Q.Interior x := by
  have med : M.edges ⊆ W.edges := midEdges.trans (slice_edges_sub W lt)
  have exNoInnerP : ∀ x, P.Interior x → ¬ Inner W l r x := by
    intro x h hx
    obtain ⟨i,_,_,hp⟩ := hx
    exact pExt x h i hp
  have exNoInnerQ : ∀ x, Q.Interior x → ¬ Inner W l r x := by
    intro x h hx
    obtain ⟨i,_,_,hq⟩ := hx
    exact qExt x h i hq
  have hpM : P.OnlyJoin M :=
    onlyJoin_of_separate P M (inner_ne_left W nInner).symm
      (fun h => exNoInnerP _ h nInner)
      (fun h => inner_ne_left W (mids _ h) rfl)
      (fun x hp hm => exNoInnerP x hp (mids x hm))
  have hpME : Disjoint P.edges M.edges := pOld.symm.mono (fun _ hx => hx) med
  let U := P.appendDisjoint M hpM hpME
  have hUE : U.edges = P.edges ∪ M.edges := P.appendDisjoint_edges M hpM hpME
  have hUI (x : V) (h : U.Interior x) : P.Interior x ∨ Inner W l r x := by
    rcases (P.appendDisjoint_interior M hpM hpME x).mp h with h | h | h
    · exact .inl h
    · exact .inr (h.symm ▸ mInner)
    · exact .inr (mids x h)
  have hUQ : U.OnlyJoin Q := by
    apply onlyJoin_of_separate U Q
    · exact fun h => (ne_of_lt lt) (W.vertex.injective h)
    · intro hr
      exact (hUI _ hr).elim
        (fun h => pExt _ h r rfl) (fun h => inner_ne_right W h rfl)
    · exact fun h => qExt _ h l rfl
    · intro x hu hq
      exact (hUI x hu).elim (fun h => pqInteriors x h hq) (fun h => exNoInnerQ x hq h)
  have hUQE : Disjoint U.edges Q.edges := by
    rw [hUE]
    exact Finset.disjoint_union_left.mpr ⟨pqEdges, qOld.mono med (fun _ h => h)⟩
  let T := U.appendDisjoint Q hUQ hUQE
  have hTE : T.edges = (P.edges ∪ M.edges) ∪ Q.edges := by
    rw [show T.edges = U.edges ∪ Q.edges from U.appendDisjoint_edges Q hUQ hUQE,hUE]
  have hTI (x : V) (h : T.Interior x) : P.Interior x ∨ Q.Interior x ∨ Inner W l r x := by
    rcases (U.appendDisjoint_interior Q hUQ hUQE x).mp h with h | h | h
    · exact (hUI x h).imp id Or.inr
    · exact .inr (.inr (h.symm ▸ nInner))
    · exact .inr (.inl h)
  have dis : Disjoint (W.edges \ (W.slice l r lt).edges) T.edges := by
    rw [hTE]
    apply Finset.disjoint_union_right.mpr
    refine ⟨Finset.disjoint_union_right.mpr ⟨pOld.mono Finset.sdiff_subset (fun _ h => h),?_⟩,
      qOld.mono Finset.sdiff_subset (fun _ h => h)⟩
    exact Finset.disjoint_left.mpr fun e he hm => (Finset.mem_sdiff.mp he).2 (midEdges hm)
  have hov (x : V) (hx : T.Interior x) (i : Fin (W.length+1)) (he : W.vertex i=x) :
      l.val < i.val ∧ i.val < r.val := by
    rcases hTI x hx with h|h|h
    · exact False.elim (pExt x h i he)
    · exact False.elim (qExt x h i he)
    · obtain ⟨j,hL,hR,hj⟩ := h
      have hh := W.vertex.injective (he.trans hj.symm)
      exact hh.symm ▸ ⟨hL,hR⟩
  obtain ⟨B,hBE,hBI⟩ := splice_interval W lt T dis hov
  refine ⟨B,?_,?_⟩
  · have hset : (W.edges \ (W.slice l r lt).edges) ∪ M.edges =
        W.edges \ ((W.slice l r lt).edges \ M.edges) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have h := fun hm : e ∈ M.edges => med hm
      by_cases hM : e ∈ M.edges <;> simp_all
    rw [hBE,hTE,← hset]
    ac_rfl
  · intro x hx
    rcases hBI x hx with h|h
    · exact .inl h
    · rcases hTI x h with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl (inner_old_interior W h)


end Concatenate

section SameCarrier

variable {K : Kind} (D : Subdivision K.graph G) (j : K.Edge)
variable {l r : Fin ((D.wire j).length+1)}

theorem same_carrier_with_inner_connector (lt : l < r) {m n : V}
    (M : G.Path m n)
    (P : G.Path ((D.wire j).vertex l) m) (Q : G.Path n ((D.wire j).vertex r))
    (mInner : Inner (D.wire j) l r m) (nInner : Inner (D.wire j) l r n)
    (mids : ∀ x, M.Interior x → Inner (D.wire j) l r x)
    (midEdges : M.edges ⊆ ((D.wire j).slice l r lt).edges)
    (pOld : Disjoint D.edges P.edges) (qOld : Disjoint D.edges Q.edges)
    (pqEdges : Disjoint P.edges Q.edges)
    (pExt : ∀ x, P.Interior x → ¬ OldVertex D x)
    (qExt : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (pqInteriors : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∃ B : Subdivision K.graph G, B.branch = D.branch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges := by
  obtain ⟨W,hWE,hWI⟩ := splice_two_via_internal_path (D.wire j) lt M P Q mInner nInner mids midEdges
    (pOld.mono (fun e he => (D.mem_edges e).mpr ⟨j,he⟩) (fun _ hx => hx))
    (qOld.mono (fun e he => (D.mem_edges e).mpr ⟨j,he⟩) (fun _ hx => hx)) pqEdges
    (fun x hx i eq => pExt x hx ⟨j,i,eq⟩)
    (fun x hx i eq => qExt x hx ⟨j,i,eq⟩) pqInteriors
  let R (i : K.Edge) : G.Path (D.branch (K.graph.ends i).1) (D.branch (K.graph.ends i).2) :=
    if h : i = j then h.symm ▸ W else D.wire i
  let removed (i : K.Edge) :=
    if i = j then ((D.wire j).slice l r lt).edges \ M.edges else ∅
  let added (i : K.Edge) := if i = j then P.edges ∪ Q.edges else ∅
  let extI (i : K.Edge) (x : V) := i = j ∧ (P.Interior x ∨ Q.Interior x)
  have he (i : K.Edge) : (R i).edges = ((D.wire i).edges \ removed i) ∪ added i := by
    by_cases hj : i = j
    · subst i
      simpa [R,removed,added] using hWE
    · simp [R,removed,added,hj]
  have hi (i : K.Edge) (x : V) :
      (R i).Interior x → (D.wire i).Interior x ∨ extI i x := by
    by_cases hj : i = j
    · subst i
      intro hx
      exact (hWI x (by simpa [R] using hx)).imp id (fun h => ⟨rfl,h⟩)
    · intro hx
      exact .inl (by simpa [R,hj] using hx)
  have hno (i : K.Edge) x (hx : extI i x) : ¬ OldVertex D x :=
    hx.2.elim (pExt x) (qExt x)
  have hAdd (i : K.Edge) : Disjoint D.edges (added i) := by
    by_cases h : i = j <;> simp [added,h,pOld,qOld]
  have hAdd2 (i m : K.Edge) (hn : i ≠ m) : Disjoint (added i) (added m) := by
    by_cases h : i = j
    · subst i
      simp [added,Ne.symm hn]
    · simp [added,h]
  have hxApart (i m : K.Edge) (hn : i ≠ m) (x : V) (hi : extI i x) : ¬ extI m x :=
    fun hm => hn (hi.1.trans hm.1.symm)
  obtain ⟨B,hB,hBE⟩ := rebuild D R removed added extI he hi hno hxApart hAdd hAdd2
  refine ⟨B,hB,?_⟩
  rw [hBE]
  ext e
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,h⟩
    by_cases hJ : i = j
    · simpa [added,hJ] using h
    · simp [added,hJ] at h
  · intro h
    exact ⟨j,Finset.mem_univ _,by simpa [added] using h⟩

private theorem middle_slice_inner {m n : Fin ((D.wire j).length+1)}
    (hl : l < m) (hm : m < n) (hr : n < r) (x : V)
    (hx : ((D.wire j).slice m n hm).Interior x) :
    Inner (D.wire j) l r x := by
  obtain ⟨i,hL,hR,he⟩ := ((D.wire j).slice_interior_exact hm x).mp hx
  exact ⟨i,lt_trans hl hL,lt_trans hR hr,he⟩

private theorem middle_slice_edges {m n : Fin ((D.wire j).length+1)}
    (hl : l < m) (hm : m < n) (hr : n < r) (h : l < r) :
    ((D.wire j).slice m n hm).edges ⊆ ((D.wire j).slice l r h).edges := by
  intro e he
  obtain ⟨i,hL,hR,eq⟩ := ((D.wire j).mem_slice_edges hm e).mp he
  exact ((D.wire j).mem_slice_edges h e).mpr
    ⟨i,le_trans (le_of_lt hl) hL,lt_trans hR hr,eq⟩

/-- Two local intervals with four distinct ordered ends on the same
carrier, with both ordinary paths preserved. -/
theorem same_carrier_local_disjoint {m n : Fin ((D.wire j).length+1)}
    (hl : l < m) (hm : m < n) (hr : n < r)
    (P : G.Path ((D.wire j).vertex l) ((D.wire j).vertex m))
    (Q : G.Path ((D.wire j).vertex n) ((D.wire j).vertex r))
    (pOld : Disjoint D.edges P.edges) (qOld : Disjoint D.edges Q.edges)
    (pqEdges : Disjoint P.edges Q.edges)
    (pExt : ∀ x, P.Interior x → ¬ OldVertex D x)
    (qExt : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (pqInteriors : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∃ B : Subdivision K.graph G, B.branch = D.branch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges :=
  same_carrier_with_inner_connector D j (lt_trans hl (lt_trans hm hr))
    ((D.wire j).slice m n hm) P Q ⟨m,hl,lt_trans hm hr,rfl⟩
    ⟨n,lt_trans hl hm,hr,rfl⟩ (middle_slice_inner D j hl hm hr)
    (middle_slice_edges D j hl hm hr _) pOld qOld pqEdges pExt qExt pqInteriors

/-- Alternating ends l,m,n,r on one carrier. The actual new wire uses
P from l to n, the original middle interval in reverse, then Q from
m to r. Strict nesting is not included. -/
theorem same_carrier_local_alternating {m n : Fin ((D.wire j).length+1)}
    (hl : l < m) (hm : m < n) (hr : n < r)
    (P : G.Path ((D.wire j).vertex l) ((D.wire j).vertex n))
    (Q : G.Path ((D.wire j).vertex m) ((D.wire j).vertex r))
    (pOld : Disjoint D.edges P.edges) (qOld : Disjoint D.edges Q.edges)
    (pqEdges : Disjoint P.edges Q.edges)
    (pExt : ∀ x, P.Interior x → ¬ OldVertex D x)
    (qExt : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (pqInteriors : ∀ x, P.Interior x → ¬ Q.Interior x) :
    ∃ B : Subdivision K.graph G, B.branch = D.branch ∧
      B.edges \ D.edges = P.edges ∪ Q.edges :=
  same_carrier_with_inner_connector D j (lt_trans hl (lt_trans hm hr))
    ((D.wire j).slice m n hm).reverse P Q ⟨n,lt_trans hl hm,hr,rfl⟩
    ⟨m,hl,lt_trans hm hr,rfl⟩
    (fun x hx => middle_slice_inner D j hl hm hr x (by simpa using hx))
    (by simpa using middle_slice_edges D j hl hm hr (lt_trans hl (lt_trans hm hr)))
    pOld qOld pqEdges pExt qExt pqInteriors

end SameCarrier
end
end Kuratowski.TwoPartWitness
