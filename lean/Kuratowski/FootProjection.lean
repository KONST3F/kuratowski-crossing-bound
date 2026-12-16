import Kuratowski.InternalFixedCycles
namespace Kuratowski.BinaryCycles
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {I : Type u} {C : Type v} {U : Type w}

def bothDifferent (label : I → C) (entry : I → U) (x y : I) : Prop :=
  label x ≠ label y ∧ entry x ≠ entry y

/-- The order-independent equivalence closure of unequal labels AND unequal entries
is one class if there are no isolates and at least three occurring labels. -/
theorem bothDifferent_forces_pairs
    (label : I → C) (entry : I → U)
    (Q : I → I → Prop) (qRefl : ∀ i,Q i i)
    (qSymm : ∀ {i j},Q i j → Q j i)
    (qTrans : ∀ {i j k},Q i j → Q j k → Q i k)
    (qAdj : ∀ i j,bothDifferent label entry i j → Q i j)
    (neighbors : ∀ i, ∃ j,bothDifferent label entry i j)
    (three : ∀ c d, ∃ i,label i ≠ c ∧ label i ≠ d) :
    ∀ x y, Q x y := by
  intro x y
  by_contra hn
  obtain ⟨x',hx'⟩ := neighbors x
  obtain ⟨y',hy'⟩ := neighbors y
  have hxq := qAdj _ _ hx'
  have hyq := qAdj _ _ hy'
  have no (a b : I) (ha : Q x a) (hb : Q y b) :
      label a = label b ∨ entry a = entry b := by
    by_contra hh
    exact hn (qTrans ha (qTrans (qAdj _ _ ⟨fun h => hh (Or.inl h),fun h => hh (Or.inr h)⟩)
      (qSymm hb)))
  have rect (b : I) (hb : Q y b) :
      (label b = label x ∧ entry b = entry x') ∨ (label b = label x' ∧ entry b = entry x) := by
    rcases no x b (qRefl _) hb with he|he <;> rcases no x' b hxq hb with he'|he'
    · exact (hx'.1 (he.trans he'.symm)).elim
    · exact Or.inl ⟨he.symm,he'.symm⟩
    · exact Or.inr ⟨he'.symm,he.symm⟩
    · exact (hx'.2 (he.trans he'.symm)).elim
  obtain ⟨z,hzc,hzd⟩ := three (label x) (label x')
  have hzq : Q x z := by
    by_cases hz : entry x = entry z
    · exact qTrans hxq (qAdj _ _ ⟨Ne.symm hzd,fun he => hx'.2 (hz.trans he.symm)⟩)
    · exact qAdj _ _ ⟨Ne.symm hzc,hz⟩
  rcases rect y (qRefl _) with hy|hy <;> rcases rect y' hyq with hy'₁|hy'₁
  · exact (hy'.1 (hy.1.trans hy'₁.1.symm)).elim
  · have h₁ := (no z y hzq (qRefl _)).resolve_left (fun h => hzc (h.trans hy.1))
    have h₂ := (no z y' hzq hyq).resolve_left (fun h => hzd (h.trans hy'₁.1))
    exact hy'.2 (h₁.symm.trans h₂)
  · have h₁ := (no z y hzq (qRefl _)).resolve_left (fun h => hzd (h.trans hy.1))
    have h₂ := (no z y' hzq hyq).resolve_left (fun h => hzc (h.trans hy'₁.1))
    exact hy'.2 (h₁.symm.trans h₂)
  · exact (hy'.1 (hy.1.trans hy'₁.1.symm)).elim

/-- In binary edge coordinates, a connected available-pair relation supplies every
even vector as a finite combination of pair incidences. -/
theorem even_mem_of_all_pairs [Fintype I] [DecidableEq I] (M : Submodule F₂ (I → F₂))
    (base : I) (hp : ∀ i j, atom i + atom j ∈ M)
    (x : I → F₂) (hx : ∑ i, x i = 0) : x∈M := by
  have hs : ∑ i, x i • (atom i + atom base) ∈ M :=
    M.sum_mem (fun i _ => M.smul_mem _ (hp i base))
  have he : (∑ i, x i • (atom i + atom base)) = x := by
    simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hx,zero_smul,add_zero]
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [Pi.smul_apply,atom]
    · intro i _ hi
      simp [Pi.smul_apply,atom,Ne.symm hi]
    · simp
  rwa [he] at hs

theorem even_mem_of_different_pairs [Fintype I] [DecidableEq I] (M : Submodule F₂ (I → F₂))
    (base : I) (label : I → C) (entry : I → U)
    (h : ∀ i j,bothDifferent label entry i j → atom i + atom j ∈ M)
    (hn : ∀ i, ∃ j,bothDifferent label entry i j)
    (ht : ∀ c d, ∃ i,label i ≠ c ∧ label i ≠ d)
    (x : I → F₂) (hx : ∑ i, x i = 0) : x∈M := by
  apply even_mem_of_all_pairs M base _ x hx
  apply bothDifferent_forces_pairs label entry (fun i j => atom i+atom j∈M) _ _ _ h hn ht
  · intro i
    rw [TripodRank.add_self_char_two]
    exact M.zero_mem
  · intro i j hij
    rwa [add_comm]
  · intro i j k hij hjk
    have hh := M.add_mem hij hjk
    rw [show (atom i + atom j) + (atom j + atom k) = (atom i + atom k) + (atom j + atom j) by
      ac_rfl,TripodRank.add_self_char_two,add_zero] at hh
    exact hh

end
end Kuratowski.BinaryCycles

namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

def footCoordinates : ((E ⊕ F) → F₂) →ₗ[F₂] (F → F₂) where
  toFun x l := x (.inr l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder C] in
theorem merged_boundary_root [DecidableEq U] [Fintype E] [Fintype F] (x : (E ⊕ F) → F₂) :
    boundary (merged D) x none = ∑ l, footCoordinates x l := by
  change (∑ e, x e • edgeDir (merged D) e) none = _
  rw [Finset.sum_apply,Fintype.sum_sum_type]
  simp [Pi.smul_apply,edgeDir,atom,merged,footCoordinates]

omit [LinearOrder C] in
theorem merged_boundary_inside_zeroFeet [DecidableEq U] [Fintype E] [Fintype F]
    (x : (E ⊕ F) → F₂) (hx : footCoordinates x = 0) (u : U) :
    boundary (merged D) x (some u) = boundary D.inside (x ∘ Sum.inl) u := by
  change (∑ e, x e • edgeDir (merged D) e) (some u) =
    (∑ e, (x ∘ Sum.inl) e • edgeDir D.inside e) u
  rw [Finset.sum_apply,Finset.sum_apply,Fintype.sum_sum_type]
  have h (l : F) : x (.inr l) = 0 := congrFun hx l
  simp only [Pi.smul_apply,h,zero_smul,Finset.sum_const_zero,add_zero,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [edgeDir,atom,merged,Pi.single_apply]

omit [LinearOrder C] in
theorem merged_cycle_zeroFeet [DecidableEq U] [Fintype E] [Fintype F]
    (x : (E ⊕ F) → F₂) (hx : x∈cycle (merged D)) (hz : footCoordinates x = 0) :
    x∈(cycle D.inside).map (internalCoordinates (F:=F)) := by
  refine ⟨x ∘ Sum.inl,?_,?_⟩
  · change boundary D.inside (x ∘ Sum.inl) = 0
    funext u
    rw [← merged_boundary_inside_zeroFeet D x hz u]
    exact congrFun (show boundary (merged D) x = 0 from hx) (.some u)
  · funext i
    cases i with
    | inl e => rfl
    | inr l => exact (congrFun hz l).symm

/-- Exact ambient completion once actual native paths supply the paired foot
projections and all internal cycles. No dimension-count substitution is used. -/
theorem c3_1_span_of_projection [DecidableEq U] [Fintype E] [Fintype F]
    (f : E) (base : F) (entry : U → U)
    (hNeighbor : ∀ i : F, ∃ j : F,
      bothDifferent (fun l => (D.foot l).2) (fun l => entry (D.foot l).1) i j)
    (hThree : ∀ c d : C, ∃ i : F,(D.foot i).2≠c ∧ (D.foot i).2≠d)
    (hFoot : ∀ i j : F,
      bothDifferent (fun l => (D.foot l).2) (fun l => entry (D.foot l).1) i j →
        ∃ x∈InternalTrace D f, footCoordinates x = atom i + atom j)
    (hInside : (cycle D.inside).map (internalCoordinates (F:=F)) ≤
      Submodule.span F₂ (InternalTrace D f)) :
    Submodule.span F₂ (InternalTrace D f) = cycle (merged D) := by
  let M := Submodule.span F₂ (InternalTrace D f)
  have he : M ≤ cycle (merged D) := Submodule.span_le.mpr (fun _ hx => internalTrace_in_cycle D f hx)
  apply le_antisymm he
  intro x hx
  have hx' : ∑ l, footCoordinates x l = 0 :=
    (merged_boundary_root D x).symm.trans (congrFun (show boundary (merged D) x = 0 from hx) none)
  obtain ⟨y,hy,hyEq⟩ : footCoordinates x ∈ M.map footCoordinates :=
    even_mem_of_different_pairs _ base _ _ (by
      intro i j hij
      obtain ⟨y,hy,hyEq⟩ := hFoot i j hij
      exact ⟨y,Submodule.subset_span hy,hyEq⟩) hNeighbor hThree _ hx'
  have hm : x+y ∈ M := hInside (merged_cycle_zeroFeet D (x+y)
    ((cycle (merged D)).add_mem hx (he hy))
    (by rw [LinearMap.map_add,hyEq,TripodRank.add_self_char_two]))
  have hsum := M.add_mem hm hy
  rwa [add_assoc,TripodRank.add_self_char_two,add_zero] at hsum

def labelsSet [Fintype C] : Finset (U ⊕ C) :=
  Finset.univ.map Function.Embedding.inr

omit [LinearOrder C] in
@[simp] theorem label_mem_labelsSet [Fintype C] (c : C) : (.inr c : U ⊕ C)∈labelsSet :=
  Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩

omit [LinearOrder C] in
@[simp] theorem interior_not_labelsSet [Fintype C] (u : U) : (.inl u : U ⊕ C)∉labelsSet := by
  simp [labelsSet]

theorem some_surviving_label [Fintype C] (hC : 3 ≤ Fintype.card C)
    (X : Finset (U ⊕ C)) (hX : X.card≤2) : ∃ c : C, (.inr c : U ⊕ C)∉X := by
  by_contra hn
  have hh : (labelsSet : Finset (U ⊕ C)) ⊆ X := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hx
    by_contra h
    exact hn ⟨c,h⟩
  have hh := Finset.card_le_card hh
  simp [labelsSet] at hh
  omega

theorem clean_exit_after_deleting [Fintype C]
    (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (X : Finset (U ⊕ C)) (hX : X.card≤2) (u : U) (hu : (.inl u : U ⊕ C)∉X) :
    ∃ (l : F) (Q : (full D).Path (.inl u) (.inr (D.foot l).2)),
      (∀ i, Q.vertex i∉X) ∧ (∀ x,Q.Interior x → ∃ v, x=.inl v) ∧
        (.inr (.inl l) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
  obtain ⟨c,hc⟩ := some_surviving_label hC X hX
  obtain ⟨P,hP⟩ := conn.avoiding X hX (.inl u) (.inr c) (by simp) hu hc
  let L : Finset (U ⊕ C) := labelsSet
  have hcL : (.inr c : U ⊕ C)∈L := label_mem_labelsSet c
  have huL : (.inl u : U ⊕ C)∉L := interior_not_labelsSet u
  let k := P.firstHit L hcL
  have hk : 0 < k := P.firstHit_pos L hcL huL
  have hk' : 0 < k.val := hk
  let a : Fin P.length := ⟨k.val-1,by omega⟩
  have ha : a.succ=k := Fin.ext (by change k.val-1+1=k.val; omega)
  have ha' : a.castSucc < k := by change k.val-1<k.val; omega
  have hprev := P.before_firstHit L hcL ha'
  have hend := P.firstHit_mem L hcL
  change P.vertex k∈L at hend
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hend
  have hb' : (.inr b : U ⊕ C)=P.vertex k := hb
  obtain ⟨v,hv⟩ : ∃ v : U, P.vertex a.castSucc=.inl v := by
    cases he : P.vertex a.castSucc with
    | inl v => exact ⟨v,rfl⟩
    | inr d => exact (hprev (he.symm ▸ label_mem_labelsSet d)).elim
  have hh := P.adjacent a
  rw [ha,hv,← hb'] at hh
  obtain ⟨l,hl,hbl⟩ : ∃ l : F, P.edge a=.inr (.inl l) ∧ b=(D.foot l).2 := by
    cases H : P.edge a with
    | inl e =>
      rw [H] at hh
      rcases hh with hh|hh
      · have : (.inl (D.inside.ends e).2 : U ⊕ C)=.inr b := congrArg Prod.snd hh
        contradiction
      · have : (.inl (D.inside.ends e).1 : U ⊕ C)=.inr b := congrArg Prod.fst hh
        contradiction
    | inr j =>
      cases j with
      | inl l =>
        rw [H] at hh
        rcases hh with hh|hh
        · exact ⟨l,rfl,(Sum.inr.inj (congrArg Prod.snd hh)).symm⟩
        · have : (.inl (D.foot l).1 : U ⊕ C)=.inr b := congrArg Prod.fst hh
          contradiction
      | inr j =>
        rw [H] at hh
        rcases hh with hh|hh
        · have : (.inr j.val.1 : U ⊕ C)=.inl v := congrArg Prod.fst hh
          contradiction
        · have : (.inr j.val.2 : U ⊕ C)=.inl v := congrArg Prod.snd hh
          contradiction
  let Q₀ := P.segment 0 k hk
  let Q := Q₀.adjust P.first (hb'.symm.trans (congrArg Sum.inr hbl))
  have hEq : Q.edges=Q₀.edges := Graph.Path.adjust_edges _ _ _
  refine ⟨l,Q,?_,?_,?_⟩
  · intro j
    exact Graph.Path.good_adjust Q₀ _ _ (fun x => x∉X)
      (P.good_segment 0 k hk (fun x => x∉X) hP) j
  · intro x hx
    have hh := (Graph.Path.adjust_interior _ _ _ _).mp hx
    obtain ⟨i,_,hi,he⟩ := hh
    have H := P.segment_vertex 0 k hk i
    obtain ⟨j,_,hj,hj'⟩ := H
    change P.vertex j = Q₀.vertex i at hj'
    have hjk : j < k := by
      by_contra hn
      have hh : j=k := le_antisymm hj (le_of_not_gt hn)
      apply hi
      apply Q₀.vertex.injective
      exact hj'.symm.trans ((congrArg P.vertex hh).trans Q₀.last.symm)
    have hnot := P.before_firstHit L hcL hjk
    cases h : x with
    | inl v => exact ⟨v,rfl⟩
    | inr c =>
      have hh : P.vertex j = .inr c := (hj'.trans he).trans h
      exact (hnot (hh.symm ▸ (label_mem_labelsSet c : (.inr c : U ⊕ C)∈L))).elim
  · rw [hEq]
    apply (Q₀.mem_edges _).mpr
    let j : Fin Q₀.length := ⟨a.val,by change k.val-1<k.val-0; omega⟩
    refine ⟨j,?_⟩
    change P.edge (Graph.Ramp.segE P 0 k j) = _
    have he : Graph.Ramp.segE P 0 k j=a := Fin.ext (by change 0+a.val=a.val; simp)
    rwa [he]

theorem three_labels_used [Fintype C] (conn : FullConnection D)
    (hC : 3 ≤ Fintype.card C) (u : U) (c d : C) :
    ∃ i : F, (D.foot i).2≠c ∧ (D.foot i).2≠d := by
  let X : Finset (U ⊕ C) := {.inr c,.inr d}
  have hx : X.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hU : (.inl u : U ⊕ C)∉X := by simp [X]
  obtain ⟨i,P,hkill,_,_⟩ := clean_exit_after_deleting D conn hC X hx u hU
  have hh := hkill (Fin.last P.length)
  rw [P.last] at hh
  exact ⟨i,by simpa [X] using hh⟩

theorem external_foot_projection (i j : F)
    (Q : (full D).Path (.inr (D.foot i).2) (.inr (D.foot j).2))
    (hQ : ∀ x,Q.Interior x → ∃ u,x=.inl u)
    (hi : (.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges)
    (hj : (.inr (.inl j) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges) :
    footCoordinates (E:=E) (indicator (realPart Q.edges)) = atom i + atom j := by
  have hn : i≠j := fun he => Q.endpoints_ne (congrArg (fun l : F => Sum.inr (D.foot l).2) he)
  funext l
  have hiff : (.inr (.inl l) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges ↔ l=i ∨ l=j := by
    constructor
    · intro he
      have hinc : (full D).Incident (.inr (.inl l)) (.inr (D.foot l).2) := Or.inr rfl
      rcases Q.visits_cases (Q.incident_vertex he hinc) with ha|ha|ha
      · have hh := Q.initial_incident_unique he hi (ha ▸ hinc) (Or.inr rfl)
        exact Or.inl (Sum.inl.inj (Sum.inr.inj hh))
      · have hh := Q.terminal_incident_unique he hj (ha ▸ hinc) (Or.inr rfl)
        exact Or.inr (Sum.inl.inj (Sum.inr.inj hh))
      · obtain ⟨u,hu⟩ := hQ _ ha
        contradiction
    · rintro (rfl|rfl)
      · exact hi
      · exact hj
  change indicator (realPart Q.edges) (.inr l) = _
  rw [realPart_indicator]
  change indicator Q.edges (.inr (.inl l)) = _
  simp only [indicator,hiff,Pi.add_apply,atom,Pi.single_apply]
  by_cases h₁ : l=i <;> by_cases h₂ : l=j
  · exact (hn (h₁.symm.trans h₂)).elim
  all_goals simp [h₁,h₂,hn,Ne.symm hn]

end
end Kuratowski.LabelContraction

#print axioms Kuratowski.BinaryCycles.bothDifferent_forces_pairs
#print axioms Kuratowski.LabelContraction.c3_1_span_of_projection
#print axioms Kuratowski.LabelContraction.clean_exit_after_deleting
#print axioms Kuratowski.LabelContraction.three_labels_used
#print axioms Kuratowski.LabelContraction.external_foot_projection

