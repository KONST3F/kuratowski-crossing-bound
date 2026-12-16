import Kuratowski.BlockFootRoutes

namespace Kuratowski.BinaryCycles
open scoped Classical BigOperators
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {a b : V}

def qrDifferenceRows [DecidableEq E] (Q₀ : G.Path a b) : Set (E → F₂) :=
  {z | ∃ Q : G.Path a b, z=indicator Q.edges + indicator Q₀.edges}

def removeVirtualGauge [DecidableEq E] (Q₀ : G.Path a b) :
    (Option E → F₂) →ₗ[F₂] (E → F₂) where
  toFun x := fun e => x (.some e) + x none * indicator Q₀.edges e
  map_add' x y := by funext e; simp only [Pi.add_apply,add_mul]; ac_rfl
  map_smul' c x := by funext e; simp [Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc]

theorem virtual_cycle_gauge [DecidableEq E] (Q₀ : G.Path a b) (P : (G.addVirtual a b).Path a b)
    (hP : none∉P.edges) :
    removeVirtualGauge Q₀ (indicator (insert none P.edges)) =
      indicator (P.dropVirtual hP).edges + indicator Q₀.edges := by
  funext e
  change indicator (insert none P.edges) (.some e) +
    indicator (insert none P.edges) none * indicator Q₀.edges e = _
  rw [Graph.Path.dropVirtual_edges]
  simp [indicator,mem_realPart,Pi.add_apply]

theorem native_cycle_gauge [DecidableEq E] (Q₀ : G.Path a b) (f : E)
    (P : G.Path (G.ends f).1 (G.ends f).2) :
    removeVirtualGauge Q₀ (indicator (insert (.some f) (P.addVirtualPath a b).edges)) =
      indicator (insert f P.edges) := by
  funext e
  change indicator (insert (.some f) (P.addVirtualPath a b).edges) (.some e) +
    indicator (insert (.some f) (P.addVirtualPath a b).edges) none * indicator Q₀.edges e = _
  simp only [indicator,Finset.mem_insert,Option.some.injEq,Graph.Path.addVirtualPath_edge,
    Graph.Path.addVirtualPath_noVirtual,or_false]
  simp

set_option maxHeartbeats 4000000 in
/-- Every cycle of a two-connected region lies in the span of differences of
actual a–b paths. The virtual a–b edge is removed by a linear gauge using a
single fixed reference path; it never becomes a real edge of any path. -/
theorem cycles_span_qr_differences [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (hG : G.Loopless) (hV : Graph.OpenEar.VertexConnection G)
    (Q₀ : G.Path a b) : cycle G ≤ Submodule.span F₂ (qrDifferenceRows Q₀) := by
  let H := G.addVirtual a b
  let M := Submodule.span F₂ (qrDifferenceRows Q₀)
  have hSpan : fixedEdgeCycles H (none : Option E) = cycle H := Graph.OpenEar.cycles_of_vertexConnection (G:=H) none
    (Graph.OpenEar.loopless_addVirtual hG Q₀.endpoints_ne)
    (Graph.OpenEar.vertexConnection_addVirtual hV a b) (Q₀.addVirtualPath a b)
    (Q₀.addVirtualPath_noVirtual a b)
  rw [← all_simple_cycles_span G hG]
  apply Submodule.span_le.mpr
  rintro _ ⟨f,P,hP,rfl⟩
  let PR := P.addVirtualPath a b
  have hPR : (.some f : Option E)∉PR.edges := fun h => hP ((P.addVirtualPath_edge a b f).mp h)
  let x := indicator (insert (.some f) PR.edges)
  have hx : x∈cycle H := cycle_close (G:=H) (e:=.some f) PR hPR
  have hxmap : (indicator (insert f P.edges)) ∈ (fixedEdgeCycles H (none : Option E)).map
      (removeVirtualGauge Q₀) := ⟨x,hSpan.symm ▸ hx,native_cycle_gauge Q₀ f P⟩
  have hmap : (fixedEdgeCycles H (none : Option E)).map (removeVirtualGauge Q₀) ≤ M := by
    unfold fixedEdgeCycles
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨R,hR,rfl⟩,rfl⟩
    let R' : (G.addVirtual a b).Path a b := R
    have hb : indicator (R'.dropVirtual hR).edges + indicator Q₀.edges ∈ M :=
      Submodule.subset_span ⟨R'.dropVirtual hR,rfl⟩
    exact (virtual_cycle_gauge Q₀ R' hR).symm ▸ hb
  exact hmap hxmap

end
end Kuratowski.BinaryCycles

namespace Kuratowski.Graph.GateSystem
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {A B : Finset V}
variable (K : G.GateSystem A) (L : G.GateSystem B)

/-- A different maximal block lies in one fiber of the chosen block's gate map. -/
theorem constant_other_block (hG : G.Loopless) (hA : G.VertexBlock A) (hB : G.VertexBlock B)
    (hAB : A≠B) {x y : V} (hx : x∈B) (hy : y∈B) : K.gate x=K.gate y := by
  by_cases hh : x=y
  · rw [hh]
  rcases hB.robust none x y ⟨hx,by simp⟩ ⟨hy,by simp⟩ with ⟨hz,_⟩|⟨P,hP⟩
  · exact (hh hz).elim
  · have hEdges (e : E) (he : e∈P.edges) : e∈G.outsideBlock A := by
      intro h
      obtain ⟨i,hi⟩ := (P.mem_edges e).mp he
      have hh := P.adjacent i
      rw [hi] at hh
      have hn : P.vertex i.castSucc ≠ P.vertex i.succ := by
        intro h
        have h := congrArg Fin.val (P.vertex.injective h)
        change i.val=i.val+1 at h
        omega
      have h₁ : P.vertex i.castSucc∈A := by
        rcases hh.incident_left with h'|h'
        · exact h' ▸ h.1
        · exact h' ▸ h.2
      have h₂ : P.vertex i.succ∈A := by
        rcases hh.incident_right with h'|h'
        · exact h' ▸ h.1
        · exact h' ▸ h.2
      exact hAB (G.blocks_eq_of_two_common hG hA hB hn h₁ (hP _).1 h₂ (hP _).1)
    exact K.eq_of_connect ((G.restrictEdges (G.outsideBlock A)).reached_of_path (P.restrictNative hEdges))

/-- If the A-gate of x differs from the A-gate of the whole B block, then the
B-gate of x is the B-gate of its A-gate. -/
theorem other_gate_of_off_fiber {a x : V}
    (hB : ∀ u∈B,K.gate u=a) (hx : K.gate x≠a) : L.gate x=L.gate (K.gate x) := by
  rcases K.fiber_route x with ⟨h,_⟩|⟨P,hP⟩
  · rw [← h]
  · have hEdges (e : E) (he : e∈P.edges) : e∈G.outsideBlock B := by
      obtain ⟨i,hi⟩ := (P.mem_edges e).mp he
      have hh := P.adjacent i
      rw [hi] at hh
      exact G.outside_edge_from_one_endpoint hh (fun h => hx ((hP i.castSucc).symm.trans (hB _ h)))
    exact L.eq_of_connect ((G.restrictEdges (G.outsideBlock B)).reached_of_path (P.restrictNative hEdges))

/-- The gate can be reached by a prefix of any route meeting its block, retaining
an arbitrary extra vertex predicate on the route. -/
theorem first_gate_link {s t : V} (P : G.Path s t) (ht : t∈A)
    (Good : V → Prop) (hg : ∀ i,Good (P.vertex i)) :
    ∃ Q : Graph.Link G s (K.gate s), ∀ x,Q.Visits x → K.gate x=K.gate s ∧ Good x := by
  let i := P.firstHit A ht
  have he : P.vertex i=K.gate s := K.firstHit_eq_gate P ht
  by_cases h₀ : i=0
  · have hs : s=K.gate s := (P.first.symm.trans (h₀ ▸ he))
    exact Link.of_reachesIn (G:=G) (S:={x | K.gate x=K.gate s ∧ Good x})
      (Or.inl ⟨hs,rfl,P.first ▸ hg 0⟩)
  have hi : 0 < i := Fin.pos_iff_ne_zero.mpr h₀
  let Q := (P.segment 0 i hi).adjust P.first he
  have hQ (e : E) (he : e∈Q.edges) : e∈G.outsideBlock A := by
    rw [show Q.edges = (P.segment 0 i hi).edges from Path.adjust_edges _ _ _] at he
    obtain ⟨k,hk⟩ := ((P.segment 0 i hi).mem_edges e).mp he
    have hh := (P.segment 0 i hi).adjacent k
    rw [hk] at hh
    have hk' : Ramp.segV P 0 i k.castSucc < i := by
      have hh := k.isLt
      change k.val < i.val-0 at hh
      change 0+k.val < i.val
      omega
    exact G.outside_edge_from_one_endpoint hh (P.before_firstHit A ht hk')
  let R := Q.restrictNative hQ
  refine ⟨.path Q,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := hx
  have hgQ : ∀ j,Good (Q.vertex j) :=
    Path.good_adjust _ _ _ Good (P.good_segment 0 i hi Good hg)
  refine ⟨?_,hgQ j⟩
  have h : (G.restrictEdges (G.outsideBlock A)).Reached s (R.vertex j) := by
    by_cases hz : j=0
    · have h₀ : R.vertex j=s := hz ▸ R.first
      rw [h₀]
      exact (G.restrictEdges (G.outsideBlock A)).reached_refl s
    · have hj : 0 < j := Fin.pos_iff_ne_zero.mpr hz
      exact (G.restrictEdges (G.outsideBlock A)).reached_of_path ((R.segment 0 j hj).adjust R.first rfl)
  exact (K.eq_of_connect h).symm

private def adjustLink {a b a' b' : V} (Q : Graph.Link G a b) (ha : a=a') (hb : b=b') :
    Graph.Link G a' b' := ha ▸ hb ▸ Q

private theorem adjustLink_visits {a b a' b' : V} (Q : Graph.Link G a b) (ha : a=a') (hb : b=b')
    (x : V) : (adjustLink Q ha hb).Visits x ↔ Q.Visits x := by subst a'; subst b'; rfl

/-- Two distinct blocks can be joined from their opposing gates without touching
either block elsewhere. Equivalently, both gate values are constant on the link. -/
theorem between_block_gates {a q : V} (ha : a∈A) (hqa : K.gate q=a)
    (hB : L.gate a=q) :
    ∃ Q : Graph.Link G q a, ∀ x,Q.Visits x → K.gate x=a ∧ L.gate x=q := by
  rcases G.reachesIn_symm (L.fiber_route a) with ⟨h,_⟩|⟨P,hP⟩
  · have hqa' : q=a := hB.symm.trans h
    exact Link.of_reachesIn (G:=G) (S:={x | K.gate x=a ∧ L.gate x=q})
      (Or.inl ⟨hqa',hqa,(congrArg L.gate hqa').trans hB⟩)
  · obtain ⟨Q,hQ⟩ := K.first_gate_link (P.adjust hB rfl) ha
      (fun x => L.gate x=q) (Path.good_adjust P hB rfl (fun x => L.gate x=q) (fun i => (hP i).trans hB))
    refine ⟨adjustLink Q rfl hqa,?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := hQ x ((adjustLink_visits Q rfl hqa x).mp hx)
    exact ⟨h₁.trans hqa,h₂⟩

end
end Kuratowski.Graph.GateSystem

namespace Kuratowski.Graph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {a b c d : V}
open BinaryCycles

theorem Link.edges_disjoint_of_common (L : G.Link a b) (R : G.Link c d) (p : V)
    (h : ∀ x,L.Visits x → R.Visits x → x=p) : Disjoint L.edges R.edges := by
  cases L with
  | nil => simp [Link.edges]
  | path P =>
    cases R with
    | nil => simp [Link.edges]
    | path Q => exact Path.disjoint_edges_of_common P Q p h

theorem Link.append_both_indicator (L : G.Link a b) (P : G.Path b c) (R : G.Link c d)
    (hLP : ∀ x,L.Visits x → P.Visits x → x=b)
    (hPR : ∀ x,P.Visits x → R.Visits x → x=c)
    (hLR : ∀ x,L.Visits x → ¬ R.Visits x) :
    ∃ Q : G.Path a d, Q.edges = (L.edges ∪ P.edges) ∪ R.edges ∧
      indicator Q.edges = indicator L.edges + indicator P.edges + indicator R.edges := by
  obtain ⟨Q,hQ,_⟩ := L.append_both P R hLP hPR hLR
  have h₁ : Disjoint L.edges P.edges := L.edges_disjoint_of_common (.path P) b hLP
  have h₂ : Disjoint P.edges R.edges := (Link.path P).edges_disjoint_of_common R c hPR
  have h₃ : Disjoint L.edges R.edges := L.edges_disjoint_of_common R b
    (fun x hx hy => (hLR x hx hy).elim)
  refine ⟨Q,hQ,?_⟩
  rw [hQ,indicator_union_disjoint (Finset.disjoint_union_left.mpr ⟨h₃,h₂⟩),
    indicator_union_disjoint h₁]

end
end Kuratowski.Graph

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

private def lip {B : Finset U} : D.inside.InducedEdge B ↪ E := Function.Embedding.subtype _

/-- Subgraph edge coordinates embed by zero-extension, retaining actual IDs. -/
def embedBlockEdges {B : Finset U} :
    (D.inside.InducedEdge B → F₂) →ₗ[F₂] (E → F₂) where
  toFun x e := if h : (D.inside.ends e).1∈B ∧ (D.inside.ends e).2∈B then x ⟨e,h⟩ else 0
  map_add' x y := by funext e; by_cases h : (D.inside.ends e).1∈B ∧ (D.inside.ends e).2∈B <;> simp [h]
  map_smul' c x := by funext e; by_cases h : (D.inside.ends e).1∈B ∧ (D.inside.ends e).2∈B <;> simp [h]

omit [LinearOrder C] in
theorem embedBlockEdges_indicator {B : Finset U} (S : Finset (D.inside.InducedEdge B)) :
    embedBlockEdges D (indicator S) = indicator (S.map (lip D)) := by
  funext e
  have hh (h : (D.inside.ends e).1∈B ∧ (D.inside.ends e).2∈B) :
      e∈S.map (lip D) ↔ (⟨e,h⟩ : D.inside.InducedEdge B)∈S := by
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
      exact (Subtype.ext he : i=⟨e,_⟩) ▸ hi
    · intro hg
      exact Finset.mem_map.mpr ⟨_,hg,rfl⟩
  by_cases h : (D.inside.ends e).1∈B ∧ (D.inside.ends e).2∈B
  · simp [embedBlockEdges,indicator,h,hh h]
  · have hh : e∉S.map (lip D) := by
      intro he
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp he
      have he' : i.val=e := he
      exact h (he' ▸ i.property)
    simp [embedBlockEdges,indicator,h,hh]

theorem externalize_affine (i j : F) (hn : (D.foot i).2≠(D.foot j).2) (f : E)
    (P : D.inside.Path (D.foot i).1 (D.foot j).1) (hf : f∈P.edges) :
    internalCoordinates (F:=F) (indicator P.edges) + atom (.inr i : E ⊕ F) + atom (.inr j : E ⊕ F) ∈ InternalTrace D f := by
  obtain ⟨Q,hQ,hEq⟩ := externalize_inside_path D i j hn P
  have hne : i≠j := fun h => hn (congrArg (fun l => (D.foot l).2) h)
  refine ⟨_,_,Q,hQ,?_,?_⟩
  · rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f,hf,rfl⟩))
  · funext e
    simp only [Pi.add_apply,realPart_indicator]
    rw [hEq]
    cases e with
    | inl e =>
      change indicator P.edges e + atom (.inr i : E ⊕ F) (.inl e) + atom (.inr j : E ⊕ F) (.inl e) =
        indicator _ (.inl e : FullEdge (C:=C) (E:=E) (F:=F))
      simp [indicator,atom]
    | inr l =>
      change (0:F₂) + atom (.inr i : E ⊕ F) (.inr l) + atom (.inr j : E ⊕ F) (.inr l) =
        indicator _ (.inr (.inl l) : FullEdge (C:=C) (E:=E) (F:=F))
      simp only [indicator,atom,Pi.single_apply,Finset.mem_union,Finset.mem_singleton,
        Finset.mem_map,Function.Embedding.inl_apply,Sum.inr.injEq,Sum.inl.injEq,zero_add]
      by_cases h₁ : l=i <;> by_cases h₂ : l=j
      · exact (hne (h₁.symm.trans h₂)).elim
      all_goals simp [h₁,h₂,hne,Ne.symm hne]

/-- Every cycle of a remote robust block can be generated by varying only its
middle path; the two fixed outer approaches and the advertised legs cancel. -/
theorem remote_block_cycles [Fintype U] [Fintype E] {B : Finset U}
    (hG : D.inside.Loopless) (hB : D.inside.Robust (B : Set U)) (f : E)
    (i j : F) (hij : (D.foot i).2≠(D.foot j).2)
    (a b : B) (hab : a≠b)
    (L : D.inside.Link (D.foot i).1 a.val) (R : D.inside.Link b.val (D.foot j).1)
    (hf : f∈L.edges)
    (hL : ∀ x,L.Visits x → x∈B → x=a.val)
    (hR : ∀ x,R.Visits x → x∈B → x=b.val)
    (hLR : ∀ x,L.Visits x → ¬ R.Visits x) :
    (cycle (D.inside.induced B)).map ((internalCoordinates (F:=F)).comp (embedBlockEdges D)) ≤
      Submodule.span F₂ (InternalTrace D f) := by
  let G₀ := D.inside.induced B
  let φ := (internalCoordinates (F:=F)).comp (embedBlockEdges D (B:=B))
  let M := Submodule.span F₂ (InternalTrace D f)
  let W := M.comap φ
  have hc := D.inside.induced_vertexConnection hB
  have hG₀ := D.inside.induced_loopless hG B
  obtain ⟨Q₀⟩ := hc.hasPath a b hab
  apply Submodule.map_le_iff_le_comap.mpr
  apply le_trans (cycles_span_qr_differences hG₀ hc Q₀)
  apply Submodule.span_le.mpr
  rintro _ ⟨P,rfl⟩
  have row (P : G₀.Path a b) :
      φ (indicator P.edges) +
      (internalCoordinates (F:=F) (indicator L.edges) +
       internalCoordinates (F:=F) (indicator R.edges) +
       atom (.inr i : E ⊕ F) + atom (.inr j : E ⊕ F)) ∈ M := by
    let P₀ := P.uninducePath
    have hPV (x : U) (h : P₀.Visits x) : x∈B := by
      obtain ⟨i,rfl⟩ := h
      exact (P.vertex i).property
    obtain ⟨T,hT,hTaff⟩ := L.append_both_indicator P₀ R
      (fun x hl hp => hL x hl (hPV x hp))
      (fun x hp hr => hR x hr (hPV x hp)) hLR
    have hfT : f∈T.edges :=
      hT.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hf)
    have hRow : internalCoordinates (F:=F) (indicator T.edges) + atom (.inr i : E ⊕ F) + atom (.inr j : E ⊕ F) ∈ M :=
      Submodule.subset_span (externalize_affine D i j hij f T hfT)
    rw [hTaff,LinearMap.map_add,LinearMap.map_add] at hRow
    have hP₀ : indicator P₀.edges = embedBlockEdges D (indicator P.edges) := by
      rw [Graph.Path.uninducePath_edges,embedBlockEdges_indicator]
      rfl
    rw [hP₀] at hRow
    simpa only [φ,LinearMap.comp_apply,add_assoc,add_comm,add_left_comm] using hRow
  have hm := M.add_mem (row P) (row Q₀)
  have he (x y z : (E ⊕ F) → F₂) : (x+z)+(y+z)=x+y := by
    rw [show (x+z)+(y+z)=(x+y)+(z+z) by ac_rfl,TripodRank.add_self_char_two,add_zero]
  rw [he] at hm
  change φ (indicator P.edges + indicator Q₀.edges) ∈ M
  rwa [LinearMap.map_add]

end
end Kuratowski.LabelContraction

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

private theorem remote_approaches [Fintype U] [Fintype C] [Fintype E]
    (hG : D.inside.Loopless) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (f : E) {A B : Finset U} (hA : D.inside.VertexBlock A) (hB : D.inside.VertexBlock B)
    (hAB : A≠B) (hf₀ : (D.inside.ends f).1∈A) (hf₁ : (D.inside.ends f).2∈A)
    (K : D.inside.GateSystem A) (J : D.inside.GateSystem B)
    {x y : U} (hx : x∈B) (hy : y∈B) (hxy : x≠y) :
    ∃ (q r : B) (i j : F)
      (L : D.inside.Link (D.foot i).1 q.val) (R : D.inside.Link r.val (D.foot j).1),
      q≠r ∧ (D.foot i).2≠(D.foot j).2 ∧ f∈L.edges ∧
      (∀ u,L.Visits u → u∈B → u=q.val) ∧ (∀ u,R.Visits u → u∈B → u=r.val) ∧
      (∀ u,L.Visits u → ¬ R.Visits u) := by
  let a := K.gate x
  let q := J.gate (D.inside.ends f).1
  have ha : a∈A := K.belongs _
  have hq : q∈B := J.belongs _
  have hKA (u : U) (hu : u∈B) : K.gate u=a :=
    K.constant_other_block hG hA hB hAB hu hx
  have hJB (u : U) (hu : u∈A) : J.gate u=q :=
    J.constant_other_block hG hB hA hAB.symm hu hf₀
  obtain ⟨z,hz,hzq⟩ : ∃ z∈B,z≠q := by
    by_cases h : x=q
    · exact ⟨y,hy,fun hh => hxy (h.trans hh.symm)⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨c,_⟩ := some_surviving_label (U:=U) hC ∅ (by simp)
  obtain ⟨j,_,hj⟩ := foot_away_from_gate D conn hC J hz hzq c
  obtain ⟨t,ht,hta⟩ : ∃ t∈A,t≠a := by
    by_cases h : (D.inside.ends f).1=a
    · exact ⟨_,hf₁,fun hh => hG f (h.trans hh.symm)⟩
    · exact ⟨_,hf₀,h⟩
  obtain ⟨i,hi,hiA⟩ := foot_away_from_gate D conn hC K ht hta (D.foot j).2
  obtain ⟨T,hT⟩ := K.between_block_gates J ha (hKA q hq) (hJB a ha)
  obtain ⟨P,hP,hPv⟩ := D.inside.through_block_edge hA.robust hG f hf₀ hf₁
    ha (K.belongs (D.foot i).1) hiA.symm
  obtain ⟨X,hX⟩ := Graph.Link.of_reachesIn (D.inside.reachesIn_symm (K.fiber_route (D.foot i).1))
  have pv (u : U) (hu : P.Visits u) : u∈A := by
    obtain ⟨i,rfl⟩ := hu
    exact hPv i
  have hTP (u : U) (hTu : T.Visits u) (hPu : P.Visits u) : u=a :=
    (K.fixes (pv u hPu)).symm.trans (hT u hTu).1
  have hPX (u : U) (hPu : P.Visits u) (hXu : X.Visits u) : u=K.gate (D.foot i).1 :=
    (K.fixes (pv u hPu)).symm.trans (hX u hXu)
  have hTX (u : U) (hTu : T.Visits u) (hXu : X.Visits u) : False :=
    hiA ((hX u hXu).symm.trans (hT u hTu).1)
  obtain ⟨Y,hY,hYv⟩ := T.append_both P X hTP hPX hTX
  have hYf : f∈Y.edges := hY.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hP)
  have hYq (u : U) (hu : Y.Visits u) : J.gate u=q := by
    rcases hYv u hu with ht|hp|hx
    · exact (hT u ht).2
    · exact hJB u (pv u hp)
    · have hnot : K.gate u≠a := (hX u hx).symm ▸ hiA
      exact (K.other_gate_of_off_fiber J hKA hnot).trans (hJB _ (K.belongs u))
  let r := J.gate (D.foot j).1
  obtain ⟨Z,hZ⟩ := Graph.Link.of_reachesIn (D.inside.reachesIn_symm (J.fiber_route (D.foot j).1))
  let LL : D.inside.Link (D.foot i).1 q := .path Y.reverse
  have hLL (u : U) (hu : LL.Visits u) : J.gate u=q :=
    hYq _ ((Y.reverse_visits _).mp hu)
  refine ⟨⟨q,hq⟩,⟨r,J.belongs _⟩,i,j,LL,Z,?_,hi,?_,?_,?_,?_⟩
  · intro h
    exact hj (congrArg Subtype.val h.symm)
  · change f∈Y.reverse.edges
    simpa using hYf
  · intro u hu hb
    exact (J.fixes hb).symm.trans (hLL u hu)
  · intro u hu hb
    exact (J.fixes hb).symm.trans (hZ u hu)
  · intro u hu hz
    exact hj ((hZ u hz).symm.trans (hLL u hu))

omit [LinearOrder C] in
private theorem lifted_simple_cycle [Fintype E] {B : Finset U} (e : E)
    (P : D.inside.Path (D.inside.ends e).1 (D.inside.ends e).2)
    (he : e∉P.edges) (hP : ∀ i,P.vertex i∈B) :
    indicator (insert e P.edges) ∈ (cycle (D.inside.induced B)).map (embedBlockEdges D) := by
  let r : D.inside.InducedEdge B := ⟨e,P.first ▸ hP 0,P.last ▸ hP (Fin.last P.length)⟩
  let Q : (D.inside.induced B).Path ((D.inside.induced B).ends r).1 ((D.inside.induced B).ends r).2 :=
    P.inducedPath hP
  have hn : r∉Q.edges := by
    intro hr
    obtain ⟨i,hi⟩ := (Q.mem_edges r).mp hr
    exact he ((P.mem_edges e).mpr ⟨i,congrArg Subtype.val hi⟩)
  refine ⟨indicator (insert r Q.edges),cycle_close (e:=r) Q hn,?_⟩
  rw [embedBlockEdges_indicator]
  have hmap : Q.edges.map (lip D) = P.edges := by
    rw [show lip D = Function.Embedding.subtype _ from rfl,← Graph.Path.uninducePath_edges]
    rfl
  have hh : (insert r Q.edges).map (lip D) = insert e P.edges := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hje⟩ := Finset.mem_map.mp hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Finset.mem_insert.mpr (Or.inl hje.symm)
      · exact Finset.mem_insert.mpr (Or.inr (hmap ▸ Finset.mem_map.mpr ⟨j,hj,hje⟩))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_map.mpr ⟨r,Finset.mem_insert_self _ _,rfl⟩
      · have hh : x∈Q.edges.map (lip D) := hmap.symm ▸ hx
        obtain ⟨j,hj,hje⟩ := Finset.mem_map.mp hh
        exact Finset.mem_map.mpr ⟨j,Finset.mem_insert_of_mem hj,hje⟩
  rw [hh]

private theorem root_block_cycles [Fintype U] [Fintype C] [Fintype E] [Fintype F] {B : Finset U}
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hB : D.inside.Robust (B : Set U)) (f : E)
    (hf₀ : (D.inside.ends f).1∈B) (hf₁ : (D.inside.ends f).2∈B)
    (x : B) (hx₀ : x.val≠(D.inside.ends f).1) (hx₁ : x.val≠(D.inside.ends f).2) :
    (cycle (D.inside.induced B)).map ((internalCoordinates (F:=F)).comp (embedBlockEdges D)) ≤
      Submodule.span F₂ (InternalTrace D f) := by
  let G₀ := D.inside.induced B
  let r : D.inside.InducedEdge B := ⟨f,hf₀,hf₁⟩
  have hx₀' : x ≠ (G₀.ends r).1 := fun h => hx₀ (congrArg Subtype.val h)
  have hx₁' : x ≠ (G₀.ends r).2 := fun h => hx₁ (congrArg Subtype.val h)
  rw [← Graph.OpenEar.cycles_of_vertexConnection_third r (D.inside.induced_loopless hG.1 B)
    (D.inside.induced_vertexConnection hB) x hx₀' hx₁']
  unfold fixedEdgeCycles
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  let Q : D.inside.Path (D.inside.ends f).1 (D.inside.ends f).2 := P.uninducePath
  have hnQ : f∉Q.edges := by
    intro hf
    rw [show Q.edges = P.uninducePath.edges from rfl,Graph.Path.uninducePath_edges] at hf
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hf
    exact hP ((Subtype.ext he : i=r) ▸ hi)
  have hmap : (insert r P.edges).map (lip D) = insert f Q.edges := by
    have hh : P.edges.map (lip D) = Q.edges := (Graph.Path.uninducePath_edges P).symm
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hie⟩ := Finset.mem_map.mp hx
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_insert.mpr (Or.inl hie.symm)
      · exact Finset.mem_insert.mpr (Or.inr (hh ▸ Finset.mem_map.mpr ⟨i,hi,hie⟩))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_map.mpr ⟨r,Finset.mem_insert_self _ _,rfl⟩
      · have hh' : x∈P.edges.map (lip D) := hh.symm ▸ hx
        obtain ⟨i,hi,hie⟩ := Finset.mem_map.mp hh'
        exact Finset.mem_map.mpr ⟨i,Finset.mem_insert_of_mem hi,hie⟩
  rw [LinearMap.comp_apply,embedBlockEdges_indicator,hmap]
  exact c3_1_fixed_cycle D hG conn hC f Q hnQ

omit [LinearOrder C] in
private theorem third_in_block_of_cycle {B : Finset U}
    (hG : D.inside.IsSimple) (e : E)
    (P : D.inside.Path (D.inside.ends e).1 (D.inside.ends e).2)
    (he : e∉P.edges) (hP : ∀ i,P.vertex i∈B) (x y : U) :
    ∃ z : B,z.val≠x ∧ z.val≠y := by
  have hlen : 2 ≤ P.length := by
    have hp := P.positive
    by_contra hn
    have h₁ : P.length=1 := by omega
    let i : Fin P.length := ⟨0,hp⟩
    have ha : i.castSucc=0 := Fin.ext rfl
    have hb : i.succ=Fin.last P.length := Fin.ext (by change 1=P.length; omega)
    have h := P.adjacent i
    rw [ha,hb,P.first,P.last] at h
    exact he ((P.mem_edges _).mpr ⟨i,hG.2 h⟩)
  let A : Finset U := Finset.univ.map P.vertex
  have hc : A.card=P.length+1 := by simp [A]
  by_contra hn
  have hh : A ⊆ {x,y} := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    have h : ¬ (P.vertex i≠x ∧ P.vertex i≠y) := fun h => hn ⟨⟨_,hP i⟩,h⟩
    by_cases h₁ : P.vertex i=x
    · exact Finset.mem_insert.mpr (Or.inl h₁)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (not_not.mp (fun h₂ => h ⟨h₁,h₂⟩))))
  have hh' := Finset.card_le_card hh
  have hs : ({x,y} : Finset U).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

/-- All internal binary cycles are generated in the trace span through a fixed
internal edge, also for articulated interiors and for bridge root edges. -/
theorem c3_1_all_inside_cycles [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hU : ∀ x y, x≠y → Nonempty (D.inside.Path x y))
    (f : E) {A : Finset U} (hA : D.inside.VertexBlock A)
    (hf₀ : (D.inside.ends f).1∈A) (hf₁ : (D.inside.ends f).2∈A) :
    (cycle D.inside).map (internalCoordinates (F:=F)) ≤
      Submodule.span F₂ (InternalTrace D f) := by
  let M := Submodule.span F₂ (InternalTrace D f)
  rw [← all_simple_cycles_span D.inside hG.1,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨e,P,hP,rfl⟩,rfl⟩
  obtain ⟨B,hB,hPB⟩ := D.inside.block_containing_cycle hG.1 e P
  have hb (i : Fin (P.length+1)) : P.vertex i∈B := hPB ⟨i,rfl⟩
  have hLift := lifted_simple_cycle D e P hP hb
  have hLift' : internalCoordinates (F:=F) (indicator (insert e P.edges)) ∈
      (cycle (D.inside.induced B)).map ((internalCoordinates (F:=F)).comp (embedBlockEdges D)) := by
    obtain ⟨z,hz,hzEq⟩ := hLift
    exact ⟨z,hz,congrArg (internalCoordinates (F:=F)) hzEq⟩
  by_cases h : A=B
  · subst B
    obtain ⟨x,hx₀,hx₁⟩ := third_in_block_of_cycle D hG e P hP hb
      (D.inside.ends f).1 (D.inside.ends f).2
    exact root_block_cycles D hG conn hC hA.robust f hf₀ hf₁ x hx₀ hx₁ hLift'
  · let K := D.inside.blockGates hG.1 hU hA ⟨_,hf₀⟩
    have hx : (D.inside.ends e).1∈B := P.first ▸ hb 0
    have hy : (D.inside.ends e).2∈B := P.last ▸ hb (Fin.last P.length)
    let J := D.inside.blockGates hG.1 hU hB ⟨_,hx⟩
    obtain ⟨q,r,i,j,L,R,hqr,hij,hf,hL,hR,hLR⟩ :=
      remote_approaches D hG.1 conn hC f hA hB h hf₀ hf₁ K J hx hy (hG.1 e)
    exact remote_block_cycles D hG.1 hB.robust f i j hij q r hqr L R hf hL hR hLR hLift'

/-- C3.1 in the actual original edge coordinates, without a two-connectedness
assumption on the interior beyond connectedness. -/
theorem c3_1_general [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (hU : ∀ x y, x≠y → Nonempty (D.inside.Path x y))
    (f : E) : Submodule.span F₂ (InternalTrace D f) = cycle (merged D) := by
  obtain ⟨A,hA,hf₀,hf₁⟩ := D.inside.block_containing_edge f hG.1
  let K := D.inside.blockGates hG.1 hU hA ⟨_,hf₀⟩
  obtain ⟨c,_⟩ := some_surviving_label (U:=U) hC ∅ (by simp)
  obtain ⟨base,_,_⟩ := three_labels_used D conn hC (D.inside.ends f).1 c c
  apply c3_1_span_of_projection D f base K.gate
  · intro l
    obtain ⟨u,hu,hne⟩ : ∃ u∈A,u≠K.gate (D.foot l).1 := by
      by_cases h : (D.inside.ends f).1=K.gate (D.foot l).1
      · exact ⟨_,hf₁,fun hh => hG.1 f (h.trans hh.symm)⟩
      · exact ⟨_,hf₀,h⟩
    obtain ⟨j,hj₁,hj₂⟩ := foot_away_from_gate D conn hC K hu hne (D.foot l).2
    exact ⟨j,Ne.symm hj₁,Ne.symm hj₂⟩
  · exact three_labels_used D conn hC (D.inside.ends f).1
  · exact c3_1_foot_blocks D K hG.1 hA.robust f hf₀ hf₁
  · exact c3_1_all_inside_cycles D hG conn hC hU f hA hf₀ hf₁

end
end Kuratowski.LabelContraction

#print axioms Kuratowski.BinaryCycles.cycles_span_qr_differences
#print axioms Kuratowski.Graph.GateSystem.constant_other_block
#print axioms Kuratowski.Graph.GateSystem.between_block_gates
#print axioms Kuratowski.LabelContraction.remote_block_cycles
#print axioms Kuratowski.LabelContraction.c3_1_all_inside_cycles
#print axioms Kuratowski.LabelContraction.c3_1_general

