import Kuratowski.RobustBlocks
namespace Kuratowski.Graph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

/-- A simple link can be the empty link when its two endpoints coincide. -/
inductive Link (G : Graph V E) : V → V → Type (max u v)
  | nil (x : V) : Link G x x
  | path {x y : V} (P : G.Path x y) : Link G x y

namespace Link
variable {a b c d : V}

def edges : {a b : V} → Link G a b → Finset E
  | _,_,.nil _ => ∅
  | _,_,.path P => P.edges

def Visits : {a b : V} → Link G a b → V → Prop
  | _,_,.nil u => fun x => x=u
  | _,_,.path P => P.Visits

def reverse : {a b : V} → Link G a b → Link G b a
  | _,_,.nil u => .nil u
  | _,_,.path P => .path P.reverse

theorem edges_reverse (A : Link G a b) : A.reverse.edges=A.edges := by
  cases A <;> simp [edges,reverse]

theorem visits_reverse (A : Link G a b) (x : V) : A.reverse.Visits x ↔ A.Visits x := by
  cases A <;> simp [Visits,reverse]

theorem visits_first (A : Link G a b) : A.Visits a := by
  cases A with
  | nil => exact rfl
  | path P => exact P.visits_first

theorem visits_last (A : Link G a b) : A.Visits b := by
  cases A with
  | nil => exact rfl
  | path P => exact P.visits_last

theorem of_reachesIn {S : Set V} (h : G.ReachesIn S a b) :
    ∃ L : Link G a b, ∀ x,L.Visits x → x∈S := by
  rcases h with ⟨rfl,ha⟩|⟨P,hP⟩
  · exact ⟨.nil a,fun _ e => e.symm ▸ ha⟩
  · refine ⟨.path P,?_⟩
    rintro x ⟨i,rfl⟩
    exact hP i

theorem append_left (A : Link G a b) (P : G.Path b c)
    (h : ∀ x, A.Visits x → P.Visits x → x=b) :
    ∃ Q : G.Path a c, Q.edges = A.edges ∪ P.edges ∧
      ∀ x,Q.Visits x → A.Visits x ∨ P.Visits x := by
  cases A with
  | nil => exact ⟨P,(Finset.empty_union _).symm,fun _ h => Or.inr h⟩
  | path X =>
    let hj := Path.onlyJoin_of_common X P h
    let hd := Path.disjoint_edges_of_common X P b h
    exact ⟨X.appendDisjoint P hj hd,Path.appendDisjoint_edges _ _ _ _,
      fun _ hh => Path.append_visits _ _ _ _ hh⟩

theorem append_right (P : G.Path a b) (A : Link G b c)
    (h : ∀ x,P.Visits x → A.Visits x → x=b) :
    ∃ Q : G.Path a c, Q.edges = P.edges ∪ A.edges ∧
      ∀ x,Q.Visits x → P.Visits x ∨ A.Visits x := by
  cases A with
  | nil => exact ⟨P,(Finset.union_empty _).symm,fun _ h => Or.inl h⟩
  | path X =>
    let hj := Path.onlyJoin_of_common P X h
    let hd := Path.disjoint_edges_of_common P X b h
    exact ⟨P.appendDisjoint X hj hd,Path.appendDisjoint_edges _ _ _ _,
      fun _ hh => Path.append_visits _ _ _ _ hh⟩

theorem append_both (L : Link G a b) (P : G.Path b c) (R : Link G c d)
    (hLP : ∀ x,L.Visits x → P.Visits x → x=b)
    (hPR : ∀ x,P.Visits x → R.Visits x → x=c)
    (hLR : ∀ x,L.Visits x → ¬ R.Visits x) :
    ∃ Q : G.Path a d, Q.edges = (L.edges ∪ P.edges) ∪ R.edges ∧
      ∀ x,Q.Visits x → L.Visits x ∨ P.Visits x ∨ R.Visits x := by
  obtain ⟨S,hS,hSv⟩ := L.append_left P hLP
  have hh (x : V) (hs : S.Visits x) (hr : R.Visits x) : x=c :=
    (hSv x hs).elim (fun hl => (hLR x hl hr).elim) (fun hp => hPR x hp hr)
  obtain ⟨Q,hQ,hQv⟩ := append_right S R hh
  refine ⟨Q,hQ.trans (congrArg (fun T => T ∪ R.edges) hS),?_⟩
  intro x hx
  rcases hQv x hx with hs|hr
  · rcases hSv x hs with hl|hp
    · exact Or.inl hl
    · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr hr)

end Link

namespace GateSystem
variable {B : Finset V} (K : G.GateSystem B)

/-- A positive path's first block contact is the gate of its starting vertex. -/
theorem firstHit_eq_gate {s t : V} (P : G.Path s t) (ht : t∈B) :
    P.vertex (P.firstHit B ht) = K.gate s := by
  let i := P.firstHit B ht
  have hmem : P.vertex i∈B := P.firstHit_mem B ht
  by_cases h₀ : i=0
  · rw [show P.firstHit B ht=0 from h₀,P.first]
    exact (K.fixes (P.first ▸ (h₀ ▸ hmem))).symm
  have hi : 0 < i := Fin.pos_iff_ne_zero.mpr h₀
  let Q := (P.segment 0 i hi).adjust P.first rfl
  have hQ (e : E) (he : e∈Q.edges) : e∈G.outsideBlock B := by
    rw [show Q.edges = (P.segment 0 i hi).edges from Path.adjust_edges _ _ _] at he
    obtain ⟨k,hk⟩ := ((P.segment 0 i hi).mem_edges e).mp he
    have hh := (P.segment 0 i hi).adjacent k
    rw [hk] at hh
    have hk' : Ramp.segV P 0 i k.castSucc < i := by
      have hh := k.isLt
      change k.val < i.val-0 at hh
      change 0+k.val < i.val
      omega
    exact G.outside_edge_from_one_endpoint hh (P.before_firstHit B ht hk')
  exact (K.unique s (P.vertex i) hmem
    ((G.restrictEdges (G.outsideBlock B)).reached_of_path (Q.restrictNative hQ))).symm

/-- Fiber routes on opposite sides can be joined through a prescribed edge of
the block without repeating a vertex. -/
theorem fibers_through_edge [Fintype V] [Fintype E] (hG : G.Loopless) (hB : G.Robust (B : Set V))
    (f : E) (hf₀ : (G.ends f).1∈B) (hf₁ : (G.ends f).2∈B)
    (x y : V) (h : K.gate x≠K.gate y) : ∃ P : G.Path x y,f∈P.edges ∧
      ∀ v,P.Visits v → K.gate v=K.gate x ∨ v∈B ∨ K.gate v=K.gate y := by
  obtain ⟨L,hL⟩ := Link.of_reachesIn (K.fiber_route x)
  obtain ⟨R,hR⟩ := Link.of_reachesIn (G.reachesIn_symm (K.fiber_route y))
  obtain ⟨P,hF,hP⟩ := G.through_block_edge hB hG f hf₀ hf₁ (K.belongs x) (K.belongs y) h
  have hPv (v : V) (hv : P.Visits v) : v∈B := by
    obtain ⟨i,rfl⟩ := hv
    exact hP i
  have hLP (v : V) (hl : L.Visits v) (hp : P.Visits v) : v=K.gate x :=
    (K.fixes (hPv v hp)).symm.trans (hL v hl)
  have hPR (v : V) (hp : P.Visits v) (hr : R.Visits v) : v=K.gate y :=
    (K.fixes (hPv v hp)).symm.trans (hR v hr)
  have hLR (v : V) (hl : L.Visits v) (hr : R.Visits v) : False :=
    h ((hL v hl).symm.trans (hR v hr))
  obtain ⟨Q,hQ,hQv⟩ := L.append_both P R hLP hPR hLR
  refine ⟨Q,hQ.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hF),?_⟩
  intro v hv
  rcases hQv v hv with hl|hp|hr
  · exact Or.inl (hL v hl)
  · exact Or.inr (Or.inl (hPv v hp))
  · exact Or.inr (Or.inr (hR v hr))

end GateSystem

end
end Kuratowski.Graph

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

private theorem full_edge_inside {a b : U} {e : FullEdge (C:=C) (E:=E) (F:=F)}
    (h : (full D).Joins e (.inl a) (.inl b)) : ∃ f : E, e=.inl f := by
  cases e with
  | inl f => exact ⟨f,rfl⟩
  | inr j =>
    cases j with
    | inl l =>
      rcases h with h|h
      · have : (.inr (D.foot l).2 : U ⊕ C)=.inl b := congrArg Prod.snd h
        contradiction
      · have : (.inr (D.foot l).2 : U ⊕ C)=.inl a := congrArg Prod.snd h
        contradiction
    | inr c =>
      rcases h with h|h
      · have : (.inr c.val.1 : U ⊕ C)=.inl a := congrArg Prod.fst h
        contradiction
      · have : (.inr c.val.1 : U ⊕ C)=.inl b := congrArg Prod.fst h
        contradiction

/-- Drop label types from a genuine path with all vertices in the interior. -/
theorem inside_from_full {a b : U} (Q : (full D).Path (.inl a) (.inl b))
    (hQ : ∀ i, ∃ u : U, Q.vertex i=.inl u)
    (Good : U → Prop) (hg : ∀ i u, Q.vertex i=.inl u → Good u) :
    ∃ P : D.inside.Path a b, ∀ i, Good (P.vertex i) := by
  let v (i : Fin (Q.length+1)) : U := Classical.choose (hQ i)
  have hv (i : Fin (Q.length+1)) : Q.vertex i=.inl (v i) := Classical.choose_spec (hQ i)
  have he (i : Fin Q.length) : ∃ f : E, Q.edge i=.inl f := by
    have hh := Q.adjacent i
    rw [hv,hv] at hh
    exact full_edge_inside D hh
  let e (i : Fin Q.length) : E := Classical.choose (he i)
  have hf (i : Fin Q.length) : Q.edge i=.inl (e i) := Classical.choose_spec (he i)
  let P : D.inside.Path a b :=
    { length := Q.length
      positive := Q.positive
      vertex := ⟨v,fun _ _ h => Q.vertex.injective ((hv _).trans ((congrArg Sum.inl h).trans (hv _).symm))⟩
      edge := ⟨e,fun _ _ h => Q.edge.injective ((hf _).trans ((congrArg Sum.inl h).trans (hf _).symm))⟩
      first := Sum.inl.inj ((hv 0).symm.trans Q.first)
      last := Sum.inl.inj ((hv _).symm.trans Q.last)
      adjacent := fun i => by
        have h := Q.adjacent i
        rw [hf,hv,hv] at h
        rcases h with h|h
        · exact Or.inl (Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h)))
        · exact Or.inr (Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))) }
  exact ⟨P,fun i => hg i _ (hv i)⟩

theorem internal_route_of_clean_exit {u : U} (l : F)
    (Q : (full D).Path (.inl u) (.inr (D.foot l).2))
    (hQ : ∀ x,Q.Interior x → ∃ v,x=.inl v)
    (hleg : (.inr (.inl l) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges)
    (Good : Set U) (hg : ∀ i v, Q.vertex i=.inl v → v∈Good) :
    D.inside.ReachesIn Good u (D.foot l).1 := by
  obtain ⟨k,hk⟩ := (Q.mem_edges _).mp hleg
  have hins : (full D).Incident (Q.edge k) (.inr (D.foot l).2) := hk.symm ▸ (Or.inr rfl)
  have hlast := Q.last_edge_injective hins
  have hj : k.succ=Fin.last Q.length := by
    apply Fin.ext
    have h := Q.positive
    change k.val+1=Q.length
    omega
  have hadj := Q.adjacent k
  rw [hk,hj,Q.last] at hadj
  have hv : Q.vertex k.castSucc=.inl (D.foot l).1 := by
    rcases hadj with hadj|hadj
    · exact (congrArg Prod.fst hadj).symm
    · have h : (.inl (D.foot l).1 : U ⊕ C)=.inr (D.foot l).2 := congrArg Prod.fst hadj
      contradiction
  by_cases h₀ : k.castSucc=0
  · have hh : u=(D.foot l).1 := Sum.inl.inj (Q.first.symm.trans (h₀ ▸ hv))
    exact Or.inl ⟨hh,hg 0 u Q.first⟩
  have h₀ : 0 < k.castSucc := Fin.pos_iff_ne_zero.mpr h₀
  let P₀ := Q.segment 0 k.castSucc h₀
  let P := P₀.adjust Q.first hv
  have allU (j : Fin (Q.length+1)) (h : j ≤ k.castSucc) : ∃ v : U,Q.vertex j=.inl v := by
    by_cases hz : j=0
    · exact ⟨u,hz ▸ Q.first⟩
    have he : j≠Fin.last Q.length := by
      intro hh
      have hh' : j.val=Q.length := congrArg Fin.val hh
      have h' : j.val≤k.val := h
      have hk := k.isLt
      omega
    exact hQ _ ⟨j,hz,he,rfl⟩
  have hgood (v : U ⊕ C) (h : ∃ j : Fin (Q.length+1), j ≤ k.castSucc ∧ Q.vertex j=v) :
      ∃ w : U, v=.inl w ∧ w∈Good := by
    obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨w,hw⟩ := allU j hj
    exact ⟨w,hw,hg j w hw⟩
  have hPv (i : Fin (P.length+1)) : ∃ j : Fin (Q.length+1), j ≤ k.castSucc ∧ Q.vertex j=P.vertex i := by
    obtain ⟨x,hx⟩ := P₀.adjust_vertex Q.first hv i
    obtain ⟨j,_,hj,hj'⟩ := Q.segment_vertex 0 k.castSucc h₀ x
    exact ⟨j,hj,hj'.trans hx⟩
  refine Or.inr (inside_from_full D P (fun i => ?_) (fun u => u∈Good) (fun i v hv => ?_))
  · obtain ⟨w,hw,_⟩ := hgood _ (hPv i)
    exact ⟨w,hw⟩
  · obtain ⟨w,hw,hgood⟩ := hgood _ (hPv i)
    rwa [Sum.inl.inj (hw.symm.trans hv)] at hgood

theorem foot_away_from_gate [Fintype U] [Fintype C]
    (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    {B : Finset U} (K : D.inside.GateSystem B) {a u : U} (hu : u∈B) (hne : u≠a)
    (c : C) :
    ∃ l : F,(D.foot l).2≠c ∧ K.gate (D.foot l).1≠a := by
  let X : Finset (U ⊕ C) := {.inl a,.inr c}
  have hX : X.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  have huX : (.inl u : U ⊕ C)∉X := by simp [X,hne]
  obtain ⟨l,Q,hAvoid,hQ,hLeg⟩ := clean_exit_after_deleting D conn hC X hX u huX
  have hl : (D.foot l).2≠c := by
    intro he
    have hh := hAvoid (Fin.last Q.length)
    rw [Q.last,he] at hh
    exact hh (by simp [X])
  have hg (i : Fin (Q.length+1)) (v : U) (h : Q.vertex i=.inl v) : v≠a := by
    intro he
    have hh := hAvoid i
    rw [h,he] at hh
    exact hh (by simp [X])
  have hReach := internal_route_of_clean_exit D l Q hQ hLeg {v | v≠a} hg
  refine ⟨l,hl,?_⟩
  intro he
  rcases hReach with ⟨hh,_⟩|⟨P,hP⟩
  · exact hne ((K.fixes hu).symm.trans ((congrArg K.gate hh).trans he))
  · have h : K.gate u ≠ K.gate (D.foot l).1 := by rw [he,K.fixes hu]; exact hne
    obtain ⟨i,hi⟩ := K.passes_gate P h
    exact (hP i) (hi.trans he)

theorem c3_1_foot_blocks [Fintype U] [Fintype E] {B : Finset U} (K : D.inside.GateSystem B)
    (hG : D.inside.Loopless) (hB : D.inside.Robust (B : Set U)) (f : E)
    (hf₀ : (D.inside.ends f).1∈B) (hf₁ : (D.inside.ends f).2∈B)
    (i j : F) (hij : bothDifferent (fun l => (D.foot l).2) (fun l => K.gate (D.foot l).1) i j) :
    ∃ z∈InternalTrace D f, footCoordinates z = atom i + atom j := by
  obtain ⟨R,hR,_⟩ := K.fibers_through_edge hG hB f hf₀ hf₁ (D.foot i).1 (D.foot j).1 hij.2
  obtain ⟨Q,hQ,hEq⟩ := externalize_inside_path D i j hij.1 R
  have hf : (.inl f : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f,hR,rfl⟩))
  have hi : (.inr (.inl i) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hj : (.inr (.inl j) : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges := by
    rw [hEq]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact ⟨_,⟨_,_,Q,hQ,hf,rfl⟩,external_foot_projection D i j Q hQ hi hj⟩

end
end Kuratowski.LabelContraction

#print axioms Kuratowski.Graph.Link.append_both
#print axioms Kuratowski.Graph.GateSystem.fibers_through_edge
#print axioms Kuratowski.LabelContraction.internal_route_of_clean_exit
#print axioms Kuratowski.LabelContraction.foot_away_from_gate
#print axioms Kuratowski.LabelContraction.c3_1_foot_blocks

