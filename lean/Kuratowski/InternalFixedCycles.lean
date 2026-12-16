import Kuratowski.ExternalPathCycles
import Kuratowski.NativeExits

namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {s t : V} (P : G.Path s t)
variable (i j : Fin (P.length+1))

private def aroundLen : ℕ := i.val+1+(P.length-j.val)

private def aroundV (k : Fin (aroundLen P i j+1)) : Fin (P.length+1) :=
  if hi : k.val  ≤  i.val then ⟨i.val-k.val,by omega⟩
  else ⟨P.length-(k.val-(i.val+1)),by omega⟩

private theorem aroundV_low (k : Fin (aroundLen P i j+1)) (h : k.val  ≤  i.val) :
    (aroundV P i j k).val = i.val-k.val := by simp [aroundV,h]

private theorem aroundV_high (k : Fin (aroundLen P i j+1)) (h : i.val < k.val) :
    (aroundV P i j k).val = P.length-(k.val-(i.val+1)) := by
  simp [aroundV,Nat.not_le.mpr h]

private theorem aroundV_injective (hij : i < j) : Function.Injective (aroundV P i j) := by
  intro k k' h
  have h := congrArg Fin.val h
  have hi : i.val < j.val := hij
  have hk := k.isLt
  have hk' := k'.isLt
  unfold aroundLen at hk hk'
  apply Fin.ext
  by_cases h₁ : k.val  ≤  i.val <;> by_cases h₂ : k'.val  ≤  i.val
  · rw [aroundV_low P i j k h₁,aroundV_low P i j k' h₂] at h; omega
  · rw [aroundV_low P i j k h₁,aroundV_high P i j k' (by omega)] at h; omega
  · rw [aroundV_high P i j k (by omega),aroundV_low P i j k' h₂] at h; omega
  · rw [aroundV_high P i j k (by omega),aroundV_high P i j k' (by omega)] at h; omega

private def aroundE (f : E) (k : Fin (aroundLen P i j)) : E :=
  if hi : k.val < i.val then P.edge ⟨i.val-k.val-1,by omega⟩
  else if h : k.val=i.val then f else
    P.edge ⟨P.length-(k.val-i.val),by have := P.positive; omega⟩

private theorem aroundE_low (f : E) (k : Fin (aroundLen P i j)) (h : k.val < i.val) :
    aroundE P i j f k = P.edge ⟨i.val-k.val-1,by omega⟩ := by simp [aroundE,h]

private theorem aroundE_mid (f : E) (k : Fin (aroundLen P i j)) (h : k.val=i.val) :
    aroundE P i j f k = f := by simp [aroundE,h]

private theorem aroundE_high (f : E) (k : Fin (aroundLen P i j)) (h : i.val < k.val) :
    aroundE P i j f k = P.edge ⟨P.length-(k.val-i.val),by have := P.positive; omega⟩ := by
  simp [aroundE, Nat.not_lt_of_ge h.le, Nat.ne_of_gt h]

private theorem aroundE_injective (hij : i < j) (f : E) (hf : f∉P.edges) :
    Function.Injective (aroundE P i j f) := by
  intro k k' h
  have hi : i.val < j.val := hij
  have hk := k.isLt
  have hk' := k'.isLt
  unfold aroundLen at hk hk'
  apply Fin.ext
  rcases lt_trichotomy k.val i.val with h₁|h₁|h₁ <;>
    rcases lt_trichotomy k'.val i.val with h₂|h₂|h₂
  · rw [aroundE_low P i j f k h₁,aroundE_low P i j f k' h₂] at h
    have hh := congrArg Fin.val (P.edge.injective h)
    change i.val-k.val-1=i.val-k'.val-1 at hh
    omega
  · rw [aroundE_low P i j f k h₁,aroundE_mid P i j f k' h₂] at h
    exact (hf ((P.mem_edges f).mpr ⟨_,h⟩)).elim
  · rw [aroundE_low P i j f k h₁,aroundE_high P i j f k' h₂] at h
    have hh := congrArg Fin.val (P.edge.injective h)
    change i.val-k.val-1=P.length-(k'.val-i.val) at hh
    omega
  · rw [aroundE_mid P i j f k h₁,aroundE_low P i j f k' h₂] at h
    exact (hf ((P.mem_edges f).mpr ⟨_,h.symm⟩)).elim
  · omega
  · rw [aroundE_mid P i j f k h₁,aroundE_high P i j f k' h₂] at h
    exact (hf ((P.mem_edges f).mpr ⟨_,h.symm⟩)).elim
  · rw [aroundE_high P i j f k h₁,aroundE_low P i j f k' h₂] at h
    have hh := congrArg Fin.val (P.edge.injective h)
    change P.length-(k.val-i.val)=i.val-k'.val-1 at hh
    omega
  · rw [aroundE_high P i j f k h₁,aroundE_mid P i j f k' h₂] at h
    exact (hf ((P.mem_edges f).mpr ⟨_,h⟩)).elim
  · rw [aroundE_high P i j f k h₁,aroundE_high P i j f k' h₂] at h
    have hh := congrArg Fin.val (P.edge.injective h)
    change P.length-(k.val-i.val)=P.length-(k'.val-i.val) at hh
    omega

/-- The simple arc containing the closing edge, between two vertex positions of a
cycle given as a path plus its distinct closing edge. Parallel edges are not merged. -/
def around (hij : i < j) (f : E) (hf : f∉P.edges) (hG : G.Joins f s t) :
    G.Path (P.vertex i) (P.vertex j) where
  length := aroundLen P i j
  positive := by unfold aroundLen; omega
  vertex := (⟨aroundV P i j,aroundV_injective P i j hij⟩ : _ ↪ _).trans P.vertex
  edge := ⟨aroundE P i j f,aroundE_injective P i j hij f hf⟩
  first := by
    change P.vertex (aroundV P i j 0) = P.vertex i
    congr 1
  last := by
    change P.vertex (aroundV P i j (Fin.last (aroundLen P i j))) = P.vertex j
    congr 1
    apply Fin.ext
    rw [aroundV_high P i j _ (by change i.val < aroundLen P i j; unfold aroundLen; omega)]
    change P.length-(aroundLen P i j-(i.val+1))=j.val
    unfold aroundLen
    omega
  adjacent := fun k => by
    change G.Joins (aroundE P i j f k) (P.vertex (aroundV P i j k.castSucc))
      (P.vertex (aroundV P i j k.succ))
    rcases lt_trichotomy k.val i.val with h|h|h
    · rw [aroundE_low P i j f k h]
      let b : Fin P.length := ⟨i.val-k.val-1,by omega⟩
      have h₁ : aroundV P i j k.castSucc = b.succ := by
        apply Fin.ext
        rw [aroundV_low P i j _ (by change k.val ≤ i.val; omega)]
        change i.val-k.val=i.val-k.val-1+1
        omega
      have h₂ : aroundV P i j k.succ = b.castSucc := by
        apply Fin.ext
        rw [aroundV_low P i j _ (by change k.val+1 ≤ i.val; omega)]
        change i.val-(k.val+1)=i.val-k.val-1
        omega
      rw [h₁,h₂]
      exact (P.adjacent b).symm
    · rw [aroundE_mid P i j f k h]
      have h₁ : aroundV P i j k.castSucc = 0 := by
        apply Fin.ext
        rw [aroundV_low P i j _ (by change k.val ≤ i.val; omega)]
        change i.val-k.val=0
        omega
      have h₂ : aroundV P i j k.succ = Fin.last P.length := by
        apply Fin.ext
        rw [aroundV_high P i j _ (by change i.val < k.val+1; omega)]
        change P.length-(k.val+1-(i.val+1))=P.length
        omega
      rwa [h₁,h₂,P.first,P.last]
    · rw [aroundE_high P i j f k h]
      let b : Fin P.length := ⟨P.length-(k.val-i.val),by have := P.positive; omega⟩
      have hb := k.isLt
      unfold aroundLen at hb
      have h₁ : aroundV P i j k.castSucc = b.succ := by
        apply Fin.ext
        rw [aroundV_high P i j _ (by change i.val < k.val; omega)]
        change P.length-(k.val-(i.val+1))=P.length-(k.val-i.val)+1
        omega
      have h₂ : aroundV P i j k.succ = b.castSucc := by
        apply Fin.ext
        rw [aroundV_high P i j _ (by change i.val < k.val+1; omega)]
        change P.length-(k.val+1-(i.val+1))=P.length-(k.val-i.val)
        omega
      rw [h₁,h₂]
      exact (P.adjacent b).symm

theorem around_vertices (hij : i < j) (f : E) (hf : f∉P.edges) (hG : G.Joins f s t)
    (k : Fin ((P.around i j hij f hf hG).length+1)) :
    ∃ b : Fin (P.length+1), (P.around i j hij f hf hG).vertex k = P.vertex b :=
  ⟨aroundV P i j k,rfl⟩

theorem around_edges_iff (hij : i < j) (f : E) (hf : f∉P.edges) (hG : G.Joins f s t)
    (e : E) : e∈(P.around i j hij f hf hG).edges ↔
      e = f ∨ ∃ b : Fin P.length, (b.val < i.val ∨ j.val ≤ b.val) ∧ P.edge b = e := by
  constructor
  · intro hm
    obtain ⟨k,hk⟩ := ((P.around i j hij f hf hG).mem_edges e).mp hm
    change aroundE P i j f k = e at hk
    have hlim := k.isLt
    change k.val < aroundLen P i j at hlim
    unfold aroundLen at hlim
    rcases lt_trichotomy k.val i.val with h|h|h
    · rw [aroundE_low P i j f k h] at hk
      exact Or.inr ⟨_,Or.inl (show i.val-k.val-1 < i.val by omega),hk⟩
    · rw [aroundE_mid P i j f k h] at hk
      exact Or.inl hk.symm
    · rw [aroundE_high P i j f k h] at hk
      exact Or.inr ⟨_,Or.inr (show j.val ≤ P.length-(k.val-i.val) by omega),hk⟩
  · intro hm
    apply ((P.around i j hij f hf hG).mem_edges e).mpr
    rcases hm with he|⟨b,hb,hbe⟩
    · let k : Fin (aroundLen P i j) := ⟨i.val,by unfold aroundLen; omega⟩
      exact ⟨k,(aroundE_mid P i j f k rfl).trans he.symm⟩
    · rcases hb with hb|hb
      · let k : Fin (aroundLen P i j) := ⟨i.val-b.val-1,by unfold aroundLen; omega⟩
        refine ⟨k,?_⟩
        change aroundE P i j f k = e
        rw [aroundE_low P i j f k (by change i.val-b.val-1 < i.val; omega)]
        convert hbe using 2
        apply Fin.ext
        change i.val-(i.val-b.val-1)-1=b.val
        omega
      · let k : Fin (aroundLen P i j) := ⟨i.val+(P.length-b.val),by unfold aroundLen; omega⟩
        refine ⟨k,?_⟩
        change aroundE P i j f k = e
        rw [aroundE_high P i j f k (by change i.val < i.val+(P.length-b.val); omega)]
        convert hbe using 2
        apply Fin.ext
        change P.length-(i.val+(P.length-b.val)-i.val)=b.val
        omega

open BinaryCycles

private theorem around_indicator_on (hij : i < j) (f : E) (hf : f∉P.edges)
    (hG : G.Joins f s t) (b : Fin P.length) :
    indicator (P.around i j hij f hf hG).edges (P.edge b) =
      if b.val < i.val ∨ j.val ≤ b.val then 1 else 0 := by
  have hn : P.edge b ≠ f := fun hh => hf ((P.mem_edges f).mpr ⟨b,hh⟩)
  have he : P.edge b ∈ (P.around i j hij f hf hG).edges ↔ b.val < i.val ∨ j.val ≤ b.val := by
    rw [around_edges_iff]
    constructor
    · rintro (hh|⟨v,hv,heq⟩)
      · exact (hn hh).elim
      · rwa [P.edge.injective heq] at hv
    · exact fun h => Or.inr ⟨b,h,rfl⟩
  simp [indicator,he]

private theorem three_arcs_scalar {a b c k : ℕ} (hab : a<b) (hbc : b<c) :
    (if k<a ∨ b≤k then (1:F₂) else 0) +
    (if k<a ∨ c≤k then (1:F₂) else 0) +
    (if k<b ∨ c≤k then (1:F₂) else 0) = 1 := by
  by_cases h₁ : k<a
  · simp [h₁,show k<b by omega,TripodRank.add_self_char_two]
  by_cases h₂ : k<b
  · simp [h₁,h₂,show ¬ b≤k by omega,show ¬ c≤k by omega]
  by_cases h₃ : k<c
  · simp [h₁,h₂,show b≤k by omega,show ¬ c≤k by omega]
  · simp [h₁,h₂,show b≤k by omega,show c≤k by omega,TripodRank.add_self_char_two]

/-- At three distinct positions, the sum modulo two of the three complementary
arcs through the closing edge is exactly the original cycle's edge indicator. -/
theorem around_three_xor (k : Fin (P.length+1)) (hij : i<j) (hjk : j<k)
    (f : E) (hf : f∉P.edges) (hG : G.Joins f s t) :
    indicator (P.around i j hij f hf hG).edges +
    indicator (P.around i k (lt_trans hij hjk) f hf hG).edges +
    indicator (P.around j k hjk f hf hG).edges = indicator (insert f P.edges) := by
  funext e
  simp only [Pi.add_apply]
  by_cases he : e=f
  · subst e
    have hai := (around_edges_iff P i j hij f hf hG f).mpr (Or.inl rfl)
    have hak := (around_edges_iff P i k (lt_trans hij hjk) f hf hG f).mpr (Or.inl rfl)
    have haj := (around_edges_iff P j k hjk f hf hG f).mpr (Or.inl rfl)
    simp [indicator,hai,hak,haj,TripodRank.add_self_char_two]
  by_cases hm : e∈P.edges
  · obtain ⟨b,rfl⟩ := (P.mem_edges e).mp hm
    rw [around_indicator_on,around_indicator_on,around_indicator_on]
    rw [show indicator (insert f P.edges) (P.edge b) = 1 by
      simp [indicator,hm]]
    exact three_arcs_scalar hij hjk
  · have hh (a b : Fin (P.length+1)) (hab : a < b) : e∉(P.around a b hab f hf hG).edges := by
      rw [around_edges_iff]
      rintro (h|⟨v,_,h⟩)
      · exact he h
      · exact hm ((P.mem_edges e).mpr ⟨v,h⟩)
    simp [indicator,hh,hm,he]

/-- Vertex support including both ends. -/
def Visits (x : V) : Prop := ∃ k, P.vertex k = x

theorem visits_cases {x : V} (h : P.Visits x) : x=s ∨ x=t ∨ P.Interior x := by
  obtain ⟨i,hi⟩ := h
  by_cases h0 : i=0
  · exact Or.inl (hi.symm.trans (h0 ▸ P.first))
  by_cases hl : i=Fin.last P.length
  · exact Or.inr (Or.inl (hi.symm.trans (hl ▸ P.last)))
  exact Or.inr (Or.inr ⟨i,h0,hl,hi⟩)

theorem visits_first : P.Visits s := ⟨0,P.first⟩
theorem visits_last : P.Visits t := ⟨Fin.last P.length,P.last⟩

theorem visits_of_interior {x : V} (h : P.Interior x) : P.Visits x := by
  obtain ⟨i,_,_,hi⟩ := h
  exact ⟨i,hi⟩

@[simp] theorem reverse_visits (x : V) : P.reverse.Visits x ↔ P.Visits x := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i.rev,hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i.rev,by change P.vertex i.rev.rev=x; simpa using hi⟩

@[simp] theorem adjust_visits {a b : V} (ha : s=a) (hb : t=b) (x : V) :
    (P.adjust ha hb).Visits x ↔ P.Visits x := by subst a; subst b; rfl

theorem onlyJoin_of_common {b c a : V} (A : G.Path a b) (B : G.Path b c)
    (h : ∀ x, A.Visits x → B.Visits x → x=b) : A.OnlyJoin B := by
  intro i j he
  have hh := h (A.vertex i) ⟨i,rfl⟩ ⟨j,he.symm⟩
  exact ⟨A.vertex.injective (hh.trans A.last.symm),
    B.vertex.injective (he.symm.trans (hh.trans B.first.symm))⟩

theorem disjoint_edges_of_common {a b c d : V} (A : G.Path a b) (B : G.Path c d) (x : V)
    (h : ∀ z, A.Visits z → B.Visits z → z=x) : Disjoint A.edges B.edges := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨i,hi⟩ := (A.mem_edges e).mp ha
  have h₁ : G.Incident e (A.vertex i.castSucc) := hi ▸ (A.adjacent i).incident_left
  have h₂ : G.Incident e (A.vertex i.succ) := hi ▸ (A.adjacent i).incident_right
  have hv := (h _ ⟨i.castSucc,rfl⟩ (B.incident_vertex hb h₁)).trans
    (h _ ⟨i.succ,rfl⟩ (B.incident_vertex hb h₂)).symm
  have he := congrArg Fin.val (A.vertex.injective hv)
  change i.val=i.val+1 at he
  omega

theorem append_visits {a b c : V} (A : G.Path a b) (B : G.Path b c)
    (hj : A.OnlyJoin B) (hd : Disjoint A.edges B.edges) {x : V}
    (h : (A.appendDisjoint B hj hd).Visits x) : A.Visits x ∨ B.Visits x := by
  rcases (A.appendDisjoint B hj hd).visits_cases h with rfl|rfl|hi
  · exact Or.inl A.visits_first
  · exact Or.inr B.visits_last
  · rcases (A.appendDisjoint_interior B hj hd _).mp hi with h|rfl|h
    · exact Or.inl (A.visits_of_interior h)
    · exact Or.inl A.visits_last
    · exact Or.inr (B.visits_of_interior h)

theorem around_visits (hij : i<j) (f : E) (hf : f∉P.edges) (hG : G.Joins f s t)
    {x : V} (h : (P.around i j hij f hf hG).Visits x) : P.Visits x := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨b,hb⟩ := P.around_vertices i j hij f hf hG k
  exact ⟨b,hb.symm.trans hk⟩

variable {i j}
 (hij : i<j) (f : E) (hf : f∉P.edges) (hG : G.Joins f s t)
 {c d : V} (A : G.Path (P.vertex i) c) (B : G.Path (P.vertex j) d)
 (hA : ∀ x, A.Visits x → P.Visits x → x=P.vertex i)
 (hB : ∀ x, B.Visits x → P.Visits x → x=P.vertex j)
 (hAB : ∀ x, A.Visits x → ¬ B.Visits x)

include hA in
private theorem bridge_join_left : A.reverse.OnlyJoin (P.around i j hij f hf hG) := by
  apply onlyJoin_of_common
  intro x hx hy
  exact hA x ((A.reverse_visits x).mp hx) (P.around_visits i j hij f hf hG hy)

include hA in
private theorem bridge_dis_left : Disjoint A.reverse.edges (P.around i j hij f hf hG).edges := by
  apply disjoint_edges_of_common _ _ (P.vertex i)
  intro x hx hy
  exact hA x ((A.reverse_visits x).mp hx) (P.around_visits i j hij f hf hG hy)

private def bridgeLeft : G.Path c (P.vertex j) :=
  A.reverse.appendDisjoint (P.around i j hij f hf hG)
    (bridge_join_left P hij f hf hG A hA) (bridge_dis_left P hij f hf hG A hA)

include hB hAB in
private theorem bridge_common_right (x : V)
    (hx : (bridgeLeft P hij f hf hG A hA).Visits x) (hy : B.Visits x) : x=P.vertex j := by
  rcases append_visits _ _ _ _ hx with h|h
  · exact (hAB x ((A.reverse_visits x).mp h) hy).elim
  · exact hB x hy (P.around_visits i j hij f hf hG h)

/-- A genuine label-to-label path from two disjoint exits and their closing-edge arc. -/
def bridge : G.Path c d :=
  (bridgeLeft P hij f hf hG A hA).appendDisjoint B
    (onlyJoin_of_common _ _ (bridge_common_right P hij f hf hG A B hA hB hAB))
    (disjoint_edges_of_common _ _ (P.vertex j) (bridge_common_right P hij f hf hG A B hA hB hAB))

theorem bridge_edges :
    (bridge P hij f hf hG A B hA hB hAB).edges =
      (A.edges ∪ (P.around i j hij f hf hG).edges) ∪ B.edges := by
  unfold bridge
  rw [appendDisjoint_edges]
  unfold bridgeLeft
  rw [appendDisjoint_edges,reverse_edges]

theorem bridge_indicator :
    indicator (bridge P hij f hf hG A B hA hB hAB).edges =
      indicator A.edges + indicator (P.around i j hij f hf hG).edges + indicator B.edges := by
  unfold bridge
  rw [appendDisjoint_edges, indicator_union_disjoint
    (disjoint_edges_of_common _ _ (P.vertex j) (bridge_common_right P hij f hf hG A B hA hB hAB))]
  unfold bridgeLeft
  rw [appendDisjoint_edges, indicator_union_disjoint (bridge_dis_left P hij f hf hG A hA),reverse_edges]

theorem bridge_interior_clean (Good : V → Prop)
    (hP : ∀ x, P.Visits x → Good x)
    (hAg : ∀ x, A.Interior x → Good x) (hBg : ∀ x, B.Interior x → Good x)
    {x : V} (hx : (bridge P hij f hf hG A B hA hB hAB).Interior x) : Good x := by
  rcases (appendDisjoint_interior _ _ _ _ _).mp hx with h|h|h
  · rcases (appendDisjoint_interior _ _ _ _ _).mp h with h|h|h
    · exact hAg x ((A.reverse_interior x).mp h)
    · exact hP x ⟨i,h.symm⟩
    · exact hP x (P.around_visits i j hij f hf hG ((P.around i j hij f hf hG).visits_of_interior h))
  · exact hP x ⟨j,h.symm⟩
  · exact hBg x h

/-- Three actual pairwise disjoint exits, chosen by vertex-deletion connectivity,
give three external paths through the closing edge with the exact cycle as their
binary sum. Edge labels on the exits are completely unconstrained. -/
theorem native_three_bridges [Fintype V] [Fintype E] {L : Finset V}
    (hL : 3 ≤ L.card) (hP : 3 ≤ P.length+1)
    (hPL : ∀ x, P.Visits x → x∉L)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X →
      UnitRouting.Split.ConnectsWithout G X a b)
    (f : E) (hf : f∉P.edges) (hG : G.Joins f s t) :
    ∃ (l₀ l₁ l₂ : V) (Q₀₁ : G.Path l₀ l₁) (Q₀₂ : G.Path l₀ l₂) (Q₁₂ : G.Path l₁ l₂),
      l₀∈L ∧ l₁∈L ∧ l₂∈L ∧
      (∀ x, Q₀₁.Interior x → x∉L) ∧ (∀ x, Q₀₂.Interior x → x∉L) ∧
      (∀ x, Q₁₂.Interior x → x∉L) ∧
      f∈Q₀₁.edges ∧ f∈Q₀₂.edges ∧ f∈Q₁₂.edges ∧
      indicator Q₀₁.edges + indicator Q₀₂.edges + indicator Q₁₂.edges =
        indicator (insert f P.edges) := by
  let K : Finset V := Finset.univ.map P.vertex
  have hK (x : V) : x∈K ↔ P.Visits x := by simp [K,Visits]
  have hKL : Disjoint K L := Finset.disjoint_left.mpr fun x hx => hPL x ((hK x).mp hx)
  have hcK : 3 ≤ K.card := by simpa [K] using hP
  obtain ⟨exit,hclean,hdis⟩ :=
    UnitRouting.Split.native_paths_of_deletion_connectivity hKL hcK hL hc
  let pos : Fin 3 → Fin (P.length+1) := fun i =>
    Classical.choose ((hK (exit i).1).mp (exit i).1.property)
  have hpos (i : Fin 3) : P.vertex (pos i) = (exit i).1 :=
    Classical.choose_spec ((hK (exit i).1).mp (exit i).1.property)
  have hposinj : Function.Injective pos := by
    intro i j heq
    by_contra hn
    have hh := (hpos i).symm.trans ((congrArg P.vertex heq).trans (hpos j))
    exact hdis i j hn _ ⟨0,(exit i).2.2.first⟩ ⟨0,(exit j).2.2.first.trans hh.symm⟩
  let I : Finset (Fin (P.length+1)) := Finset.univ.map ⟨pos,hposinj⟩
  have hI : I.card=3 := by simp [I]
  let ord := I.orderEmbOfFin hI
  have hpre (i : Fin 3) : ∃ j : Fin 3, pos j = ord i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (I.orderEmbOfFin_mem hI i)
    exact ⟨j,hj⟩
  let pull (i : Fin 3) : Fin 3 := Classical.choose (hpre i)
  have hpull (i : Fin 3) : pos (pull i) = ord i := Classical.choose_spec (hpre i)
  have hpullinj : Function.Injective pull := by
    intro i j h
    exact ord.injective ((hpull i).symm.trans ((congrArg pos h).trans (hpull j)))
  let l (i : Fin 3) : V := (exit (pull i)).2.1
  let route (i : Fin 3) : G.Path (P.vertex (ord i)) (l i) :=
    ((exit (pull i)).2.2).adjust
      ((hpos (pull i)).symm.trans (congrArg P.vertex (hpull i))) rfl
  have hvisit (i : Fin 3) (x : V) : (route i).Visits x ↔ (exit (pull i)).Uses x := by
    exact adjust_visits _ _ _ _
  have hcur (i : Fin 3) (x : V) (hx : (route i).Visits x) (hP' : P.Visits x) :
      x=P.vertex (ord i) := by
    rcases (route i).visits_cases hx with he|he|he
    · exact he
    · exact (hPL x hP' (he.symm ▸ (exit (pull i)).2.1.property)).elim
    · have h' := (Graph.Path.adjust_interior _ _ _ _).mp he
      exact ((hclean (pull i) _ h').1 ((hK x).mpr hP')).elim
  have hre (i j : Fin 3) (hn : i ≠ j) (x : V) :
      (route i).Visits x → ¬ (route j).Visits x := by
    intro hi hj
    exact hdis _ _ (fun h => hn (hpullinj h)) x ((hvisit i x).mp hi) ((hvisit j x).mp hj)
  have hreg (i : Fin 3) (x : V) (hx : (route i).Interior x) : x∉L :=
    (hclean (pull i) _ ((Graph.Path.adjust_interior _ _ _ _).mp hx)).2
  have h01 : ord 0 < ord 1 := ord.strictMono (by decide)
  have h02 : ord 0 < ord 2 := ord.strictMono (by decide)
  have h12 : ord 1 < ord 2 := ord.strictMono (by decide)
  let Q₀₁ := bridge P h01 f hf hG (route 0) (route 1) (hcur 0) (hcur 1) (hre 0 1 (by decide))
  let Q₀₂ := bridge P h02 f hf hG (route 0) (route 2) (hcur 0) (hcur 2) (hre 0 2 (by decide))
  let Q₁₂ := bridge P h12 f hf hG (route 1) (route 2) (hcur 1) (hcur 2) (hre 1 2 (by decide))
  have hfQ (i j : Fin 3) (hij : ord i < ord j) (hne : i ≠ j) :
      f∈(bridge P hij f hf hG (route i) (route j) (hcur i) (hcur j) (hre i j hne)).edges := by
    rw [bridge_edges]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ((P.around_edges_iff _ _ hij f hf hG f).mpr
      (Or.inl rfl)))
  refine ⟨l 0,l 1,l 2,Q₀₁,Q₀₂,Q₁₂,(exit (pull 0)).2.1.property,(exit (pull 1)).2.1.property,
    (exit (pull 2)).2.1.property,?_,?_,?_,hfQ 0 1 h01 (by decide),hfQ 0 2 h02 (by decide),
    hfQ 1 2 h12 (by decide),?_⟩
  · intro x hx
    exact bridge_interior_clean P h01 f hf hG _ _ _ _ _ (fun x => x∉L) hPL (hreg 0) (hreg 1) hx
  · intro x hx
    exact bridge_interior_clean P h02 f hf hG _ _ _ _ _ (fun x => x∉L) hPL (hreg 0) (hreg 2) hx
  · intro x hx
    exact bridge_interior_clean P h12 f hf hG _ _ _ _ _ (fun x => x∉L) hPL (hreg 1) (hreg 2) hx
  · rw [show Q₀₁ = _ by rfl,show Q₀₂ = _ by rfl,show Q₁₂ = _ by rfl,
      bridge_indicator,bridge_indicator,bridge_indicator]
    calc
      _ = (indicator (route 0).edges + indicator (route 0).edges) +
          (indicator (route 1).edges + indicator (route 1).edges) +
          (indicator (route 2).edges + indicator (route 2).edges) +
          (indicator (P.around _ _ h01 f hf hG).edges +
           indicator (P.around _ _ h02 f hf hG).edges +
           indicator (P.around _ _ h12 f hf hG).edges) := by ac_rfl
      _ = _ := by
        simp only [TripodRank.add_self_char_two,zero_add]
        exact P.around_three_xor _ _ _ h01 h12 f hf hG

end
end Kuratowski.Graph.Path

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
universe u v e w
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
open BinaryCycles

def insideFullPath {s t : U} (P : D.inside.Path s t) :
    (full D).Path (.inl s) (.inl t) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans Function.Embedding.inl
  edge := P.edge.trans Function.Embedding.inl
  first := congrArg Sum.inl P.first
  last := congrArg Sum.inl P.last
  adjacent := fun i => by
    rcases P.adjacent i with h|h
    · exact Or.inl (congrArg (fun (t : U × U) => ((Sum.inl t.1 : U ⊕ C),(Sum.inl t.2 : U ⊕ C))) h)
    · exact Or.inr (congrArg (fun (t : U × U) => ((Sum.inl t.1 : U ⊕ C),(Sum.inl t.2 : U ⊕ C))) h)

@[simp] theorem insideFullPath_edges {s t : U} (P : D.inside.Path s t) :
    (insideFullPath D P).edges = P.edges.map Function.Embedding.inl := by
  change Finset.univ.map (P.edge.trans Function.Embedding.inl) = _
  rw [Graph.Path.edges,Finset.map_map]

/-- Pull a set of full-edge IDs back to real interior-and-leg coordinates. -/
def realPart (S : Finset (FullEdge (C:=C) (E:=E) (F:=F))) : Finset (E ⊕ F) :=
  S.preimage (expandMerged (C:=C)) (expandMerged (C:=C)).injective.injOn

@[simp] theorem realPart_mem (S : Finset (FullEdge (C:=C) (E:=E) (F:=F))) (j : E ⊕ F) :
    j∈realPart S ↔ (expandMerged (C:=C)) j ∈ S := Finset.mem_preimage

@[simp] theorem realPart_indicator (S : Finset (FullEdge (C:=C) (E:=E) (F:=F))) (j : E ⊕ F) :
    indicator (realPart S) j = indicator S ((expandMerged (C:=C)) j) := by
  simp [indicator]

theorem realPart_map (S : Finset (FullEdge (C:=C) (E:=E) (F:=F)))
    (h : ∀ j∈S, ∃ i : E ⊕ F, (expandMerged (C:=C)) i = j) :
    (realPart S).map (expandMerged (C:=C)) = S := by
  ext j
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
    exact (realPart_mem S i).mp hi
  · intro hj
    obtain ⟨i,hi⟩ := h j hj
    exact Finset.mem_map.mpr ⟨i,(realPart_mem S i).mpr (hi.symm ▸ hj),hi⟩

theorem external_edge_real {c d : C} (Q : (full D).Path (.inr c) (.inr d))
    (hQ : ∀ x, Q.Interior x → ∃ u, x = .inl u)
    (f : E) (hf : (.inl f : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges) :
    ∀ j∈Q.edges, ∃ i : E ⊕ F, (expandMerged (C:=C)) i = j := by
  intro j hj
  cases j with
  | inl e => exact ⟨.inl e,rfl⟩
  | inr j =>
    cases j with
    | inl l => exact ⟨.inr l,rfl⟩
    | inr j =>
      obtain ⟨k,hk⟩ := (Q.mem_edges _).mp hj
      have hh := Q.adjacent k
      rw [hk] at hh
      have hside (i : Fin (Q.length+1)) (h : ∃ c : C, Q.vertex i = .inr c) :
          i = 0 ∨ i = Fin.last Q.length := by
        by_cases h0 : i=0
        · exact Or.inl h0
        by_cases h1 : i=Fin.last Q.length
        · exact Or.inr h1
        obtain ⟨x,hx⟩ := h
        obtain ⟨u,hu⟩ := hQ (.inr x) ⟨i,h0,h1,hx⟩
        contradiction
      have ha : ∃ c : C, Q.vertex k.castSucc = .inr c := by
        rcases hh with hh|hh
        · exact ⟨j.val.1,(congrArg Prod.fst hh).symm⟩
        · exact ⟨j.val.2,(congrArg Prod.snd hh).symm⟩
      have hb : ∃ c : C, Q.vertex k.succ = .inr c := by
        rcases hh with hh|hh
        · exact ⟨j.val.2,(congrArg Prod.snd hh).symm⟩
        · exact ⟨j.val.1,(congrArg Prod.fst hh).symm⟩
      have hN : Q.length=1 := by
        have hI := k.isLt
        rcases hside k.castSucc ha with h₁|h₁ <;> rcases hside k.succ hb with h₂|h₂
        all_goals
          have h₁ := congrArg Fin.val h₁
          have h₂ := congrArg Fin.val h₂
          simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last] at h₁ h₂
          omega
      obtain ⟨i,hi⟩ := (Q.mem_edges (.inl f)).mp hf
      have hki : i=k := by apply Fin.ext; have hi := i.isLt; have hk := k.isLt; omega
      rw [hki,hk] at hi
      contradiction

/-- Real edge indicators of actual different-label paths through a prescribed
interior edge. A support retains every original edge identity. -/
def InternalTrace (f : E) : Set ((E ⊕ F) → F₂) :=
  {z | ∃ (c d : C) (Q : (full D).Path (.inr c) (.inr d)),
    (∀ x, Q.Interior x → ∃ u, x=.inl u) ∧
    (.inl f : FullEdge (C:=C) (E:=E) (F:=F))∈Q.edges ∧
    z = indicator (realPart Q.edges)}

def internalCoordinates : (E → F₂) →ₗ[F₂] ((E ⊕ F) → F₂) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' x y := by funext j; cases j <;> simp
  map_smul' c x := by funext j; cases j <;> simp

theorem internalCoordinates_indicator (S : Finset E) :
    internalCoordinates (F:=F) (indicator S) =
      indicator (S.map Function.Embedding.inl : Finset (E ⊕ F)) := by
  funext j
  cases j with
  | inl e => simp [internalCoordinates,indicator]
  | inr l => simp [internalCoordinates,indicator]

theorem c3_1_fixed_cycle [Fintype U] [Fintype C] [Fintype E] [Fintype F]
    (hG : D.inside.IsSimple) (conn : FullConnection D) (hC : 3 ≤ Fintype.card C)
    (f : E) (P : D.inside.Path (D.inside.ends f).1 (D.inside.ends f).2) (hf : f∉P.edges) :
    internalCoordinates (F:=F) (indicator (insert f P.edges)) ∈
      Submodule.span F₂ (InternalTrace D f) := by
  let R := insideFullPath D P
  let L : Finset (U ⊕ C) := (Finset.univ : Finset C).map Function.Embedding.inr
  have hL : 3 ≤ L.card := by simpa [L] using hC
  have hPL (x : U ⊕ C) (hx : R.Visits x) : x∉L := by
    obtain ⟨i,rfl⟩ := hx
    change (.inl (P.vertex i) : U ⊕ C)∉L
    simp [L]
  have hconn (X : Finset (U ⊕ C)) (hX : X.card<3) (a b : U ⊕ C) (ha : a∉X) (hb : b∉X) :
      UnitRouting.Split.ConnectsWithout (full D) X a b := by
    by_cases h : a=b
    · exact Or.inl ⟨h,ha⟩
    · exact Or.inr (conn.avoiding X (by omega) a b h ha hb)
  have hR : 3 ≤ R.length+1 := by
    change 3 ≤ P.length+1
    have hh := P.positive
    by_contra hn
    have hlen : P.length=1 := by omega
    let i : Fin P.length := ⟨0,hh⟩
    have hi₀ : i.castSucc=0 := Fin.ext rfl
    have hi₁ : i.succ=Fin.last P.length := Fin.ext (by change 1=P.length; omega)
    have h := P.adjacent i
    rw [hi₀,hi₁,P.first,P.last] at h
    exact hf ((P.mem_edges f).mpr ⟨i,hG.2 h⟩)
  have hfR : (.inl f : FullEdge (C:=C) (E:=E) (F:=F))∉R.edges := by simpa [R] using hf
  have hj : (full D).Joins (.inl f) (.inl (D.inside.ends f).1) (.inl (D.inside.ends f).2) :=
    Or.inl rfl
  obtain ⟨l₀,l₁,l₂,Q₀₁,Q₀₂,Q₁₂,hl₀,hl₁,hl₂,hint₀₁,hint₀₂,hint₁₂,hf₀₁,hf₀₂,hf₁₂,hxor⟩ :=
    R.native_three_bridges hL hR hPL hconn (.inl f) hfR hj
  have memLabel (x : U ⊕ C) (h : x∈L) : ∃ c : C, x=.inr c := by
    obtain ⟨c,_,he⟩ := Finset.mem_map.mp h
    exact ⟨c,he.symm⟩
  have noLabel (x : U ⊕ C) (h : x∉L) : ∃ u : U, x=.inl u := by
    cases x with
    | inl u => exact ⟨u,rfl⟩
    | inr c => exact (h (Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩)).elim
  obtain ⟨c₀,rfl⟩ := memLabel _ hl₀
  obtain ⟨c₁,rfl⟩ := memLabel _ hl₁
  obtain ⟨c₂,rfl⟩ := memLabel _ hl₂
  let M := Submodule.span F₂ (InternalTrace D f)
  have h01 : indicator (realPart Q₀₁.edges) ∈ M :=
    Submodule.subset_span ⟨c₀,c₁,Q₀₁,fun x h => noLabel x (hint₀₁ x h),hf₀₁,rfl⟩
  have h02 : indicator (realPart Q₀₂.edges) ∈ M :=
    Submodule.subset_span ⟨c₀,c₂,Q₀₂,fun x h => noLabel x (hint₀₂ x h),hf₀₂,rfl⟩
  have h12 : indicator (realPart Q₁₂.edges) ∈ M :=
    Submodule.subset_span ⟨c₁,c₂,Q₁₂,fun x h => noLabel x (hint₁₂ x h),hf₁₂,rfl⟩
  have hsum : internalCoordinates (F:=F) (indicator (insert f P.edges)) =
      indicator (realPart Q₀₁.edges) + indicator (realPart Q₀₂.edges) + indicator (realPart Q₁₂.edges) := by
    funext j
    simp only [Pi.add_apply,realPart_indicator]
    have h := congrFun hxor ((expandMerged (C:=C)) j)
    simp only [Pi.add_apply] at h
    have h' : indicator Q₀₁.edges ((expandMerged (C:=C)) j) +
        indicator Q₀₂.edges ((expandMerged (C:=C)) j) +
        indicator Q₁₂.edges ((expandMerged (C:=C)) j) =
        indicator (insert (.inl f) R.edges) ((expandMerged (C:=C)) j) := by
      let X := FullEdge (C:=C) (E:=E) (F:=F)
      let x : X := expandMerged j
      let a : DecidableEq X := Classical.decEq X
      let b : DecidableEq X := instDecidableEqSum
      have hb (S : Finset X) : @indicator X a S x = @indicator X b S x := by
        rw [show a=b from Subsingleton.elim _ _]
      have hr : @Insert.insert X (Finset X) (@Finset.instInsert X a) (.inl f) R.edges = @Insert.insert X (Finset X) (@Finset.instInsert X b) (.inl f) R.edges := by
        rw [show a=b from Subsingleton.elim _ _]
      change @indicator X a Q₀₁.edges x + @indicator X a Q₀₂.edges x +
        @indicator X a Q₁₂.edges x = @indicator X a (@Insert.insert X (Finset X) (@Finset.instInsert X a) (.inl f) R.edges) x at h
      rw [hb,hb,hb,hb,hr] at h
      exact h
    refine Eq.trans ?_ h'.symm
    rw [show R.edges = P.edges.map Function.Embedding.inl by simp [R],internalCoordinates_indicator]
    cases j with
    | inl e =>
      change _ = indicator _ (.inl e : FullEdge (C:=C) (E:=E) (F:=F))
      simp [indicator]
    | inr l =>
      change _ = indicator _ (.inr (.inl l) : FullEdge (C:=C) (E:=E) (F:=F))
      simp [indicator]
  rw [hsum]
  exact M.add_mem (M.add_mem h01 h02) h12

theorem internalTrace_in_cycle [DecidableEq U] [Fintype (E ⊕ F)] (f : E)
    {z : (E ⊕ F) → F₂} (hz : z∈InternalTrace D f) : z∈cycle (merged D) := by
  obtain ⟨c,d,Q,hQ,hf,rfl⟩ := hz
  have hSupport := realPart_map Q.edges (external_edge_real D Q hQ f hf)
  change boundary (merged D) (indicator (realPart Q.edges)) = 0
  rw [boundary_indicator]
  calc
    _ = ∑ e ∈ Q.edges, mappedDir D e := by
      conv_rhs => rw [← hSupport,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      exact (mappedDir_of_merged D e).symm
    _ = ∑ i : Fin Q.length,
        (atom (contract (Q.vertex i.castSucc)) + atom (contract (Q.vertex i.succ))) := by
      rw [Graph.Path.edges,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      exact mappedDir_joins D _ (Q.adjacent i)
    _ = 0 := by
      have h := sum_path_endpoints
        (W := Option U → F₂) TripodRank.add_self_char_two
        (fun i : Fin (Q.length+1) => atom (contract (Q.vertex i)))
      rw [Q.first,Q.last] at h
      exact h.trans (TripodRank.add_self_char_two _)

/-- Within a two-connected interior, all internal cycle vectors are already covered
by actual traces through any given edge. The foot projection is a separate step. -/
theorem c3_1_inside_cycles [DecidableEq U] [de : DecidableEq E] [Fintype U] [Fintype C]
    [Fintype E] [Fintype F] (hG : D.inside.IsSimple) (conn : FullConnection D)
    (hC : 3 ≤ Fintype.card C) (f : E) (hV : Graph.OpenEar.VertexConnection D.inside)
    (x : U) (hx₁ : x≠(D.inside.ends f).1) (hx₂ : x≠(D.inside.ends f).2) :
    (cycle D.inside).map (internalCoordinates (F:=F)) ≤
      Submodule.span F₂ (InternalTrace D f) := by
  rw [← Graph.OpenEar.cycles_of_vertexConnection_third f hG.1 hV x hx₁ hx₂]
  unfold fixedEdgeCycles
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  have hd : de = Classical.decEq E := Subsingleton.elim _ _
  subst de
  exact c3_1_fixed_cycle D hG conn hC f P hP

end
end Kuratowski.LabelContraction
#print axioms Kuratowski.Graph.Path.native_three_bridges
#print axioms Kuratowski.LabelContraction.external_edge_real
#print axioms Kuratowski.LabelContraction.c3_1_fixed_cycle
#print axioms Kuratowski.LabelContraction.internalTrace_in_cycle
#print axioms Kuratowski.LabelContraction.c3_1_inside_cycles

