import ShortExpand

/-! Exact path decoding from the physical edge set of a three-arm tree.
The graph can have loops or parallel edges elsewhere; no property of
edges outside the supplied trace is used. -/
namespace Kuratowski
open Classical
noncomputable section

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

namespace Graph.Path
variable {s t : V} (P : G.Path s t)

def cutPrefix (i : Fin P.length) (x : V) : Prop :=
  ∃ j : Fin (P.length+1), j.val ≤ i.val ∧ P.vertex j = x

theorem prefix_at (i : Fin P.length) (j : Fin (P.length+1)) :
    P.cutPrefix i (P.vertex j) ↔ j.val ≤ i.val := by
  constructor
  · rintro ⟨k,hk,h⟩
    rwa [P.vertex.injective h] at hk
  · exact fun h => ⟨j,h,rfl⟩

theorem prefix_start (i : Fin P.length) : P.cutPrefix i s :=
  ⟨0,Nat.zero_le _,P.first⟩

theorem prefix_forbids_finish (i : Fin P.length) : ¬ P.cutPrefix i t := by
  intro hi
  have hh : P.cutPrefix i (P.vertex (Fin.last P.length)) := P.last.symm ▸ hi
  have hp := (P.prefix_at i (Fin.last P.length)).mp hh
  have hh := i.isLt
  simp only [Fin.val_last] at hp
  omega

theorem prefix_preserved (i : Fin P.length) {e : E}
    (he : e ∈ P.edges) (hne : e ≠ P.edge i) :
    P.cutPrefix i (G.ends e).1 ↔ P.cutPrefix i (G.ends e).2 := by
  obtain ⟨j,rfl⟩ := (P.mem_edges e).mp he
  have hj : j.val ≠ i.val := fun h => hne (congrArg P.edge (Fin.ext h))
  rcases P.adjacent j with h | h <;> rw [h] <;> simp only [P.prefix_at,Fin.val_castSucc,Fin.val_succ] <;> omega

/-- If all available steps except one preserve a cut, and a walk's
endpoints are on opposite sides, that exceptional physical edge occurs. -/
theorem must_use (C : V → Prop) (hs : C s) (ht : ¬C t) (e : E)
    (preserve : ∀ f ∈ P.edges, f ≠ e → (C (G.ends f).1 ↔ C (G.ends f).2)) :
    e ∈ P.edges := by
  by_contra hn
  have allv (i : Fin (P.length+1)) : C (P.vertex i) := by
    induction i using Fin.induction with
    | zero => rw [P.first]; exact hs
    | succ i ih =>
      have hi := preserve (P.edge i) ((P.mem_edges _).mpr ⟨i,rfl⟩)
        (fun h => hn ((P.mem_edges _).mpr ⟨i,h⟩))
      rcases P.adjacent i with he|he
      · rw [he] at hi
        exact hi.mp ih
      · rw [he] at hi
        exact hi.mpr ih
  exact ht (P.last ▸ allv (Fin.last P.length))

theorem same_end_subset_eq {Q : G.Path s t} (sub : Q.edges ⊆ P.edges) :
    Q.edges = P.edges := by
  apply Finset.Subset.antisymm sub
  intro e he
  obtain ⟨i,rfl⟩ := (P.mem_edges e).mp he
  exact Q.must_use (P.cutPrefix i) (P.prefix_start i) (P.prefix_forbids_finish i) _
    (fun f hf hn => P.prefix_preserved i (sub hf) hn)

end Graph.Path

/-- Three actual pairwise internally disjoint simple arms with the
same end, and no contact with each other's leaf. -/
structure Tripod (G : Graph V E) (leaf : Fin 3 → V) (middle : V) where
  arm : ∀ i, G.Path (leaf i) middle
  onlyCenter : ∀ i j, i ≠ j → ∀ u v, (arm i).vertex u = (arm j).vertex v →
    u = Fin.last (arm i).length ∧ v = Fin.last (arm j).length
  separated : ∀ i j, i ≠ j → Disjoint (arm i).edges (arm j).edges

namespace Tripod
variable {leaf : Fin 3 → V} {middle : V} (T : Tripod G leaf middle)

def trace : Finset E := Finset.univ.biUnion (fun i => (T.arm i).edges)

theorem mem_trace (e : E) : e∈T.trace ↔ ∃ i, e∈(T.arm i).edges := by simp [trace]

theorem arm_in_trace (i : Fin 3) : (T.arm i).edges ⊆ T.trace :=
  fun _ h => (T.mem_trace _).mpr ⟨i,h⟩

theorem joinOnly {i j : Fin 3} (h : i ≠ j) :
    (T.arm i).OnlyJoin (T.arm j).reverse := by
  intro u v he
  change (T.arm i).vertex u = (T.arm j).vertex v.rev at he
  obtain ⟨a,b⟩ := T.onlyCenter i j h u v.rev he
  refine ⟨a,?_⟩
  change Fin ((T.arm j).length+1) at v
  apply Fin.ext
  have hh := congrArg Fin.val b
  change (T.arm j).length+1-(v.val+1) = (T.arm j).length at hh
  change v.val = 0
  omega

def between {i j : Fin 3} (h : i ≠ j) : G.Path (leaf i) (leaf j) :=
  (T.arm i).appendDisjoint (T.arm j).reverse (T.joinOnly h)
    (by simpa only [Graph.Path.reverse_edges] using T.separated i j h)

theorem between_edges {i j : Fin 3} (h : i ≠ j) :
    (T.between h).edges = (T.arm i).edges ∪ (T.arm j).edges := by
  simp [between,Graph.Path.appendDisjoint_edges]

theorem prefix_other {i j : Fin 3} (h : i ≠ j) (a : Fin (T.arm i).length)
    (b : Fin ((T.arm j).length+1)) :
    ¬ (T.arm i).cutPrefix a ((T.arm j).vertex b) := by
  rintro ⟨u,hu,he⟩
  have hh := congrArg Fin.val (T.onlyCenter i j h u b he).1
  have hlt := a.isLt
  simp only [Fin.val_last] at hh
  omega

theorem must_use_arm {i j : Fin 3} (h : i ≠ j) (P : G.Path (leaf i) (leaf j))
    (sub : P.edges ⊆ T.trace) : (T.arm i).edges ⊆ P.edges := by
  intro e he
  obtain ⟨a,rfl⟩ := ((T.arm i).mem_edges e).mp he
  have ht : ¬ (T.arm i).cutPrefix a (leaf j) := by
    intro ht
    apply T.prefix_other h a 0
    exact (T.arm j).first.symm ▸ ht
  apply P.must_use ((T.arm i).cutPrefix a) ((T.arm i).prefix_start a) ht ((T.arm i).edge a)
  intro f hf hne
  obtain ⟨k,hk⟩ := (T.mem_trace f).mp (sub hf)
  by_cases hki : i=k
  · subst k
    exact (T.arm i).prefix_preserved a hk hne
  · obtain ⟨b,rfl⟩ := ((T.arm k).mem_edges f).mp hk
    have h₁ := T.prefix_other hki a b.castSucc
    have h₂ := T.prefix_other hki a b.succ
    rcases (T.arm k).adjacent b with h | h <;> rw [h] <;>
      exact iff_of_false (by assumption) (by assumption)

/-- The physical trace and the two terminal labels uniquely determine
the edge set of the requested path. This includes arbitrary other paths
in the ambient graph, provided their edge set lies in the same trace. -/
theorem decode_unique {i j : Fin 3} (h : i ≠ j) (P : G.Path (leaf i) (leaf j))
    (sub : P.edges ⊆ T.trace) : P.edges = (T.between h).edges := by
  symm
  apply P.same_end_subset_eq
  rw [T.between_edges h]
  have s₂ : P.reverse.edges ⊆ T.trace := by simpa only [Graph.Path.reverse_edges] using sub
  have h₂ := T.must_use_arm h.symm P.reverse s₂
  exact Finset.union_subset (T.must_use_arm h P sub)
    (by simpa only [Graph.Path.reverse_edges] using h₂)

theorem same_trace_decode {leaf' : Fin 3 → V} {middle' : V} (S : Tripod G leaf' middle')
    (htrace : T.trace = S.trace) {i j i' j' : Fin 3} (h : i ≠ j) (h' : i' ≠ j')
    (h1 : leaf' i'=leaf i) (h2 : leaf' j'=leaf j) :
    (T.between h).edges = (S.between h').edges := by
  have hsub : ((S.between h').relabelEnds h1 h2).edges ⊆ T.trace := by
    rw [Graph.Path.relabelEnds_edges, S.between_edges h',htrace]
    exact Finset.union_subset (S.arm_in_trace i') (S.arm_in_trace j')
  exact (T.decode_unique h ((S.between h').relabelEnds h1 h2) hsub).symm

#print axioms decode_unique
#print axioms same_trace_decode
end Tripod

end
end Kuratowski
