import Kuratowski.LiftSubdivision

/-! Subdivision edge sets cannot contain a loop or two parallel IDs. -/
namespace Kuratowski
open Classical
noncomputable section
universe u v u' v'
variable {V : Type u} {E : Type v}

namespace Graph
variable {G : Graph V E}

def Parallel (G : Graph V E) (e f : E) : Prop :=
  G.Joins e (G.ends f).1 (G.ends f).2

theorem Joins.unique_pair {e : E} {x y a b : V} (h : G.Joins e x y) (g : G.Joins e a b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  rcases h with h|h <;> rcases g with g|g <;> rw [h,Prod.mk.injEq] at g
  · exact Or.inl g
  · exact Or.inr g
  · exact Or.inr g.symm
  · exact Or.inl g.symm

theorem Parallel.joins {e f : E} {x y : V} (h : G.Parallel e f) (hf : G.Joins f x y) :
    G.Joins e x y := by
  rcases h with h|h <;> rcases hf with hf|hf <;> rw [hf] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

theorem parallel_of_joins {e f : E} {x y : V} (he : G.Joins e x y) (hf : G.Joins f x y) :
    G.Parallel e f := by
  unfold Parallel
  rcases hf with h|h
  · simpa only [h,Prod.fst,Prod.snd] using he
  · simpa only [h,Prod.fst,Prod.snd] using he.symm

namespace Path
variable {s t : V}

theorem vertex_location (P : G.Path s t) (i : Fin (P.length+1)) :
    P.vertex i=s ∨ P.vertex i=t ∨ P.Interior (P.vertex i) := by
  by_cases h : i=0
  · exact Or.inl (h.symm ▸ P.first)
  by_cases h' : i=Fin.last P.length
  · exact Or.inr (Or.inl (h'.symm ▸ P.last))
  · exact Or.inr (Or.inr ⟨i,h,h',rfl⟩)

theorem edge_not_loop (P : G.Path s t) {e : E} (he : e∈P.edges) :
    (G.ends e).1≠(G.ends e).2 := by
  obtain ⟨i,rfl⟩ := (P.mem_edges _).mp he
  intro hi
  have hh : P.vertex i.castSucc=P.vertex i.succ := by
    rcases P.adjacent i with h|h
    · simpa only [h,Prod.fst,Prod.snd] using hi
    · simpa only [h,Prod.fst,Prod.snd] using hi.symm
  have h := congrArg Fin.val (P.vertex.injective hh)
  change i.val=i.val+1 at h
  omega

theorem parallel_unique (P : G.Path s t) {e f : E} (he : e∈P.edges) (hf : f∈P.edges)
    (h : G.Parallel e f) : e=f := by
  obtain ⟨i,rfl⟩ := (P.mem_edges _).mp he
  obtain ⟨j,rfl⟩ := (P.mem_edges _).mp hf
  rcases (P.adjacent i).unique_pair (h.joins (P.adjacent j)) with h|h
  · exact congrArg P.edge (Fin.ext (congrArg (fun j : Fin (P.length+1) => j.val) (P.vertex.injective h.1)))
  · exfalso
    have h₁ := congrArg Fin.val (P.vertex.injective h.1)
    have h₂ := congrArg Fin.val (P.vertex.injective h.2)
    change i.val=j.val+1 at h₁
    change i.val+1=j.val at h₂
    omega

end Path
end Graph

namespace Subdivision
variable {U : Type u'} {L : Type v'} {H : Graph U L} {G : Graph V E}
variable (D : Subdivision H G)

theorem shared_wire_endpoint {j l : L} (hjl : j≠l) {x : V}
    {i : Fin ((D.wire j).length+1)} {h : Fin ((D.wire l).length+1)}
    (hi : (D.wire j).vertex i=x) (hh : (D.wire l).vertex h=x) :
    x=D.branch (H.ends j).1 ∨ x=D.branch (H.ends j).2 := by
  rcases (D.wire j).vertex_location i with a|b|c
  · exact Or.inl (hi.symm.trans a)
  · exact Or.inr (hi.symm.trans b)
  · rw [hi] at c
    rcases (D.wire l).vertex_location h with p|q|r
    · rw [hh] at p
      rw [p] at c
      exact (D.interior_avoids_branch j _ c).elim
    · rw [hh] at q
      rw [q] at c
      exact (D.interior_avoids_branch j _ c).elim
    · rw [hh] at r
      exact (D.internal_disjoint j l hjl x c r).elim

private theorem ends_loc (j : L) {x y : V} (hn : x≠y)
    (hx : x=D.branch (H.ends j).1 ∨ x=D.branch (H.ends j).2)
    (hy : y=D.branch (H.ends j).1 ∨ y=D.branch (H.ends j).2) :
    (D.branch (H.ends j).1,D.branch (H.ends j).2)=(x,y) ∨
      (D.branch (H.ends j).1,D.branch (H.ends j).2)=(y,x) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact Or.inl (Prod.ext hx.symm hy.symm)
  · exact Or.inr (Prod.ext hy.symm hx.symm)
  · exact (hn (hx.trans hy.symm)).elim

theorem parallel_wire {j l : L} {e f : E} (he : e∈(D.wire j).edges) (hf : f∈(D.wire l).edges)
    (h : G.Parallel e f) : H.Parallel j l := by
  by_cases hl : j=l
  · subst l
    exact Or.inl (Prod.eta _).symm
  let x := (G.ends f).1
  let y := (G.ends f).2
  have hn : x≠y := (D.wire l).edge_not_loop hf
  obtain ⟨i,hi⟩ := (D.wire j).incident_vertex he h.incident_left
  obtain ⟨i',hi'⟩ := (D.wire j).incident_vertex he h.incident_right
  obtain ⟨k,hk⟩ := (D.wire l).incident_vertex hf (show G.Incident f x from Or.inl rfl)
  obtain ⟨k',hk'⟩ := (D.wire l).incident_vertex hf (show G.Incident f y from Or.inr rfl)
  let HH : Graph V L := ⟨fun q => (D.branch (H.ends q).1,D.branch (H.ends q).2)⟩
  have hJ : HH.Joins j x y := D.ends_loc j hn (D.shared_wire_endpoint hl hi hk)
    (D.shared_wire_endpoint hl hi' hk')
  have hL : HH.Joins l x y := D.ends_loc l hn (D.shared_wire_endpoint (Ne.symm hl) hk hi)
    (D.shared_wire_endpoint (Ne.symm hl) hk' hi')
  rcases HH.parallel_of_joins hJ hL with g|g
  · exact Or.inl (Prod.ext (D.branch.injective (congrArg Prod.fst g))
      (D.branch.injective (congrArg Prod.snd g)))
  · exact Or.inr (Prod.ext (D.branch.injective (congrArg Prod.fst g))
      (D.branch.injective (congrArg Prod.snd g)))

theorem parallel_unique [Fintype L] (hH : H.IsSimple) {e f : E} (he : e∈D.edges) (hf : f∈D.edges)
    (h : G.Parallel e f) : e=f := by
  obtain ⟨j,hj⟩ := (D.mem_edges _).mp he
  obtain ⟨l,hl⟩ := (D.mem_edges _).mp hf
  have h' := hH.2 (D.parallel_wire hj hl h)
  subst l
  exact (D.wire j).parallel_unique hj hl h

theorem edge_not_loop [Fintype L] {e : E} (he : e∈D.edges) :
    (G.ends e).1≠(G.ends e).2 := by
  obtain ⟨j,hj⟩ := (D.mem_edges _).mp he
  exact (D.wire j).edge_not_loop hj

end Subdivision

theorem Kind.isSimple (k : Kind) : k.graph.IsSimple := by
  cases k
  · constructor
    · rintro ⟨⟨a,b⟩,hab⟩
      change a≠b
      exact ne_of_lt hab
    · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ h
      rcases h with h|h
      · exact Subtype.ext h
      · change (a,b)=(d,c) at h
        obtain ⟨ha,hb⟩ := Prod.mk.inj h
        subst a b
        exact (lt_asymm hab hcd).elim
  · constructor
    · intro e h
      change (Sum.inl e.1 : Fin 3 ⊕ Fin 3)=Sum.inr e.2 at h
      cases h
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      rcases h with h|h
      · change (Sum.inl a,Sum.inr b)=((Sum.inl c : Fin 3 ⊕ Fin 3),(Sum.inr d : Fin 3 ⊕ Fin 3)) at h
        obtain ⟨ha,hb⟩ := Prod.mk.inj h
        exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
      · have ht := congrArg Prod.fst h
        cases ht

theorem isKuratowski_parallel_unique {G : Graph V E} {S : Finset E}
    (hS : IsKuratowski G S) {e f : E} (he : e∈S) (hf : f∈S) (h : G.Parallel e f) : e=f := by
  obtain ⟨k,D,rfl⟩ := hS
  exact D.parallel_unique k.isSimple he hf h

theorem isKuratowski_edge_not_loop {G : Graph V E} {S : Finset E}
    (hS : IsKuratowski G S) {e : E} (he : e∈S) : (G.ends e).1≠(G.ends e).2 := by
  obtain ⟨_,D,rfl⟩ := hS
  exact D.edge_not_loop he

/-- Deleting all loops leaves exactly the same subdivision edge sets. -/
theorem kuratowskiSets_without_loops [Fintype E] (G : Graph V E) (F : Finset E) :
    kuratowskiSets G (F.filter (fun e => (G.ends e).1≠(G.ends e).2))=kuratowskiSets G F := by
  ext S
  simp only [mem_kuratowskiSets]
  constructor
  · rintro ⟨h,hS⟩
    exact ⟨fun e he => (Finset.mem_filter.mp (h he)).1,hS⟩
  · rintro ⟨h,hS⟩
    exact ⟨fun e he => Finset.mem_filter.mpr ⟨h he,isKuratowski_edge_not_loop hS he⟩,hS⟩

theorem weightedCount_without_loops [Fintype E] (G : Graph V E) (F : Finset E) (w : E→ℕ) :
    weightedCount G w (F.filter (fun e => (G.ends e).1≠(G.ends e).2))=weightedCount G w F := by
  rw [weightedCount,weightedCount,kuratowskiSets_without_loops]

end
end Kuratowski

