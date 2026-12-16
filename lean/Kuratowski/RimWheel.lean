import Kuratowski.SimpleRim

namespace Kuratowski.Subdivision
open scoped Classical
noncomputable section
universe u v w z i j
variable {U : Type u} {F : Type v} {U' : Type w} {F' : Type z} {V : Type i} {E : Type j}
variable {H : Graph U F} {H' : Graph U' F'} {G : Graph V E}

def orientWire (S : Subdivision H' G) (a b : U') (e : F') (h : H'.Joins e a b) :
    G.Path (S.branch a) (S.branch b) :=
  if h' : H'.ends e=(a,b) then
    (S.wire e).adjust (congrArg (S.branch ∘ Prod.fst) h') (congrArg (S.branch ∘ Prod.snd) h')
  else
    let h₀ := h.resolve_left h'
    (S.wire e).reverse.adjust (congrArg (S.branch ∘ Prod.snd) h₀) (congrArg (S.branch ∘ Prod.fst) h₀)

theorem orientWire_edges (S : Subdivision H' G) (a b : U') (e : F') (h : H'.Joins e a b) :
    (S.orientWire a b e h).edges=(S.wire e).edges := by
  by_cases q : H'.ends e=(a,b) <;> simp [orientWire,q]

theorem orientWire_interior (S : Subdivision H' G) (a b : U') (e : F') (h : H'.Joins e a b) (x : V) :
    (S.orientWire a b e h).Interior x ↔ (S.wire e).Interior x := by
  by_cases q : H'.ends e=(a,b) <;> simp [orientWire,q]

/-- Pull a subdivision back along an injective native incidence map. -/
def takeSubgraph (S : Subdivision H' G) (v : U ↪ U') (e : F ↪ F')
    (h : ∀ i,H'.Joins (e i) (v (H.ends i).1) (v (H.ends i).2)) : Subdivision H G where
  branch := v.trans S.branch
  wire := fun i => S.orientWire (v (H.ends i).1) (v (H.ends i).2) (e i) (h i)
  interior_avoids_branch := by
    intro i b hi
    exact S.interior_avoids_branch (e i) (v b) ((S.orientWire_interior ..).mp hi)
  internal_disjoint := by
    intro i j hij x hi hj
    exact S.internal_disjoint (e i) (e j) (fun h => hij (e.injective h)) x
      ((S.orientWire_interior ..).mp hi) ((S.orientWire_interior ..).mp hj)
  edge_disjoint := by
    intro i j hij
    change Disjoint (S.orientWire _ _ (e i) (h i)).edges (S.orientWire _ _ (e j) (h j)).edges
    rw [orientWire_edges,orientWire_edges]
    exact S.edge_disjoint (e i) (e j) (fun h => hij (e.injective h))

end
end Kuratowski.Subdivision

namespace Kuratowski.SimpleRim
open scoped Classical
noncomputable section
universe u e
variable {V : Type u} {E : Type e} {G : Graph V E}
variable {n k : ℕ} [NeZero n] [NeZero k]
variable (R : Rim G n) (p : Fin k → Fin n) (hp : StrictMono p)
variable (P : Bool ↪ V)
variable (hP : ∀ b j, P b ≠ R.vertex j)
variable (needs : Bool × Fin k → Bool)

abbrev WheelEdge (needs : Bool × Fin k → Bool) :=
  Fin k ⊕ ({p // needs p = true} ⊕ Unit)

def wheel (needs : Bool × Fin k → Bool) : Graph (Fin k ⊕ Bool) (WheelEdge needs) where
  ends
  | .inl i => (.inl i,.inl (i+1))
  | .inr (.inl s) => (.inr s.val.1,.inl s.val.2)
  | .inr (.inr _) => (.inr false,.inr true)

def wheelBranch : (Fin k ⊕ Bool) ↪ V where
  toFun := Sum.elim (fun i => R.vertex (p i)) P
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hp.injective (R.vertex.injective h))
      | inr b => exact (hP b (p a) h.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (hP a (p b) h).elim
      | inr b => exact congrArg Sum.inr (P.injective h)

variable (ij : E) (hij : G.Joins ij (P false) (P true))
variable (has : ∀ s : {q // needs q=true}, ∃ e, G.Joins e (P s.val.1) (R.vertex (p s.val.2)))

def spoke (s : {q // needs q=true}) : E := Classical.choose (has s)

omit [NeZero k] in
theorem spoke_join (s : {q // needs q=true}) :
    G.Joins (spoke R p P needs has s) (P s.val.1) (R.vertex (p s.val.2)) :=
  Classical.choose_spec (has s)

private theorem paired {e : E} {a b c d : V} (h : G.Joins e a b) (h' : G.Joins e c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact Or.inl (Prod.mk.inj (h.symm.trans h'))
  · exact Or.inr (Prod.mk.inj (h.symm.trans h'))
  · exact Or.inr (and_comm.mp (Prod.mk.inj (h.symm.trans h')))
  · exact Or.inl (and_comm.mp (Prod.mk.inj (h.symm.trans h')))

include hP

private theorem pole_not_arc_vertex (hn : 1<n) (hk : 1<k) (i : Fin k) (s : Bool) :
    ¬ (R.arc p hp hn hk i).Interior (P s) := by
  intro hi
  obtain ⟨j,_,_,he⟩ := R.arc_interior p hp hn hk i hi
  exact hP s (Rim.residue j) he.symm

private theorem pole_not_arc_edge (hn : 1<n) (hk : 1<k) (i : Fin k) (s : Bool)
    {e : E} (he : G.Incident e (P s)) :
    e∉(R.arc p hp hn hk i).edges := by
  intro he'
  obtain ⟨j,_,_,rfl⟩ := R.arc_edges p hp hn hk i he'
  rcases R.next (Rim.residue j) with hh|hh
  · rw [Graph.Incident,hh] at he
    exact he.elim (fun he => hP _ _ he.symm) (fun he => hP _ _ he.symm)
  · rw [Graph.Incident,hh] at he
    exact he.elim (fun he => hP _ _ he.symm) (fun he => hP _ _ he.symm)

private def spokePath (s : {q // needs q=true}) :
    G.Path (P s.val.1) (R.vertex (p s.val.2)) :=
  G.directPath (spoke R p P needs has s) (spoke_join R p P needs has s) (hP _ _)

private def linkPath : G.Path (P false) (P true) :=
  G.directPath ij hij (fun h => Bool.noConfusion (P.injective h))

def wheelWire (hn : 1<n) (hk : 1<k) (e : WheelEdge needs) :
    G.Path (wheelBranch R p hp P hP ((wheel needs).ends e).1)
           (wheelBranch R p hp P hP ((wheel needs).ends e).2) :=
  match e with
  | .inl i => R.arc p hp hn hk i
  | .inr (.inl s) => spokePath R p P hP needs has s
  | .inr (.inr _) => linkPath P ij hij

private theorem wheelInterior_collision (hn : 1<n) (hk : 1<k) (x : V) (e : WheelEdge needs)
    (h : (wheelWire R p hp P hP needs ij hij has hn hk e).Interior x) :
    ∃ i : Fin k, e=.inl i ∧ (R.arc p hp hn hk i).Interior x := by
  cases e with
  | inl i => exact ⟨i,rfl,h⟩
  | inr j =>
    cases j with
    | inl s =>
      change (spokePath R p P hP needs has s).Interior x at h
      exact ((spokePath R p P hP needs has s).one_no_interior rfl h).elim
    | inr s =>
      change (linkPath P ij hij).Interior x at h
      exact ((linkPath P ij hij).one_no_interior rfl h).elim

private theorem wheelEdgeCases (hn : 1<n) (hk : 1<k) {f : E} (e : WheelEdge needs)
    (h : f∈(wheelWire R p hp P hP needs ij hij has hn hk e).edges) :
    (∃ i : Fin k, e=.inl i ∧ f∈(R.arc p hp hn hk i).edges) ∨
    (∃ s : {q // needs q=true}, e=.inr (.inl s) ∧ f=spoke R p P needs has s) ∨
    (e=.inr (.inr ()) ∧ f=ij) := by
  cases e with
  | inl i => exact Or.inl ⟨i,rfl,h⟩
  | inr i =>
    cases i with
    | inl s =>
      change f∈(spokePath R p P hP needs has s).edges at h
      rw [spokePath,Graph.directPath_edges,Finset.mem_singleton] at h
      exact Or.inr (Or.inl ⟨s,rfl,h⟩)
    | inr s =>
      cases s
      change f∈(linkPath P ij hij).edges at h
      rw [linkPath,Graph.directPath_edges,Finset.mem_singleton] at h
      exact Or.inr (Or.inr ⟨rfl,h⟩)

include hp hP in
omit [NeZero k] in
private theorem spokes_injective {s t : {q // needs q=true}}
    (he : spoke R p P needs has s=spoke R p P needs has t) : s=t := by
  rcases paired (spoke_join R p P needs has s) (he.symm ▸ spoke_join R p P needs has t) with h|h
  · exact Subtype.ext (Prod.ext (P.injective h.1) (hp.injective (R.vertex.injective h.2)))
  · exact (hP _ _ h.1).elim

include hij in
omit [NeZero k] in
private theorem spoke_ne_link (s : {q // needs q=true}) :
    spoke R p P needs has s≠ij := by
  intro he
  rcases paired (spoke_join R p P needs has s) (he.symm ▸ hij) with h|h
  · exact hP _ _ h.2.symm
  · exact hP _ _ h.2.symm

set_option maxHeartbeats 1500000 in
/-- The selected rim arcs and exactly the available spokes form a genuine
native subdivision of the corresponding finite wheel with two poles. -/
def wheelSubdivision (hn : 1<n) (hk : 1<k) : Subdivision (wheel needs) G where
  branch := wheelBranch R p hp P hP
  wire := wheelWire R p hp P hP needs ij hij has hn hk
  interior_avoids_branch := by
    intro e z hi
    obtain ⟨i,rfl,h⟩ := wheelInterior_collision R p hp P hP needs ij hij has hn hk _ e hi
    cases z with
    | inl j => exact R.arc_interior_avoids p hp hn hk i j h
    | inr q => exact pole_not_arc_vertex R p hp P hP hn hk i q h
  internal_disjoint := by
    intro e f hef x he hf
    obtain ⟨i,rfl,hi⟩ := wheelInterior_collision R p hp P hP needs ij hij has hn hk x e he
    obtain ⟨j,rfl,hj⟩ := wheelInterior_collision R p hp P hP needs ij hij has hn hk x f hf
    exact R.arc_interior_disjoint p hp hn hk (fun h => hef (congrArg Sum.inl h)) hi hj
  edge_disjoint := by
    intro e f hef
    apply Finset.disjoint_left.mpr
    intro z he hf
    rcases wheelEdgeCases R p hp P hP needs ij hij has hn hk e he with ⟨i,rfl,hi⟩|⟨s,rfl,hs⟩|⟨rfl,hs⟩ <;>
      rcases wheelEdgeCases R p hp P hP needs ij hij has hn hk f hf with ⟨j,rfl,hj⟩|⟨t,rfl,ht⟩|⟨rfl,ht⟩
    · exact Finset.disjoint_left.mp (R.arc_edges_disjoint p hp hn hk (fun h => hef (congrArg Sum.inl h))) hi hj
    · exact pole_not_arc_edge R p hp P hP hn hk i t.val.1 (ht.symm ▸ (spoke_join R p P needs has t).incident_left) hi
    · exact pole_not_arc_edge R p hp P hP hn hk i false (ht.symm ▸ hij.incident_left) hi
    · exact pole_not_arc_edge R p hp P hP hn hk j s.val.1 (hs.symm ▸ (spoke_join R p P needs has s).incident_left) hj
    · exact hef (congrArg (Sum.inr ∘ Sum.inl) (spokes_injective R p hp P hP needs has (hs.symm.trans ht)))
    · exact spoke_ne_link R p P hP needs ij hij has s (hs.symm.trans ht)
    · exact pole_not_arc_edge R p hp P hP hn hk j false (hs.symm ▸ hij.incident_left) hj
    · exact spoke_ne_link R p P hP needs ij hij has t (ht.symm.trans hs)
    · exact hef rfl

end

#print axioms Kuratowski.Subdivision.takeSubgraph
#print axioms wheelSubdivision

end Kuratowski.SimpleRim

