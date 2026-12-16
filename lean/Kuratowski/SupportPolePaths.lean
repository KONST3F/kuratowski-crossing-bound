import Kuratowski.SupportCuts

/-!
Derive all four star bounds of a genuine two-pole separation directly
from the absence of a smaller (zero or one-vertex) join. The argument
keeps the prescribed first or last edge, not just its endpoint.
-/
namespace Kuratowski.SupportCuts
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

def restrictEdges (G : Graph V E) (A : Finset E) : Graph V A := ⟨fun e => G.ends e.val⟩

def forgetPath {a b : V} (P : (restrictEdges G A).Path a b) : G.Path a b where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := ⟨fun i => (P.edge i).val,fun _ _ h => P.edge.injective (Subtype.ext h)⟩
  first := P.first
  last := P.last
  adjacent := P.adjacent

theorem forget_subset {a b : V} (P : (restrictEdges G A).Path a b) : (forgetPath P).edges ⊆ A := by
  intro e he
  obtain ⟨i,rfl⟩ := ((forgetPath P).mem_edges _).mp he
  exact (P.edge i).property

theorem active_path (hG : G.Loopless) {a b : V} {S : Finset V}
    (hne : a ≠ b) (h : Relation.EqvGen (DeletedAdj G A S) a b) :
    ∃ P : G.Path a b, P.edges ⊆ A ∧ ∀ i, P.vertex i ∉ S := by
  have hh : Relation.EqvGen ((restrictEdges G A).StepGood (fun u => u∉S)) a b := by
    clear hne
    induction h with
    | rel x y h =>
      obtain ⟨hx,hy,e,he,hj⟩ := h
      exact .rel _ _ ⟨hx,hy,⟨e,he⟩,hj⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  obtain ⟨P,hP⟩ := (Graph.path_of_eqvgen (G:=restrictEdges G A) (fun e => hG e.val) hh).resolve_left hne
  exact ⟨forgetPath P,forget_subset P,hP⟩

/-- Deleting the pole s leaves every private neighbor connected to t
inside its side. Otherwise the stranded component makes a one-vertex join
in the original graph. -/
theorem reach_other_pole {s t u : V}
    (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B) (hb : B.Nonempty)
    (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t)
    (hi : Touch G A u) (hs : u ≠ s) :
    Relation.EqvGen (DeletedAdj G A {s}) u t := by
  by_contra hn
  let L := shore G A {s} u
  let R := F \ L
  have subA : L ⊆ A := shore_sub G A {s} u
  have subF : L ⊆ F := by rw [← hu]; exact subA.trans Finset.subset_union_left
  have hj : L ∪ R = F := Finset.union_sdiff_of_subset subF
  have hl : Touch G L u := start_touches G A {s} u (by simpa) hi
  have hR : B ⊆ R := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨(hu ▸ Finset.mem_union_right A he),
      fun hl => Finset.disjoint_left.mp hd (subA hl) he⟩
  have only (x : V) (hx : Touch G L x) (hr : Touch G R x) : x=s := by
    obtain ⟨e,he,hI⟩ := hx
    obtain ⟨f,hf,hJ⟩ := hr
    by_contra hx'
    have hL := live_of_incident G A {s} u he hI (by simpa)
    obtain ⟨hfF,hfL⟩ := Finset.mem_sdiff.mp hf
    rw [← hu] at hfF
    rcases Finset.mem_union.mp hfF with hfA|hfB
    · exact hfL (shore_mem G A {s} u hfA hJ hL)
    · have hxt := (hc x ⟨e,subA he,hI⟩ ⟨f,hfB,hJ⟩).resolve_left hx'
      exact hn (hxt ▸ hL.2)
  exact h L R hj Finset.disjoint_sdiff ⟨hl.choose,hl.choose_spec.1⟩ (hb.mono hR)
    (fun x y hx mx hy my => (only x hx mx).trans (only y hy my).symm)

theorem one_edge_set {a b : V} {e : E} (hn : a ≠ b) (hj : G.Joins e a b) :
    (Graph.onePath hn hj).edges = {e} := by
  ext f
  rw [Graph.Path.mem_edges,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · rintro rfl; exact ⟨⟨0,(Graph.onePath hn hj).positive⟩,rfl⟩

/-- Every actual incidence at s is realized on a simple s--t path in A. -/
theorem first_edge_in_path {s t : V} (hG : G.Loopless)
    (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B) (hb : B.Nonempty)
    (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t)
    (e : E) (he : e∈A) (hi : G.Incident e s) :
    ∃ S ∈ pathSets G A s t, e∈S := by
  obtain ⟨u,hne,hj⟩ : ∃ u, s≠u ∧ G.Joins e s u := by
    rcases hi with h'|h'
    · exact ⟨(G.ends e).2,h' ▸ hG e,.inl (Prod.ext h' rfl)⟩
    · exact ⟨(G.ends e).1,h' ▸ Ne.symm (hG e),.inr (Prod.ext rfl h')⟩
  let L := Graph.onePath hne hj
  have hL : L.edges={e} := one_edge_set hne hj
  by_cases hh : u=t
  · subst u
    exact ⟨{e},(mem_pathSets _ _ _ _ _).mpr ⟨Finset.singleton_subset_iff.mpr he,L,hL⟩,
      Finset.mem_singleton_self _⟩
  have hr := reach_other_pole h hu hd hb hc ⟨e,he,hj.incident_right⟩ hne.symm
  obtain ⟨P,hP,havoid⟩ := active_path hG hh hr
  have not_at_s (i) : P.vertex i ≠ s := fun hs => havoid i (by simp [hs])
  have hjoint : L.OnlyJoin P := by
    intro i j heq
    have hu' : L.vertex i=u := by
      by_cases hi0 : i=0
      · exact (not_at_s j (heq.symm.trans (hi0 ▸ L.first))).elim
      · exact (congrArg L.vertex (show i=Fin.last L.length from Fin.ext (by
          have hp : L.length=1 := rfl
          have hlt := i.isLt
          have h1 : i.val ≠ 0 := fun hh => hi0 (Fin.ext hh)
          rw [Fin.val_last]
          omega))).trans L.last
    exact ⟨L.vertex.injective (hu'.trans L.last.symm),
      P.vertex.injective (heq.symm.trans (hu'.trans P.first.symm))⟩
  have hdis : Disjoint L.edges P.edges := by
    rw [hL,Finset.disjoint_singleton_left]
    intro hm
    obtain ⟨i,hi'⟩ := P.incident_vertex hm hi
    exact not_at_s i hi'
  let Q := L.appendDisjoint P hjoint hdis
  have hQ : Q.edges={e} ∪ P.edges := by rw [Graph.Path.appendDisjoint_edges,hL]
  refine ⟨Q.edges,(mem_pathSets _ _ _ _ _).mpr ⟨?_,Q,rfl⟩,?_⟩
  · rw [hQ]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr he) hP
  · rw [hQ]; simp

theorem last_edge_in_path {s t : V} (hG : G.Loopless)
    (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B) (hb : B.Nonempty)
    (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t)
    (e : E) (he : e∈A) (hi : G.Incident e t) :
    ∃ S ∈ pathSets G A s t, e∈S := by
  obtain ⟨S,hS,heS⟩ := first_edge_in_path hG h hu hd hb
    (fun x ha hb' => (hc x ha hb').symm) e he hi
  obtain ⟨hSub,P,hP⟩ := (mem_pathSets _ _ _ _ _).mp hS
  exact ⟨S,(mem_pathSets _ _ _ _ _).mpr
    ⟨hSub,P.reverse,P.reverse_edges.trans hP⟩,heS⟩

/-- No star-weight or positive-path-mass premise is required. -/
theorem same_side_bounds {s t : V} (hG : G.Loopless)
    (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B) (hb : B.Nonempty)
    (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t)
    (hs : Touch G A s) (w : E→ℕ) (hw : ∀ e∈F, 1 ≤ w e) :
    1 ≤ pathMass G A w s t ∧
    starWeight G A w s ≤ pathMass G A w s t ∧
    starWeight G A w t ≤ pathMass G A w s t := by
  have hp := first_edge_in_path hG h hu hd hb hc
  have hwA : ∀ e∈A, 1 ≤ w e := fun e he => hw e (hu ▸ Finset.mem_union_left B he)
  obtain ⟨e,he,hi⟩ := hs
  obtain ⟨S,hS,_⟩ := hp e he hi
  exact ⟨pathMass_ge_one _ _ _ _ _ hwA ⟨S,hS⟩,
    starWeight_le_pathMass _ _ _ _ _ _ (.inl rfl) hwA hp,
    starWeight_le_pathMass _ _ _ _ _ _ (.inr rfl) hwA (last_edge_in_path hG h hu hd hb hc)⟩

#print axioms first_edge_in_path
#print axioms same_side_bounds
end
end Kuratowski.SupportCuts
