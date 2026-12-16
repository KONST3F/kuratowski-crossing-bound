import Kuratowski.BGSeedClique
import Kuratowski.C3SeedBase

/-! Native interpretation of the checked initial three-foot span. -/
namespace Kuratowski.UnitRouting.Stage
open Kuratowski.LabelContraction
open scoped Classical
universe u v
noncomputable section
variable {V : Type u} {E : Type v} [DecidableEq V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V} {r : V}
variable (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card) (hG : G.IsSimple)
variable (hc : ∀ a∈R, ∀ b∈R, a≠b → ∃ e : E, G.Joins e a b)
variable (F : RootFan G R r)

abbrev seedNode (a : Unit ⊕ ↥R) : (BGSeed G R U₀ r hr hrU hR hG hc F).Node :=
  a.elim (fun _ => .inr ()) (fun b => .inl ⟨b⟩)

abbrev seedFoot (e : C3Seed.Foot) : (BGSeed G R U₀ r hr hrU hR hG hc F).Edge :=
  e.elim Empty.elim Sum.inr

def seedFootEmbedding : C3Seed.Foot ↪ (BGSeed G R U₀ r hr hrU hR hG hc F).Edge where
  toFun := seedFoot hr hrU hR hG hc F
  inj' := by
    rintro (e|i) (f|j) h
    · exact e.elim
    · exact e.elim
    · exact f.elim
    · exact congrArg Sum.inr (Sum.inr.inj h)

theorem seed_graph_foot (i : Fin 3) :
    (BGSeed G R U₀ r hr hrU hR hG hc F).graph.ends (.inr i) =
      (seedNode hr hrU hR hG hc F (.inl ()),seedNode hr hrU hR hG hc F (.inr (F.target i))) := rfl

def seedContract : (BGSeed G R U₀ r hr hrU hR hG hc F).Node → Option Unit :=
  Sum.elim (fun _ => none) some

theorem seed_contracted_incidence (e : C3Seed.Foot) :
    (merged (C3Seed.threeFootFrame F.target)).ends e =
      Prod.map (seedContract hr hrU hR hG hc F) (seedContract hr hrU hR hG hc F)
        ((BGSeed G R U₀ r hr hrU hR hG hc F).graph.ends (seedFoot hr hrU hR hG hc F e)) := by
  rcases e with e | i
  · exact e.elim
  · rfl

theorem seed_wire_edges_exact (i : Fin 3) :
    ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inr i)).edges = (F.arm i).edges := rfl

theorem seed_protected_terminal_edge {e : E}
    (he : e∈terminalEdges G R) :
    ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inl ⟨⟨e,he⟩⟩)).edges={e} := by
  change ((terminalSubdivision G R hG.1).wire ⟨⟨e,he⟩⟩).edges={e}
  exact terminal_wire_edges G R hG.1 _

omit [DecidableEq V] [Fintype E] in
private theorem native_pair_only_join {i j : Fin 3} (hne : i≠j) :
    (F.arm i).reverse.OnlyJoin (F.arm j) := by
  intro a b hh
  have ha : Use G (F.arm i) ((F.arm i).reverse.vertex a) := ⟨a.rev,rfl⟩
  have hb : Use G (F.arm j) ((F.arm i).reverse.vertex a) := ⟨b,hh.symm⟩
  have he := F.only_root i j hne _ ha hb
  exact ⟨(F.arm i).reverse.vertex.injective (he.trans (F.arm i).reverse.last.symm),
    (F.arm j).vertex.injective (hh.symm.trans (he.trans (F.arm j).first.symm))⟩

omit [DecidableEq V] [Fintype E] in
theorem native_arms_disjoint (hG : G.Loopless) {i j : Fin 3} (hne : i≠j) :
    Disjoint (F.arm i).edges (F.arm j).edges := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have common (v : V) (hv : G.Incident e v) : v=r := by
    obtain ⟨a,ha⟩ := (F.arm i).incident_vertex hi hv
    obtain ⟨b,hb⟩ := (F.arm j).incident_vertex hj hv
    exact F.only_root i j hne v ⟨a,ha⟩ ⟨b,hb⟩
  exact hG e ((common _ (Or.inl rfl)).trans (common _ (Or.inr rfl)).symm)

omit [DecidableEq V] [Fintype E] in
def native_pair (noLoop : G.Loopless) {i j : Fin 3} (hne : i≠j) :
    G.Path (F.target i).1 (F.target j).1 :=
  (F.arm i).reverse.appendDisjoint (F.arm j) (native_pair_only_join F hne)
    (by simpa only [Graph.Path.reverse_edges] using native_arms_disjoint F noLoop hne)

omit [DecidableEq V] [Fintype E] in
theorem native_pair_edges (noLoop : G.Loopless) {i j : Fin 3} (hne : i≠j) :
    (native_pair F noLoop hne).edges=(F.arm i).edges ∪ (F.arm j).edges := by
  classical
  rw [native_pair,Graph.Path.appendDisjoint_edges,Graph.Path.reverse_edges]

omit [DecidableEq V] [Fintype E] in
theorem native_pair_interior (noLoop : G.Loopless) (hr : r∉R) {i j : Fin 3} (hne : i≠j) :
    ∀ x, (native_pair F noLoop hne).Interior x → x∉R := by
  intro x hx
  have hh := ((F.arm i).reverse.appendDisjoint_interior (F.arm j)
    (native_pair_only_join F hne)
    (by simpa only [Graph.Path.reverse_edges] using native_arms_disjoint F noLoop hne) x).mp hx
  rcases hh with hh | hh | hh
  · exact F.clean i x ((F.arm i).reverse_interior x |>.mp hh)
  · exact hh.symm ▸ hr
  · exact F.clean j x hh

/-- The two generator names are the actual two stage wire IDs, with exact
support and not just their images under the terminal contraction. -/
theorem native_pair_uses_seed_wires {i j : Fin 3} (hne : i≠j) :
    (native_pair F hG.1 hne).edges =
      ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inr i)).edges ∪
      ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inr j)).edges := by
  classical
  simpa only [seed_wire_edges_exact] using native_pair_edges F hG.1 hne

/-- A trace witness keeps its exact physical lift as evidence. -/
def PhysicalSeedTrace (x : C3Seed.Foot → C3Seed.F₂) : Prop :=
  ∃ (i j : Fin 3) (_ : i≠j) (P : G.Path (F.target i).1 (F.target j).1),
    (∀ v, P.Interior v → v∉R) ∧
    P.edges =
      ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inr i)).edges ∪
      ((BGSeed G R U₀ r hr hrU hR hG hc F).embed.wire (.inr j)).edges ∧
    x=C3Seed.pairVec i j

theorem physical_trace_iff_normalized [LinearOrder ↥R] (x : C3Seed.Foot → C3Seed.F₂) :
    PhysicalSeedTrace hr hrU hR hG hc F x ↔ C3Seed.CleanTrace F.target x := by
  constructor
  · rintro ⟨i,j,h,_,_,_,rfl⟩
    exact C3Seed.clean_pair_trace F.target h
  · intro h
    obtain ⟨i,j,hij,rfl⟩ := C3Seed.clean_trace_is_pair F.target h
    exact ⟨i,j,hij,native_pair F hG.1 hij,native_pair_interior F hG.1 hr hij,
      native_pair_uses_seed_wires hr hrU hR hG hc F hij,rfl⟩

theorem physical_seed_squares_span [LinearOrder ↥R] :
    Submodule.span C3Seed.F₂ {M : C3Seed.Mat | ∃ x,
      PhysicalSeedTrace hr hrU hR hG hc F x ∧ M=C3Seed.square x} =
      C3Seed.seedMatrices F.target := by
  simp only [physical_trace_iff_normalized,C3Seed.clean_trace_squares_span]

#print axioms native_pair_uses_seed_wires
#print axioms physical_seed_squares_span

#print axioms seed_contracted_incidence
#print axioms seed_wire_edges_exact
#print axioms seed_protected_terminal_edge
#print axioms native_pair_edges
#print axioms native_pair_interior
end
end Kuratowski.UnitRouting.Stage
