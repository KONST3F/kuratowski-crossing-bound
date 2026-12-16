import Kuratowski.Graph

/-! Local relabelling of a subgraph's explicit edge IDs, allowing ambient
maps which are many-to-one away from the particular occurrence. -/
namespace Kuratowski
open Classical
noncomputable section
universe u v w u' v'
variable {V : Type u} {E : Type v} {F : Type w}

structure Relabel (G : Graph V E) (H : Graph V F) (C : Finset E) where
  edge : C ↪ F
  preserves : ∀ e : C, H.Joins (edge e) (G.ends e.val).1 (G.ends e.val).2

namespace Relabel
variable {G : Graph V E} {H : Graph V F} {C : Finset E}
variable (R : Relabel G H C)

def outputSupport : Finset F := C.attach.map R.edge

theorem mem_outputSupport (f : F) : f∈R.outputSupport ↔ ∃ e : C, R.edge e=f := by
  simp [outputSupport]

private theorem preserve_join (e : C) {x y : V} (h : G.Joins e.val x y) :
    H.Joins (R.edge e) x y := by
  have he := R.preserves e
  rcases h with h|h
  · simpa only [h,Prod.fst,Prod.snd] using he
  · simpa only [h,Prod.fst,Prod.snd] using he.symm

def onPath {a b : V} (P : G.Path a b) (hC : P.edges⊆C) : H.Path a b where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := ⟨fun i => R.edge ⟨P.edge i,hC ((P.mem_edges _).mpr ⟨i,rfl⟩)⟩,
    fun _ _ he => P.edge.injective (congrArg Subtype.val (R.edge.injective he))⟩
  first := P.first
  last := P.last
  adjacent := fun i => R.preserve_join _ (P.adjacent i)

theorem mem_onPath_edges {a b : V} (P : G.Path a b) (hC : P.edges⊆C) (f : F) :
    f∈(R.onPath P hC).edges ↔ ∃ e : C, e.val∈P.edges ∧ R.edge e=f := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ((R.onPath P hC).mem_edges _).mp h
    exact ⟨⟨P.edge i,hC ((P.mem_edges _).mpr ⟨i,rfl⟩)⟩,(P.mem_edges _).mpr ⟨i,rfl⟩,hi⟩
  · rintro ⟨e,he,hf⟩
    obtain ⟨i,hi⟩ := (P.mem_edges _).mp he
    apply ((R.onPath P hC).mem_edges _).mpr
    exact ⟨i,(congrArg R.edge (Subtype.ext hi)).trans hf⟩

variable {U : Type u'} {L : Type v'} {K : Graph U L} [Fintype L]

def onSubdivision (D : Subdivision K G) (hC : D.edges⊆C) : Subdivision K H where
  branch := D.branch
  wire := fun j => R.onPath (D.wire j) (fun e he => hC ((D.mem_edges _).mpr ⟨j,he⟩))
  interior_avoids_branch := fun j b => D.interior_avoids_branch j b
  internal_disjoint := fun j l h x => D.internal_disjoint j l h x
  edge_disjoint := by
    intro j l h
    apply Finset.disjoint_left.mpr
    intro f hj hl
    obtain ⟨e,hej,hef⟩ := (R.mem_onPath_edges (D.wire j) _ f).mp hj
    obtain ⟨e',hel,hef'⟩ := (R.mem_onPath_edges (D.wire l) _ f).mp hl
    have H := congrArg Subtype.val (R.edge.injective (hef.trans hef'.symm))
    exact Finset.disjoint_left.mp (D.edge_disjoint j l h) hej (H.symm ▸ hel)

theorem onSubdivision_edges (D : Subdivision K G) (eq : D.edges=C) :
    (R.onSubdivision D (fun _ he => eq ▸ he)).edges=R.outputSupport := by
  ext f
  rw [mem_outputSupport]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := ((R.onSubdivision D _).mem_edges f).mp h
    have hC : (D.wire j).edges⊆C := fun f hf => eq ▸ (D.mem_edges f).mpr ⟨j,hf⟩
    obtain ⟨e,_,he⟩ := (R.mem_onPath_edges (D.wire j) hC f).mp hj
    exact ⟨e,he⟩
  · rintro ⟨e,rfl⟩
    apply ((R.onSubdivision D _).mem_edges _).mpr
    obtain ⟨j,hj⟩ := (D.mem_edges e.val).mp (eq.symm ▸ e.property)
    have hC : (D.wire j).edges⊆C := fun f hf => eq ▸ (D.mem_edges f).mpr ⟨j,hf⟩
    exact ⟨j,(R.mem_onPath_edges (D.wire j) hC _).mpr ⟨e,hj,rfl⟩⟩

theorem onOccurrence {S : Finset E} (hS : IsKuratowski G S) (R : Relabel G H S) :
    IsKuratowski H R.outputSupport := by
  obtain ⟨k,D,hD⟩ := hS
  subst S
  exact ⟨k,R.onSubdivision D Finset.Subset.rfl,R.onSubdivision_edges D rfl⟩

end Relabel
end
end Kuratowski

