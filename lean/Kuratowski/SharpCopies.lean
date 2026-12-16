import Kuratowski.SweepDrawing
import Kuratowski.CoreBudget

/-! Sharp examples: disjoint copies of a five-clique, with counts on
native edge IDs. The argument works for k = 0 without a separate convention. -/
namespace Kuratowski.PL.Sharp
open Classical
noncomputable section

abbrev Vert (k : ℕ) := Fin k × Fin 5
abbrev Edge (k : ℕ) := Fin k × Kind.K5.Edge

def copies (k : ℕ) : Graph (Vert k) (Edge k) :=
  ⟨fun e => ((e.1,e.2.val.1),(e.1,e.2.val.2))⟩

variable {k : ℕ}

theorem loopless (k : ℕ) : (copies k).Loopless := by
  intro e h
  exact e.2.property.ne (congrArg Prod.snd h)

def injectCopy (i : Fin k) : Fin 5 ↪ Vert k :=
  ⟨fun a => (i,a),fun _ _ h => congrArg Prod.snd h⟩

def injectEdge (i : Fin k) : Kind.K5.Edge ↪ Edge k :=
  ⟨fun e => (i,e),fun _ _ h => congrArg Prod.snd h⟩

def support (i : Fin k) : Finset (Edge k) := Finset.univ.map (injectEdge i)

theorem mem_support (i : Fin k) (e : Edge k) : e ∈ support i ↔ e.1 = i := by
  rw [support,Finset.mem_map]
  constructor
  · rintro ⟨a,_,rfl⟩
    rfl
  · intro h
    exact ⟨e.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩

def subdivision (i : Fin k) : Subdivision Kind.K5.graph (copies k) where
  branch := injectCopy i
  wire := fun e => (copies k).oneEdge (i,e) (loopless k _)
  interior_avoids_branch := fun e _ => (copies k).oneEdge_noInterior (i,e) _ _
  internal_disjoint := fun e _ _ x hx => ((copies k).oneEdge_noInterior (i,e) (loopless k _) x hx).elim
  edge_disjoint := by
    intro e f hef
    change Disjoint ((copies k).oneEdge (i,e) (loopless k _)).edges
      ((copies k).oneEdge (i,f) (loopless k _)).edges
    rw [Graph.oneEdge_edges,Graph.oneEdge_edges]
    exact Finset.disjoint_singleton.mpr (fun h => hef (congrArg Prod.snd h))

theorem support_occurs (i : Fin k) : IsKuratowski (copies k) (support i) := by
  refine ⟨.K5,subdivision i,?_⟩
  ext e
  rw [Subdivision.mem_edges,support,Finset.mem_map]
  have hw (j : Kind.K5.Edge) : ((subdivision i).wire j).edges = {(i,j)} :=
    (copies k).oneEdge_edges _ (loopless k _)
  simp only [hw,Finset.mem_singleton,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,rfl⟩

private theorem component_step {a b : Vert k} {e : Edge k}
    (h : (copies k).Joins e a b) : a.1 = e.1 ∧ b.1 = e.1 := by
  rcases h with h|h
  · exact ⟨congrArg (fun x => x.1.1) h.symm,congrArg (fun x => x.2.1) h.symm⟩
  · exact ⟨congrArg (fun x => x.2.1) h.symm,congrArg (fun x => x.1.1) h.symm⟩

private theorem component_path {a b : Vert k} (P : (copies k).Path a b)
    (i : Fin (P.length+1)) : (P.vertex i).1 = a.1 := by
  induction i using Fin.induction with
  | zero => rw [P.first]
  | succ i ih =>
    have H := component_step (P.adjacent i)
    exact H.2.trans (H.1.symm.trans ih)

private theorem component_endpoints {a b : Vert k} (P : (copies k).Path a b) : a.1 = b.1 := by
  have H := component_path P (Fin.last P.length)
  rw [P.last] at H
  exact H.symm

private theorem component_branches {g : Kind} (D : Subdivision g.graph (copies k)) :
    ∃ i : Fin k, ∀ b, (D.branch b).1 = i := by
  cases g
  · refine ⟨(D.branch (0 : Fin 5)).1,fun b => ?_⟩
    by_cases h : b = (0 : Fin 5)
    · rw [h]
    · have hp : (0 : Fin 5) < b := lt_of_le_of_ne (Fin.zero_le b) (Ne.symm h)
      exact (component_endpoints (D.wire ⟨(0,b),hp⟩)).symm
  · refine ⟨(D.branch (Sum.inl 0)).1,fun b => ?_⟩
    change Fin 3 ⊕ Fin 3 at b
    cases b with
    | inl a => exact (component_endpoints (D.wire (a,0))).trans (component_endpoints (D.wire (0,0))).symm
    | inr b => exact (component_endpoints (D.wire (0,b))).symm

theorem support_complete (S : Finset (Edge k)) (h : IsKuratowski (copies k) S) :
    ∃ i : Fin k, S = support i := by
  obtain ⟨g,D,rfl⟩ := h
  obtain ⟨i,hi⟩ := component_branches D
  refine ⟨i,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨j,hj⟩ := (D.mem_edges _).mp he
    obtain ⟨l,rfl⟩ := ((D.wire j).mem_edges _).mp hj
    rw [mem_support]
    exact (component_step ((D.wire j).adjacent l)).1.symm.trans
      ((component_path (D.wire j) _).trans (hi _))
  · have hi' : Function.Injective (fun b => (D.branch b).2) := by
      intro a b hab
      exact D.branch.injective (Prod.ext ((hi a).trans (hi b).symm) hab)
    have hcard := Fintype.card_le_of_injective _ hi'
    have hkind : g = Kind.K5 := by
      cases g
      · rfl
      · simp [Kind.Vertex] at hcard
    subst g
    let pick (j : Kind.K5.Edge) := (D.wire j).edge ⟨0,(D.wire j).positive⟩
    have hm (j : Kind.K5.Edge) : pick j ∈ (D.wire j).edges :=
      ((D.wire j).mem_edges _).mpr ⟨_,rfl⟩
    rw [support,Finset.card_map]
    apply Finset.card_le_card_of_injOn pick (fun j _ => (D.mem_edges _).mpr ⟨j,hm j⟩)
    intro a _ b _ hab
    by_contra hn
    exact Finset.disjoint_left.mp (D.edge_disjoint a b hn) (hm a) (hab.symm ▸ hm b)

theorem exact_count (k : ℕ) :
    (kuratowskiSets (copies k) Finset.univ).card = k := by
  have he : kuratowskiSets (copies k) Finset.univ = Finset.univ.image support := by
    ext S
    rw [mem_kuratowskiSets,Finset.mem_image]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨i,rfl⟩ := support_complete S h
      exact ⟨i,Finset.mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨Finset.subset_univ _,support_occurs i⟩
  have hi : Function.Injective (support (k:=k)) := by
    intro i j h
    let e : Edge k := (i,⟨(0,1),by decide⟩)
    exact (mem_support j e).mp (h ▸ (mem_support i e).mpr rfl)
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem lower (D : Drawing (copies k) Finset.univ) : k ≤ D.crossings := by
  have exists_event (i : Fin k) : ∃ t : Fin D.crossings, (D.event t).first.val.1 = i := by
    let edge (a b : Fin 5) (h : a < b) : (Finset.univ : Finset (Edge k)) :=
      ⟨(i,⟨(a,b),h⟩),Finset.mem_univ _⟩
    obtain ⟨t,⟨a,b,h,he⟩,_⟩ := Sweep.clique_event D (injectCopy i) edge (fun _ _ _ => rfl)
    exact ⟨t,by rw [he]⟩
  choose event he using exists_event
  have hi : Function.Injective event :=
    fun i j h => (he i).symm.trans ((congrArg (fun t => (D.event t).first.val.1) h).trans (he j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective event hi

end
end Kuratowski.PL.Sharp
