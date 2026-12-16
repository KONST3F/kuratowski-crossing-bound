import Kuratowski.OpenedSubdivision
import Mathlib.Algebra.BigOperators.Fin

/-! Pruning a routed arrangement.  A local construction may draw extra
closed strands, or auxiliary sides of a triangulation.  Restrict the PL
pieces to the chosen simple wires, retaining exactly those events whose
two fragments survive.  This can only decrease nonnegative weights. -/

namespace Kuratowski.PL.FragmentRecovery.Pieces
open Classical
noncomputable section

variable {L A : Type*} {m : ℕ} (P : Pieces L A m) (live : A → Prop)

def kept (k : Fin m) : Prop := live (P.left k) ∧ live (P.right k)

def indexKept : Fin (Fintype.card {k // P.kept live k}) ≃ {k // P.kept live k} :=
  (Fintype.equivFin _).symm

def prune : Pieces L {a // live a} (Fintype.card {k // P.kept live k}) where
  label := P.label
  arc a := P.arc a.val
  begin a := P.begin a.val
  finish a := P.finish a.val
  geometry_begin a := P.geometry_begin a.val
  geometry_finish a := P.geometry_finish a.val
  injective a := P.injective a.val
  avoids_labels a := P.avoids_labels a.val
  left k := ⟨P.left (P.indexKept live k).val,(P.indexKept live k).property.1⟩
  right k := ⟨P.right (P.indexKept live k).val,(P.indexKept live k).property.2⟩
  point k := P.point (P.indexKept live k).val
  points_inj := P.points_inj.comp (Subtype.val_injective.comp (P.indexKept live).injective)
  event_proper k := P.event_proper (P.indexKept live k).val
  only_crossings a b hab X ha hb := by
    obtain ⟨k,hk,h⟩ := P.only_crossings a.val b.val (fun he => hab (Subtype.ext he)) X ha hb
    have H : P.kept live k := by
      rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact ⟨hl.symm ▸ a.property,hr.symm ▸ b.property⟩
      · exact ⟨hl.symm ▸ b.property,hr.symm ▸ a.property⟩
    obtain ⟨j,hj⟩ := (P.indexKept live).surjective ⟨k,H⟩
    refine ⟨j,?_,?_⟩
    · rw [hj]; exact hk
    · rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact .inl ⟨Subtype.ext (by rw [hj]; exact hl),Subtype.ext (by rw [hj]; exact hr)⟩
      · exact .inr ⟨Subtype.ext (by rw [hj]; exact hl),Subtype.ext (by rw [hj]; exact hr)⟩

theorem cost_prune (cost : A → ℕ) :
    (∑ k, cost ((P.prune live).left k).val * cost ((P.prune live).right k).val) ≤
      ∑ k, cost (P.left k) * cost (P.right k) := by
  let c (k : Fin m) := cost (P.left k) * cost (P.right k)
  change (∑ k, c (P.indexKept live k).val) ≤ ∑ k, c k
  rw [Equiv.sum_comp (P.indexKept live) (fun k => c k.val)]
  let s := Finset.univ.filter (P.kept live)
  have he : ∀ k, k ∈ s ↔ P.kept live k := by simp [s]
  rw [← Finset.sum_subtype s he c]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

namespace Pruned
variable {P} {V E : Type*} {G : Graph V E} {F : Finset E}
variable (S : Subdivision (activeGraph G F) P.opened)

def used (a : A) : Prop := a ∈ S.edges

def wire (e : F) :
    (P.prune (used S)).opened.Path
      (S.branch ((activeGraph G F).ends e).1) (S.branch ((activeGraph G F).ends e).2) where
  length := (S.wire e).length
  positive := (S.wire e).positive
  vertex := (S.wire e).vertex
  edge := ⟨fun i => ⟨(S.wire e).edge i,(S.mem_edges _).mpr
    ⟨e,((S.wire e).mem_edges _).mpr ⟨i,rfl⟩⟩⟩,
    fun _ _ h => (S.wire e).edge.injective (congrArg Subtype.val h)⟩
  first := (S.wire e).first
  last := (S.wire e).last
  adjacent := (S.wire e).adjacent

theorem wire_mem (e : F) (a : {a // used S a}) :
    a ∈ (wire S e).edges ↔ a.val ∈ (S.wire e).edges := by
  rw [Graph.Path.mem_edges,Graph.Path.mem_edges]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,congrArg Subtype.val h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,Subtype.ext h⟩

def restricted : Subdivision (activeGraph G F) (P.prune (used S)).opened where
  branch := S.branch
  wire := wire S
  interior_avoids_branch := S.interior_avoids_branch
  internal_disjoint := S.internal_disjoint
  edge_disjoint e f h := Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp (S.edge_disjoint e f h) ((wire_mem S e a).mp ha) ((wire_mem S f a).mp hb)

variable (noSelf : ∀ (k : Fin m) (e : F),
    P.left k ∈ (S.wire e).edges → P.right k ∉ (S.wire e).edges)

def subdivision : (P.prune (used S)).OpenedSubdivision G F where
  S := restricted S
  cover a := by
    obtain ⟨e,h⟩ := (S.mem_edges a.val).mp a.property
    exact ⟨e,(wire_mem S e a).mpr h⟩
  no_self_event k e hl hr :=
    noSelf (P.indexKept (used S) k).val e ((wire_mem S e _).mp hl) ((wire_mem S e _).mp hr)

theorem weighted (w : E → ℕ) (cost : A → ℕ)
    (matchCost : ∀ (e : F) a, a ∈ (S.wire e).edges → cost a = w e.val) :
    (subdivision S noSelf).recover.certificate.cost w ≤
      ∑ k, cost (P.left k) * cost (P.right k) := by
  let D := subdivision S noSelf
  have H (a : {a // used S a}) : w (D.owner a).val = cost a.val :=
    (matchCost (D.owner a) a.val ((wire_mem S _ a).mp (D.owner_mem a))).symm
  rw [OpenedSubdivision.recover_cost,List.sum_ofFn]
  refine le_trans (le_of_eq ?_) (P.cost_prune (used S) cost)
  exact Finset.sum_congr rfl fun _ _ => congrArg₂ Nat.mul (H _) (H _)

end Pruned
end
end Kuratowski.PL.FragmentRecovery.Pieces

#print axioms Kuratowski.PL.FragmentRecovery.Pieces.Pruned.weighted
