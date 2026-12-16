import Kuratowski.MarkedPaymentPool

/-! The four support types common to all labelled layouts. A pool is
a filter of the actual finite family of subdivision edge sets, not an
extra family of paid copies of a subdivision. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def couple (i j : P.Part) (S : Finset E) :=
  i≠j ∧ (S ∩ P.zone i).Nonempty ∧ (S ∩ P.zone j).Nonempty ∧
  S \ P.D.edges ⊆ P.zone i ∪ P.zone j

def singles (S : Finset E) := ∃ i, P.sole i S
def doubles (S : Finset E) := ∃ i j, P.couple i j S
def ribbed (S : Finset E) := ∃ e ∈ S \ P.D.edges, chord P.D e

theorem zone_fresh {i : P.Part} {x : E} (h : x ∈ P.zone i) : x∉P.D.edges :=
  fun hc => Finset.disjoint_left.mp (P.off_core i) hc h

theorem two_hit {S : Finset E} {i j : P.Part} (h : P.couple i j S) :
    (S \ P.D.edges).Nonempty := by
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_sdiff.mpr ⟨a,P.zone_fresh b⟩⟩

theorem either_owner {S : Finset E} {i j u : P.Part} (h : P.couple i j S)
    (hu : (S ∩ P.zone u).Nonempty) : u=i ∨ u=j := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp (h.2.2.2 (Finset.mem_sdiff.mpr ⟨a,P.zone_fresh b⟩)) with e|e
  · exact .inl (P.zone_identifies b e)
  · exact .inr (P.zone_identifies b e)

theorem couple_identifies {S : Finset E} {i j u v : P.Part}
    (h : P.couple i j S) (g : P.couple u v S) :
    (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  rcases P.either_owner g h.2.1 with h₀|h₀ <;>
      rcases P.either_owner g h.2.2.1 with h₁|h₁
  · exact (h.1 (h₀.trans h₁.symm)).elim
  · exact .inl ⟨h₀,h₁⟩
  · exact .inr ⟨h₀,h₁⟩
  · exact (h.1 (h₀.trans h₁.symm)).elim

theorem singles_no_doubles {S : Finset E} (h : P.singles S) : ¬P.doubles S := by
  obtain ⟨i,_,hi⟩ := h
  have eq {j : P.Part} (hj : (S ∩ P.zone j).Nonempty) : j=i := by
    obtain ⟨x,hx⟩ := hj
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact P.zone_identifies b (hi (Finset.mem_sdiff.mpr ⟨a,P.zone_fresh b⟩))
  rintro ⟨j,l,hne,hj,hl,_⟩
  exact hne ((eq hj).trans (eq hl).symm)

theorem singles_no_rib {S : Finset E} (h : P.singles S) : ¬P.ribbed S := by
  obtain ⟨i,_,hi⟩ := h
  rintro ⟨e,he,hc⟩
  exact P.off_chord i (hi he) hc

theorem doubles_no_rib {S : Finset E} (h : P.doubles S) : ¬P.ribbed S := by
  obtain ⟨i,j,_,_,_,hi⟩ := h
  rintro ⟨e,he,hc⟩
  rcases Finset.mem_union.mp (hi he) with h|h
  · exact P.off_chord i h hc
  · exact P.off_chord j h hc

variable [Fintype E]
def pool (f : Finset E → Prop) : Finset (Finset E) := (kuratowskiSets G F).filter f

omit [Fintype V] [LinearOrder V] in
theorem disjoint_pool {f g : Finset E → Prop} (d : ∀ S, f S → ¬g S) :
    Disjoint (pool (G:=G) (F:=F) f) (pool (G:=G) (F:=F) g) := by
  exact Finset.disjoint_left.mpr fun S h t => d S (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp t).2

def singlePool := pool (G:=G) (F:=F) P.singles
def doublePool := pool (G:=G) (F:=F) P.doubles
def ribPool := pool (G:=G) (F:=F) P.ribbed

theorem total_budget (w : E → ℕ) :
    edgeMass w P.D.edges + (∑ S ∈ P.singlePool,edgeMass w S) +
    (∑ S ∈ P.doublePool,edgeMass w S) + (∑ S ∈ P.ribPool,edgeMass w S) ≤
      weightedCount G w F := by
  let X : Finset (Finset E) := {P.D.edges}
  have single : P.D.edges ∉ P.singlePool := by
    intro hs
    obtain ⟨_,h,_⟩ := (Finset.mem_filter.mp hs).2
    simp at h
  have h2 : P.D.edges ∉ P.doublePool := by
    intro hs
    obtain ⟨_,_,h⟩ := (Finset.mem_filter.mp hs).2
    simpa using P.two_hit h
  have h3 : P.D.edges ∉ P.ribPool := by
    intro hs
    obtain ⟨e,he,_⟩ := (Finset.mem_filter.mp hs).2
    simp at he
  have ha : Disjoint X P.singlePool := Finset.disjoint_singleton_left.mpr single
  have hb : Disjoint (X∪P.singlePool) P.doublePool :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr h2,
      disjoint_pool (fun _ => P.singles_no_doubles)⟩
  have hc : Disjoint (X∪P.singlePool∪P.doublePool) P.ribPool :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr h3,disjoint_pool (fun _ => P.singles_no_rib)⟩,
      disjoint_pool (fun _ => P.doubles_no_rib)⟩
  have hx : X ⊆ kuratowskiSets G F :=
    Finset.singleton_subset_iff.mpr ((mem_kuratowskiSets _ _ _).mpr ⟨P.inside,⟨k,P.D,rfl⟩⟩)
  have he : edgeMass w P.D.edges = ∑ S ∈ X, edgeMass w S :=
    (Finset.sum_singleton _ _).symm
  rw [he,← Finset.sum_union ha,← Finset.sum_union hb,← Finset.sum_union hc]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset
    (Finset.union_subset (Finset.union_subset hx (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _))

def oldCost (B : Physical P.D) (w : E → ℕ) :=
  ∑ r : P.Thread,w (P.edge r) * ((P.old B r).map w).sum

def localCost (w : E → ℕ) :=
  ∑ q : P.Local,edgeMass w q.2.val

theorem single_budget (B : Physical P.D) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    P.oldCost B w + P.localCost w ≤ ∑ S ∈ P.singlePool,edgeMass w S := by
  let pay : P.Part → ℕ := Sum.elim (fun C =>
    (∑ l : P.Out C,w l.val.val.edge.val * ((P.old B (.inl ⟨C,l⟩)).map w).sum) +
    (∑ q : P.PairKey C,edgeMass w q.val)) (fun e =>
      w e.val * ((P.old B (.inr e)).map w).sum)
  have cost : P.oldCost B w + P.localCost w = ∑ i,pay i := by
    unfold oldCost localCost
    rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sum_type]
    simp only [pay,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,edge]
    exact Nat.add_right_comm _ _ _
  rw [cost]
  refine sum_cell _ _ _ P.purse ?_ ?_ ?_
  · intro i S h
    obtain ⟨hk,hs⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hk,i,hs⟩
  · intro i j S h g
    exact P.sole_disjoint (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2
  · rintro (C|e)
    · exact P.component_cost C B w hw
    · exact P.extra_cost B e w hw

#print axioms total_budget
#print axioms single_budget
end Plan
end
end Kuratowski.OnePart
