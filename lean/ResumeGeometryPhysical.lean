import ResumeGeometryRib

/-! The orientation on a wire is selected by the marked side in the
prototype. The common paid physical edge for all its exits is the
last edge in that orientation, including at the existing crossing. -/
namespace Kuratowski.OnePart.Mode
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}
variable (M : Mode k) (D : Subdivision k.graph G)

def strand (i : k.Edge) : G.Path (D.branch (M.startNode i)) (D.branch (M.endNode i)) :=
  if h : M.reversed i then
    (D.wire i).reverse.relabelEnds (by simp [startNode,h]) (by simp [endNode,h])
  else (D.wire i).relabelEnds (by simp [startNode,h]) (by simp [endNode,h])

theorem strand_edges (i : k.Edge) : (M.strand D i).edges = (D.wire i).edges := by
  simp only [strand]
  split <;> simp [Graph.Path.relabelEnds_edges]

theorem strand_marks (i : k.Edge) (x : V) :
    (M.strand D i).Interior x ↔ (D.wire i).Interior x := by
  simp only [strand]
  split <;> simp [Graph.Path.relabelEnds_interior]

def count (i : k.Edge) := (M.strand D i).length - 1
theorem count_lt (i : k.Edge) : M.count D i < (M.strand D i).length := by
  have := (M.strand D i).positive
  unfold count
  omega

def payIndex (i : k.Edge) := (⟨M.count D i,M.count_lt D i⟩ : Fin (M.strand D i).length)

def physical : Physical D where
  atWire i := (M.strand D i).edge (M.payIndex D i)
  onWire i := by
    rw [← M.strand_edges D i,Graph.Path.mem_edges]
    exact ⟨_,rfl⟩

theorem wire_exists (i : k.Edge) (j : Fin (M.strand D i).length) :
    (M.strand D i).edge j ∈ D.edges := by
  rw [Subdivision.mem_edges]
  exact ⟨i,by rw [← M.strand_edges D i,Graph.Path.mem_edges]; exact ⟨j,rfl⟩⟩

theorem physical_mem (i : k.Edge) : (M.physical D).atWire i ∈ D.edges :=
  M.wire_exists D i _

theorem physical_inj : Function.Injective (M.physical D).atWire := by
  intro i j he
  by_contra hn
  exact Finset.disjoint_left.mp (D.edge_disjoint i j hn)
    ((M.physical D).onWire i) (he.symm ▸ (M.physical D).onWire j)

def index (i : k.Edge) (j : ℕ) : Fin (M.strand D i).length :=
  ⟨min j (M.count D i),lt_of_le_of_lt (min_le_right _ _) (M.count_lt D i)⟩

theorem index_tail (i : k.Edge) {j : ℕ} (hj : M.count D i ≤ j) :
    M.index D i j = M.payIndex D i := Fin.ext (min_eq_right hj)

def mark (i : k.Edge) (j : Fin (M.count D i)) :=
  (M.strand D i).vertex (M.index D i j.val).succ

theorem index_in (i : k.Edge) {j : ℕ} (hj : j ≤ M.count D i) :
    (M.index D i j).val = j := min_eq_left hj

theorem mark_injective (i : k.Edge) : Function.Injective (M.mark D i) := by
  intro j l he
  have h := congrArg Fin.val ((M.strand D i).vertex.injective he)
  simp only [Fin.val_succ,M.index_in D i j.isLt.le,M.index_in D i l.isLt.le] at h
  exact Fin.ext (Nat.succ.inj h)

theorem mark_interior (i : k.Edge) (j : Fin (M.count D i)) : (D.wire i).Interior (M.mark D i j) := by
  apply (M.strand_marks D i _).mp
  refine ⟨_,Fin.succ_ne_zero _,?_,rfl⟩
  intro he
  have h := congrArg Fin.val he
  simp only [Fin.val_succ,Fin.val_last,M.index_in D i j.isLt.le] at h
  have := M.count_lt D i
  omega

theorem exists_mark (i : k.Edge) {x : V} (h : (D.wire i).Interior x) :
    ∃ j, M.mark D i j = x := by
  obtain ⟨t,h₀,h₁,rfl⟩ := (M.strand_marks D i x).mpr h
  have gt : t.val ≠ 0 := fun he => h₀ (Fin.ext he)
  have lt : t.val ≠ (M.strand D i).length := fun he => h₁ (Fin.ext he)
  have low : t.val-1 < M.count D i := by unfold count; omega
  refine ⟨⟨_,low⟩,congrArg (M.strand D i).vertex (Fin.ext ?_)⟩
  rw [Fin.val_succ]
  change (M.index D i (t.val - 1)).val + 1 = t.val
  rw [M.index_in D i low.le]
  omega

abbrev Mark := Σ i : k.Edge, Fin (M.count D i)
abbrev Place := k.Vertex ⊕ M.Mark D

def placement : M.Place D → V
  | .inl v => D.branch v
  | .inr ⟨i,j⟩ => M.mark D i j

theorem placement_on (a : M.Place D) : OnCore D (M.placement D a) := by
  rcases a with v|⟨i,j⟩
  · exact branch_on D v
  · exact (on_iff_branch_or_mark D _).mpr (.inr ⟨i,M.mark_interior D i j⟩)

theorem placement_injective : Function.Injective (M.placement D) := by
  rintro (v|⟨i,j⟩) (w|⟨k,l⟩) h <;> simp only [placement] at h
  · exact congrArg Sum.inl (D.branch.injective h)
  · exact (D.interior_avoids_branch k v (h.symm ▸ M.mark_interior D k l)).elim
  · exact (D.interior_avoids_branch i w (h ▸ M.mark_interior D i j)).elim
  · have eq := mark_unique_carrier D (M.mark_interior D i j) (h.symm ▸ M.mark_interior D k l)
    subst k
    rw [M.mark_injective D i h]

def positions : M.Place D ≃ On D := Equiv.ofBijective
  (fun a => ⟨M.placement D a,M.placement_on D a⟩) <| by
    constructor
    · exact fun _ _ h => M.placement_injective D (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      rcases (on_iff_branch_or_mark D _).mp hx with ⟨a,ha⟩|⟨i,hi⟩
      · exact ⟨.inl a,Subtype.ext ha⟩
      · obtain ⟨j,rfl⟩ := M.exists_mark D i hi
        exact ⟨.inr ⟨i,j⟩,rfl⟩

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.positions
#print axioms Kuratowski.OnePart.Mode.physical_inj
