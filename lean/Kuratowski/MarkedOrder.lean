import NativeProtectedAllocation
import CoreShortcut

/-! A common linear order on the original vertices. Each marked branch
has one interval in physical path order, and all marks precede all
prototype nodes. The induced anchor also handles the unique-class
exception for nodal bipartite components. -/
namespace Kuratowski.CoreBridges.Arrange
open Classical Omega Omega.FrameAdapter Omega.Protected
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}
variable [Fintype V] (X : Subdivision k.graph G)

def key (v : V) : Lex (ℕ × ℕ) :=
  if h : MarkOf X v then
    toLex ((Fintype.equivFin k.Edge h.choose).val,h.choose_spec.choose.val)
  else toLex (Fintype.card k.Edge,(Fintype.equivFin V v).val)

theorem key_of_mark {x : V} {e : k.Edge} (i : Fin ((X.wire e).length + 1))
    (h₀ : i ≠ 0) (h₁ : i ≠ Fin.last (X.wire e).length) (hx : (X.wire e).vertex i = x) :
    key X x = toLex ((Fintype.equivFin k.Edge e).val,i.val) := by
  have he : (X.wire e).Interior x := ⟨i,h₀,h₁,hx⟩
  have hm : MarkOf X x := ⟨e,he⟩
  have hn := mark_unique_carrier X hm.choose_spec he
  subst e
  have hi := (X.wire hm.choose).vertex.injective
    (hm.choose_spec.choose_spec.2.2.trans hx.symm)
  rw [key,dite_eq_left hm,hi]

theorem key_eq_of_branch (v : k.Vertex) :
    key X (X.branch v) = toLex (Fintype.card k.Edge,(Fintype.equivFin V (X.branch v)).val) :=
  dite_eq_right (branch_not_mark X ⟨v,rfl⟩)

theorem early {x y : V} (hx : MarkOf X x) (hy : ¬MarkOf X y) : key X x < key X y := by
  rw [key,dite_eq_left hx,key,dite_eq_right hy,Prod.Lex.toLex_lt_toLex]
  exact .inl (Fintype.equivFin k.Edge hx.choose).isLt

theorem key_inj : Function.Injective (key X) := by
  intro x y he
  by_cases hx : MarkOf X x
  · by_cases hy : MarkOf X y
    · obtain ⟨e,i,h₀,h₁,hi⟩ := hx
      obtain ⟨f,j,g₀,g₁,hj⟩ := hy
      rw [key_of_mark X i h₀ h₁ hi,key_of_mark X j g₀ g₁ hj] at he
      have hh := Prod.mk.inj (toLex.injective he)
      have ef := (Fintype.equivFin _).injective (Fin.ext hh.1)
      subst f
      exact hi.symm.trans ((congrArg (X.wire e).vertex (Fin.ext hh.2)).trans hj)
    · exact (ne_of_lt (early X hx hy) he).elim
  · by_cases hy : MarkOf X y
    · exact (ne_of_gt (early X hy hx) he).elim
    · rw [key,dite_eq_right hx,key,dite_eq_right hy] at he
      exact (Fintype.equivFin V).injective (Fin.ext (Prod.mk.inj (toLex.injective he)).2)

@[instance_reducible]
def order : LinearOrder V := LinearOrder.lift' (key X) (key_inj X)

structure Ordered [LinearOrder V] : Prop where
  mark_first : ∀ {x y : V}, MarkOf X x → BranchOf X y → x < y
  comparable : ∀ {e f : k.Edge} {x y : V} (i : Fin ((X.wire e).length+1))
    (j : Fin ((X.wire f).length+1)), i ≠ 0 → i ≠ Fin.last (X.wire e).length →
    j ≠ 0 → j ≠ Fin.last (X.wire f).length → (X.wire e).vertex i=x → (X.wire f).vertex j=y →
    (x < y ↔ (Fintype.equivFin k.Edge e).val < (Fintype.equivFin k.Edge f).val ∨
      e=f ∧ i.val<j.val)

theorem in_order : letI := order X; Ordered X := by
  let := order X
  constructor
  · exact fun hx hy => early X hx (branch_not_mark X hy)
  · intro e f x y i j h₀ h₁ g₀ g₁ hi hj
    change key X x < key X y ↔ _
    rw [key_of_mark X i h₀ h₁ hi,key_of_mark X j g₀ g₁ hj,Prod.Lex.toLex_lt_toLex]
    apply or_congr_right
    apply and_congr_left
    intro _
    constructor
    · exact fun h => (Fintype.equivFin _).injective (Fin.ext h)
    · intro h; subst e; rfl

variable (F : Finset E) (C : Component X F)
def mixed := ∃ x ∈ footLabels X F C, MarkOf X x

def uniqueColour (c : V→Bool) (x : V) : Prop :=
  x ∈ footLabels X F C ∧ ∀ y ∈ footLabels X F C, c y = c x → y=x

theorem uniqueColour_unique (hc : ConnectedAfterTwo G F) (c : V→Bool) {x y : V}
    (hx : uniqueColour X F C c x) (hy : uniqueColour X F C c y) : x=y := by
  by_contra hn
  have hxy : c x ≠ c y := fun h => hn (hy.2 x hx.1 h)
  have sub : footLabels X F C ⊆ {x,y} := by
    intro z hz
    have d : c z = c x ∨ c z = c y := by
      cases h : (c z) <;> cases a : (c x) <;> cases b : (c y) <;> simp_all
    exact Finset.mem_insert.mpr (d.imp (hx.2 z hz) (fun h => Finset.mem_singleton.mpr (hy.2 z hz h)))
  have hb := (three_labels X F C hc).trans (Finset.card_le_card sub)
  rw [Finset.card_pair hn] at hb
  contradiction

variable [LinearOrder V]
def anchor (c : V→Bool) (hc : ConnectedAfterTwo G F) : Foot X F C :=
  if h : ¬mixed X F C ∧ ∃ x, uniqueColour X F C c x then
    ((mem_footLabels X F C _).mp h.2.choose_spec.1).choose
  else chosenFoot X F C hc

theorem mixed_le (c : V→Bool) (hc : ConnectedAfterTwo G F) (hm : mixed X F C)
    (x : V) (hx : x∈footLabels X F C) : (anchor X F C c hc).label.val ≤ x := by
  rw [anchor,dite_eq_right (fun h => h.1 hm)]
  obtain ⟨r,rfl⟩ := (mem_footLabels X F C x).mp hx
  exact chosenFoot_le X F C hc r

theorem anchored_at_mark (ord : Ordered X) (c : V→Bool) (hc : ConnectedAfterTwo G F)
    (hm : mixed X F C) : MarkOf X (anchor X F C c hc).label.val := by
  obtain ⟨x,hx,hmark⟩ := hm
  have h := mixed_le X F C c hc ⟨x,hx,hmark⟩ x hx
  rcases (on_iff_branch_or_mark X _).mp (anchor X F C c hc).label.property with hb|hb
  · exact (not_lt_of_ge h (ord.mark_first hmark hb)).elim
  · exact hb

theorem unique_anchor (c : V→Bool) (hc : ConnectedAfterTwo G F) (hm : ¬mixed X F C)
    (x : V) (hx : uniqueColour X F C c x) : (anchor X F C c hc).label.val = x := by
  have h : ¬mixed X F C ∧ ∃ y, uniqueColour X F C c y := ⟨hm,x,hx⟩
  rw [anchor,dite_eq_left h]
  exact ((mem_footLabels X F C _).mp h.2.choose_spec.1).choose_spec.trans
    (uniqueColour_unique X F C hc c h.2.choose_spec hx)

theorem common_anchor (c : V→Bool) (hc : ConnectedAfterTwo G F)
    (C' : Component X F) (he : footLabels X F C = footLabels X F C') :
    (anchor X F C c hc).label.val = (anchor X F C' c hc).label.val := by
  by_cases h : ¬mixed X F C ∧ ∃ y, uniqueColour X F C c y
  · obtain ⟨hm,x,hx⟩ := h
    have hm' : ¬mixed X F C' := by simpa [mixed,he] using hm
    have hx' : uniqueColour X F C' c x := by simpa [uniqueColour,he] using hx
    rw [unique_anchor X F C c hc hm x hx,unique_anchor X F C' c hc hm' x hx']
  · have h' : ¬(¬mixed X F C' ∧ ∃ y, uniqueColour X F C' c y) :=
      by simpa [uniqueColour,mixed,he] using h
    rw [anchor,dite_eq_right h,anchor,dite_eq_right h',chosenFoot_label,chosenFoot_label]
    apply le_antisymm
    · apply Finset.min'_le
      rw [he]; exact (leastLabel X F C' hc).property
    · apply Finset.min'_le
      rw [← he]; exact (leastLabel X F C hc).property

#print axioms in_order
#print axioms anchored_at_mark
#print axioms unique_anchor
#print axioms common_anchor
end
end Kuratowski.CoreBridges.Arrange
