import ProtectedMatching
import Kuratowski.NativeSpanningTree
import OmegaC3

/-! Canonical actual inputs for the protected outside-component matcher:
the least real foot label, a native inclusion-minimal spanning tree,
and finite query indices. -/
namespace Kuratowski.CoreBridges.Omega.Protected
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter Trace LabelContraction BinaryCycles
open scoped BigOperators

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)

omit [LinearOrder V] in
theorem label_nonempty (hConn : ConnectedAfterTwo G F) : (footLabels X F C).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (three_labels X F C hConn))

def leastLabel (hConn : ConnectedAfterTwo G F) : LabelV X F C :=
  ⟨(footLabels X F C).min' (label_nonempty X F C hConn),
    Finset.min'_mem _ (label_nonempty X F C hConn)⟩

def chosenFoot (hConn : ConnectedAfterTwo G F) : Foot X F C :=
  ((mem_footLabels X F C _).mp (leastLabel X F C hConn).property).choose

theorem chosenFoot_label (hConn : ConnectedAfterTwo G F) :
    (chosenFoot X F C hConn).label.val=(leastLabel X F C hConn).val :=
  ((mem_footLabels X F C _).mp (leastLabel X F C hConn).property).choose_spec

theorem chosenFoot_le (hConn : ConnectedAfterTwo G F) (r : Foot X F C) :
    (chosenFoot X F C hConn).label.val ≤ r.label.val := by
  rw [chosenFoot_label]
  exact Finset.min'_le _ _ ((mem_footLabels X F C _).mpr ⟨r,rfl⟩)

def componentTree (hG : G.Loopless) : TreeData (frame X F C).inside :=
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  TreeData.of_connected _ (inside_connected X F C hG)

@[instance_reducible]
def coordOrder (TD : TreeData (frame X F C).inside) (anchor : Foot X F C) :
    LinearOrder (FC X F C TD anchor) :=
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (FC X F C TD anchor) := Fintype.ofFinite _
  LinearOrder.lift' (Fintype.equivFin (FC X F C TD anchor)) (Fintype.equivFin _).injective

def GramInput : Prop :=
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  C3Gram (frame X F C) = @C3Target _ _ _ _ (frame X F C) (Classical.decEq _) inferInstance

/-- All assigned supports are actual original paths. The selected
outgoing singleton assignments are fixed, and request weights are
paid by the injectively assigned path family. -/
def NativeAllocation (chord : E → Prop) (hConn : ConnectedAfterTwo G F)
    (hG : G.IsSimple) (w : E → ℝ) : Prop :=
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  let T := componentTree X F C hG.1
  let anchor := chosenFoot X F C hConn
  letI : LinearOrder (FC X F C T anchor) := coordOrder X F C T anchor
  letI : Fintype (Query X F C T anchor) := Fintype.ofFinite _
  letI : Fintype (TreeData.CleanSets (frame X F C)) := Fintype.ofFinite _
  ∃ g : Query X F C T anchor ↪ TreeData.CleanSets (frame X F C),
    (∀ q, q.support.map (physicalInc X F C T anchor) ⊆ physicalSet X F C (g q)) ∧
    (∀ q : reserved X F C T anchor, g q.val=fixed X F C T anchor q) ∧
    (∀ q, ∃ (s t : LabelV X F C) (P : G.Path s.val t.val), P.edges=physicalSet X F C (g q) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧ ∀ x, P.Interior x → BelongsTo X F C x) ∧
    (∑ q : Query X F C T anchor, PortMatching.weight w
      (q.support.map (physicalInc X F C T anchor))) ≤
      ∑ p : TreeData.CleanSets (frame X F C), PortMatching.weight w (physicalSet X F C p)

theorem native_allocation_of_gram (chord : E → Prop) (hConn : ConnectedAfterTwo G F)
    (hG : G.IsSimple) (w : E → ℝ) (hw : ∀ e, 1≤w e) (hGram : GramInput X F C) :
    NativeAllocation X F C chord hConn hG w := by
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  let T := componentTree X F C hG.1
  let anchor := chosenFoot X F C hConn
  let : LinearOrder (FC X F C T anchor) := coordOrder X F C T anchor
  let : Fintype (Query X F C T anchor) := Fintype.ofFinite _
  let : Fintype (TreeData.CleanSets (frame X F C)) := Fintype.ofFinite _
  obtain ⟨g,hg,hfix,hW⟩ := protected_matching X F C T anchor
    (inside_loops_absent X F C hG.1) hGram w hw
  refine ⟨g,hg,hfix,?_ ,hW⟩
  intro q
  exact clean_set_realize X F C chord (g q).val (g q).property

def DefaultGramInput : Prop :=
  letI : Fintype (Foot X F C) := feetFintype X F C
  letI : Fintype (InsideV X F C) := Fintype.ofFinite _
  letI : Fintype (InsideE X F C) := Fintype.ofFinite _
  C3Gram (frame X F C) = C3Target (frame X F C)

theorem gram_exact_instance (h : DefaultGramInput X F C) : GramInput X F C := by
  let : Fintype (Foot X F C) := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  have g : C3Gram (frame X F C) = C3Target (frame X F C) := h
  exact g.trans (congrArg₂ (fun d q => @C3Target _ _ _ _ (frame X F C) d q)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))


/-- Concrete front door: the caller supplies the original simple graph,
its actual 3-connectivity certificate, the real outside component, and
weights. C3, the tree, the anchor and all query orderings are derived. -/
theorem native_protected_matching (chord : E → Prop)
    (hConn : ConnectedAfterTwo G F) (hG : G.IsSimple)
    (w : E → ℝ) (hw : ∀ e, 1≤w e) :
    NativeAllocation X F C chord hConn hG w :=
  native_allocation_of_gram X F C chord hConn hG w hw
    (gram_exact_instance X F C (omega_gram_exact X F C chord hConn hG))


end
end Kuratowski.CoreBridges.Omega.Protected

