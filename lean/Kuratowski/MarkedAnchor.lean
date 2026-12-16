import Kuratowski.MarkedBase

/-! All components use the same physical order on carrier marks.
Nodal components have a single departure site; in the triangle regime
it is the unique odd node or (for a monochromatic part) node 2. -/
namespace Kuratowski.OnePart
open Classical CoreBridges ModeII FiniteWitness Six Arrange
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

def shade : {k : Kind} → Subdivision k.graph G → V → Bool
  | .K5, _, _ => false
  | .K33, X, x => decide (∃ i : Fin 3, X.branch (right i)=x)

theorem shade_right (X : Subdivision Kind.K33.graph G) (x : V) :
    shade X x = true ↔ ∃ i : Fin 3, X.branch (right i)=x := by
  rw [shade,decide_eq_true_iff]

theorem shade_left (X : Subdivision Kind.K33.graph G) (a : Fin 3) :
    shade X (X.branch (left a)) = false := by
  rw [Bool.eq_false_iff,Ne,shade_right]
  rintro ⟨b,hb⟩
  have := X.branch.injective hb
  contradiction

theorem site_branch (X : Subdivision k.graph G) (x : On X) {a : k.Vertex}
    (h : X.branch a = x.val) : site X x = .inl a := (lives X x).unique h

theorem site_mark (X : Subdivision k.graph G) (x : On X) {j : k.Edge}
    (h : (X.wire j).Interior x.val) : site X x = .inr j := (lives X x).unique h

theorem valid_mark (M : Mode k) (j : k.Edge) (t : Site k) : M.valid (.inr j) t := by
  cases M <;> cases t <;> trivial

theorem valid_target (M : Mode k) (h : match k, M with | _, .triangle => False | _, _ => True)
    (s : Site k) (a : k.Vertex) : M.valid s (.inl a) := by
  cases M <;> cases s <;> trivial

variable [Fintype V] (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
def hasRight : Prop := ∃ x ∈ footLabels X F C, shade X x = true

def paint : {k : Kind} → (X : Subdivision k.graph G) → (F : Finset E) →
    (C : Component X F) → V → Bool
  | .K5, _, _, _, _ => false
  | .K33, D, F, C, x => if hasRight D F C then shade D x else decide (x = D.branch (left 1))

theorem in_labels (f : Foot X F C) : f.label.val∈footLabels X F C :=
  (mem_footLabels X F C _).mpr ⟨f,rfl⟩

theorem nodal (hm : ¬mixed X F C) (f : Foot X F C) : BranchOf X f.label.val :=
  ((on_iff_branch_or_mark X _).mp f.label.property).resolve_right
    (fun h => hm ⟨_,in_labels X F C f,h⟩)

theorem paint_fixed {C' : Component X F} (he : footLabels X F C = footLabels X F C') :
    paint X F C = paint X F C' := by
  cases k
  · rfl
  · funext x; rw [paint,paint,show hasRight X F C ↔ hasRight X F C' by simp [hasRight,he]]

variable [LinearOrder V]
def departure (hc : ConnectedAfterTwo G F) : Foot X F C :=
  anchor X F C (paint X F C) hc

theorem common_departure (hc : ConnectedAfterTwo G F)
    (C' : Component X F) (he : footLabels X F C = footLabels X F C') :
    (departure X F C hc).label.val = (departure X F C' hc).label.val := by
  unfold departure
  rw [paint_fixed X F C he]
  exact common_anchor _ _ _ _ _ _ he

theorem depart_unique (hc : ConnectedAfterTwo G F) (hm : ¬mixed X F C) (x : V)
    (hx : uniqueColour X F C (shade X) x) :
    (departure X F C hc).label.val = x := by
  by_cases hr : hasRight X F C
  · have eq : paint X F C = shade X := by
      cases k
      · rfl
      · funext v; rw [paint,ite_eq_left hr]
    rw [departure,eq]
    exact unique_anchor X F C _ hc hm x hx
  have all : ∀ t ∈ footLabels X F C, shade X t = false := by
    intro t ht
    exact Bool.eq_false_iff.mpr (fun h => hr ⟨t,ht,h⟩)
  exact hx.2 _ (in_labels X F C _) ((all _ (in_labels X F C _)).trans (all x hx.1).symm)

theorem depart_mark (hc : ConnectedAfterTwo G F) (ord : Ordered X) (hm : mixed X F C) :
    MarkOf X (departure X F C hc).label.val :=
  anchored_at_mark X F C ord _ hc hm

theorem depart_le (hc : ConnectedAfterTwo G F) (hm : mixed X F C) (f : Foot X F C) :
    (departure X F C hc).label.val ≤ f.label.val :=
  mixed_le X F C _ hc hm _ (in_labels X F C f)

section Three
variable (D : Subdivision Kind.K33.graph G) (z : Component D F)

omit [LinearOrder V] in
theorem only_left (hm : ¬mixed D F z) (hr : ¬hasRight D F z) (x : V)
    (hx : x ∈ footLabels D F z) : ∃ a : Fin 3, D.branch (left a)=x := by
  obtain ⟨f,rfl⟩ := (mem_footLabels D F z x).mp hx
  obtain ⟨a,ha⟩ := nodal D F z hm f
  cases a with
  | inl a => exact ⟨a,ha⟩
  | inr a => exact (hr ⟨_,in_labels D F z f,(shade_right D _).mpr ⟨a,ha⟩⟩).elim

theorem left_departure (hc : ConnectedAfterTwo G F) (hm : ¬mixed D F z)
    (hr : ¬hasRight D F z) :
    (departure D F z hc).label.val = D.branch (left 1) := by
  let all := (Finset.univ : Finset (Fin 3)).image (fun a => D.branch (left a))
  have sub : footLabels D F z ⊆ all := by
    intro x hx
    obtain ⟨a,ha⟩ := only_left F D z hm hr x hx
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  have card : all.card ≤ 3 := Finset.card_image_le.trans (by decide)
  have he := Finset.eq_of_subset_of_card_le sub (card.trans (three_labels D F z hc))
  apply unique_anchor D F z _ hc hm
  constructor
  · rw [he]; exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
  · intro y _ h
    simpa [paint,hr] using h

theorem triangle_departure (hc : ConnectedAfterTwo G F) (hG : G.Loopless) (hm : ¬mixed D F z)
    (hD : D.edges ⊆ F) (hT : BaseCase .triangle D F) :
    ((departure D F z hc).label.val = D.branch (left 1) ∨
      ∃ i, (departure D F z hc).label.val = D.branch (right i)) ∧
    ∀ f : Foot D F z, f.label.val ≠ (departure D F z hc).label.val →
      ∃ a, D.branch (left a)=f.label.val := by
  by_cases hr : hasRight D F z
  · obtain ⟨x,hx,hx'⟩ := hr
    obtain ⟨i,rfl⟩ := (shade_right D _).mp hx'
    obtain ⟨h5,⟨C⟩⟩ := hT
    have hu : uniqueColour D F z (shade D) (D.branch (right i)) := by
      refine ⟨hx,?_⟩
      intro y hy he
      obtain ⟨j,rfl⟩ := (shade_right D _).mp (he.trans hx')
      obtain ⟨f,hf⟩ := (mem_footLabels _ _ _ _).mp hy
      obtain ⟨g,hg⟩ := (mem_footLabels _ _ _ _).mp hx
      have eq := component_complementary_foot_unique C hD h5 hG f g (p:=j) (q:=i) hf hg
      rw [eq]
    have ha := depart_unique D F z hc hm _ hu
    refine ⟨.inr ⟨i,ha⟩,?_⟩
    intro f hn
    obtain ⟨b,hb⟩ := nodal D F z hm f
    cases b with
    | inl b => exact ⟨b,hb⟩
    | inr b =>
      have he := hu.2 _ (in_labels D F z f) (((shade_right D _).mpr ⟨b,hb⟩).trans hx'.symm)
      exact (hn (he.trans ha.symm)).elim
  exact ⟨.inl (left_departure F D z hc hm hr),
    fun f _ => only_left F D z hm hr _ (in_labels D F z f)⟩

end Three

theorem valid_departure (M : Mode k) (hc : ConnectedAfterTwo G F) (ord : Ordered X)
    (hG : G.Loopless) (hD : X.edges ⊆ F) (hT : BaseCase M X F) (f : Foot X F C)
    (hn : f.label.val ≠ (departure X F C hc).label.val) :
    M.valid (site X (departure X F C hc).label) (site X f.label) := by
  by_cases hm : mixed X F C
  · obtain ⟨j,hj⟩ := depart_mark X F C hc ord hm
    rw [site_mark X _ hj]
    exact valid_mark _ _ _
  cases M
  · obtain ⟨b,hb⟩ := nodal X F C hm f
    rw [site_branch X _ hb]; exact valid_target _ trivial _ _
  · obtain ⟨b,hb⟩ := nodal X F C hm f
    rw [site_branch X _ hb]; exact valid_target _ trivial _ _
  obtain ⟨ha,hb⟩ := triangle_departure F X C hc hG hm hD hT
  obtain ⟨b,he⟩ := hb f hn
  rw [site_branch X _ he]
  have target : Mode.vertexCode .K33 (left b) ∈ [0,2,4] := by fin_cases b <;> decide
  rcases ha with ha|⟨a,ha⟩
  · rw [site_branch X _ ha.symm]
    exact ⟨by decide,target⟩
  rw [site_branch X _ ha.symm]
  exact ⟨by fin_cases a <;> decide,target⟩

#print axioms common_departure
#print axioms depart_unique
#print axioms valid_departure
end
end Kuratowski.OnePart
