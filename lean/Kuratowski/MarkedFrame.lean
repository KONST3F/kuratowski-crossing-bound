import Kuratowski.QuadraticTrace

/-! Relabel a marked graph as an interior graph, actual foot IDs, and a
canonically indexed terminal clique. Every incidence is unordered. -/
namespace Kuratowski
open scoped Classical
universe u v u' v'
noncomputable section

structure GraphRelabel {V : Type u} {E : Type v} {W : Type u'} {L : Type v'}
    (G : Graph V E) (H : Graph W L) where
  node : V ≃ W
  edge : E ≃ L
  joins : ∀ e a b, G.Joins e a b ↔ H.Joins (edge e) (node a) (node b)

namespace GraphRelabel
variable {V : Type u} {E : Type v} {W : Type u'} {L : Type v'}
variable {G : Graph V E} {H : Graph W L} (I : GraphRelabel G H)
variable {a b : V}

def symm : GraphRelabel H G where
  node := I.node.symm
  edge := I.edge.symm
  joins e a b := by
    simpa only [Equiv.apply_symm_apply] using
      (I.joins (I.edge.symm e) (I.node.symm a) (I.node.symm b)).symm

def path (P : G.Path a b) : H.Path (I.node a) (I.node b) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans I.node.toEmbedding
  edge := P.edge.trans I.edge.toEmbedding
  first := congrArg I.node P.first
  last := congrArg I.node P.last
  adjacent := fun i => (I.joins _ _ _).mp (P.adjacent i)

theorem path_edges (P : G.Path a b) : (I.path P).edges = P.edges.map I.edge.toEmbedding := by
  rw [Graph.Path.edges,Graph.Path.edges,Finset.map_map]
  rfl

theorem path_interior (P : G.Path a b) (w : W) :
    (I.path P).Interior w ↔ P.Interior (I.node.symm w) := by
  constructor
  · rintro ⟨i,h0,h1,hw⟩
    exact ⟨i,h0,h1,I.node.injective (hw.trans (I.node.apply_symm_apply _).symm)⟩
  · rintro ⟨i,h0,h1,hw⟩
    exact ⟨i,h0,h1,(congrArg I.node hw).trans (I.node.apply_symm_apply _)⟩

include I in
theorem simple_forward (hG : G.IsSimple) : H.IsSimple := by
  constructor
  · intro e he
    let f := I.edge.symm e
    have hh := (I.joins f (G.ends f).1 (G.ends f).2).mp (Or.inl rfl)
    have h' : (H.ends e).1 = (H.ends e).2 := he
    rw [show I.edge f=e from I.edge.apply_symm_apply _] at hh
    rcases hh with hh | hh
    · rw [hh] at h'
      exact hG.1 f (I.node.injective h')
    · rw [hh] at h'
      exact hG.1 f (I.node.injective h'.symm)
  · intro e f hef
    let a := I.edge.symm e
    let b := I.edge.symm f
    have h1 : I.edge a = e := I.edge.apply_symm_apply _
    have h2 : I.edge b = f := I.edge.apply_symm_apply _
    have hh := (I.joins b (G.ends b).1 (G.ends b).2).mp (Or.inl rfl)
    rw [h2] at hh
    apply I.edge.symm.injective
    apply hG.2
    apply (I.joins a _ _).mpr
    rw [h1]
    rcases hh with hh | hh
    · rwa [hh] at hef
    · rw [hh] at hef
      exact hef.symm

include I in
theorem simple_iff : G.IsSimple ↔ H.IsSimple := ⟨I.simple_forward,I.symm.simple_forward⟩
end GraphRelabel

namespace MarkedFrame
open LabelContraction
variable {V : Type u} {L : Type v} {C : Type u'} [LinearOrder C] (G : Graph V L) (label : C ↪ V)

abbrev Ordinary (a : V) : Prop := a∉Set.range label
abbrev Interior := {a : V // Ordinary label a}
abbrev Internal := {e : L // Ordinary label (G.ends e).1 ∧ Ordinary label (G.ends e).2}
abbrev Feet :=
  {e : L // (Ordinary label (G.ends e).1 ∧ ¬Ordinary label (G.ends e).2) ∨
    (¬Ordinary label (G.ends e).1 ∧ Ordinary label (G.ends e).2)}
abbrev Pair := {p : C×C // p.1 < p.2}

def labelledNode : Interior label ⊕ C ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val label) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact False.elim (a.2 ⟨b,h.symm⟩)
      · exact False.elim (b.2 ⟨a,h⟩)
      · exact congrArg Sum.inr (label.injective h)
    · intro a
      by_cases h : a∈Set.range label
      · obtain ⟨c,hc⟩ := h
        exact ⟨.inr c,hc⟩
      · exact ⟨.inl ⟨a,h⟩,rfl⟩)

omit [LinearOrder C] in
@[simp] theorem labelledNode_inl (a : Interior label) :
    labelledNode label (.inl a)=a.1 := rfl
omit [LinearOrder C] in
@[simp] theorem labelledNode_inr (c : C) :
    labelledNode label (.inr c)=label c := rfl

def footEnds (f : Feet G label) : Interior label × C :=
  if h : Ordinary label (G.ends f.1).1 then
    (⟨(G.ends f.1).1,h⟩,Classical.choose (Classical.not_not.mp (f.2.resolve_right (fun k => k.1 h)).2))
  else
    (⟨(G.ends f.1).2,(f.2.resolve_left (fun k => h k.1)).2⟩,Classical.choose (Classical.not_not.mp h))

def frame : Frame (Interior label) C (Internal G label) (Feet G label) where
  inside := ⟨fun e => (⟨(G.ends e.1).1,e.2.1⟩,⟨(G.ends e.1).2,e.2.2⟩)⟩
  foot := footEnds G label

omit [LinearOrder C] in
theorem foot_joins (f : Feet G label) :
    G.Joins f.1 (footEnds G label f).1.1 (label (footEnds G label f).2) := by
  unfold footEnds
  split
  · rename_i h
    let hex : ∃ c : C,label c=(G.ends f.1).2 :=
      Classical.not_not.mp (f.2.resolve_right (fun k => k.1 h)).2
    exact Or.inl (Prod.ext rfl (Classical.choose_spec hex).symm)
  · rename_i h
    let hex : ∃ c : C,label c=(G.ends f.1).1 := Classical.not_not.mp h
    exact Or.inr (Prod.ext (Classical.choose_spec hex).symm rfl)

variable (complete : ∀ a b : C, a≠b → ∃ e : L,G.Joins e (label a) (label b))

def cliqueEdge (p : Pair (C:=C)) : L :=
  Classical.choose (complete p.1.1 p.1.2 (ne_of_lt p.2))

theorem clique_joins (p : Pair (C:=C)) :
    G.Joins (cliqueEdge G label complete p) (label p.1.1) (label p.1.2) :=
  Classical.choose_spec (complete p.1.1 p.1.2 (ne_of_lt p.2))

abbrev MarkEdge := FullEdge (C:=C) (E:=Internal G label) (F:=Feet G label)

def labelledEdgeOut : MarkEdge G label → L
  | .inl e => e.1
  | .inr (.inl f) => f.1
  | .inr (.inr p) => cliqueEdge G label complete p

theorem labelledEdgeOut_joins (e : MarkEdge G label) :
    G.Joins (labelledEdgeOut G label complete e)
      (labelledNode label ((full (frame G label)).ends e).1)
      (labelledNode label ((full (frame G label)).ends e).2) := by
  rcases e with e | e
  · exact Or.inl rfl
  rcases e with f | q
  · exact foot_joins G label f
  · exact clique_joins G label complete q

private theorem eq_pairs_of_joins {e : L} {a b c d : V}
    (h : G.Joins e a b) (h' : G.Joins e c d) :
    (a,b)=(c,d) ∨ (a,b)=(d,c) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.symm.trans h')
  · exact Or.inr (h.symm.trans h')
  · exact Or.inr (congrArg Prod.swap (h.symm.trans h'))
  · exact Or.inl (congrArg Prod.swap (h.symm.trans h'))

private theorem both_label_clique (p : Pair (C:=C)) :
    ¬Ordinary label (G.ends (cliqueEdge G label complete p)).1 ∧
    ¬Ordinary label (G.ends (cliqueEdge G label complete p)).2 := by
  have h (c : C) : ¬Ordinary label (label c) := fun h => h ⟨c,rfl⟩
  rcases clique_joins G label complete p with h' | h'
  · rw [h']
    exact ⟨h p.1.1,h p.1.2⟩
  · rw [h']
    exact ⟨h p.1.2,h p.1.1⟩

theorem labelledEdgeOut_injective : Function.Injective (labelledEdgeOut G label complete) := by
  intro e f h
  rcases e with e | e <;> rcases f with f | f
  · exact congrArg Sum.inl (Subtype.ext h)
  · rcases f with f | f
    · have h' : e.1=f.1 := h
      rcases f.2 with hf|hf
      · exact (hf.2 (h' ▸ e.2.2)).elim
      · exact (hf.1 (h' ▸ e.2.1)).elim
    · change e.1=cliqueEdge G label complete f at h
      exact ((both_label_clique G label complete f).1 (h ▸ e.2.1)).elim
  · rcases e with e | e
    · have h' : e.1=f.1 := h
      rcases e.2 with he|he
      · exact (he.2 (h'.symm ▸ f.2.2)).elim
      · exact (he.1 (h'.symm ▸ f.2.1)).elim
    · change cliqueEdge G label complete e=f.1 at h
      exact ((both_label_clique G label complete e).1 (h.symm ▸ f.2.1)).elim
  · rcases e with e | e <;> rcases f with f | f
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · change e.1=cliqueEdge G label complete f at h
      rcases e.2 with he|he
      · exact ((both_label_clique G label complete f).1 (h ▸ he.1)).elim
      · exact ((both_label_clique G label complete f).2 (h ▸ he.2)).elim
    · change cliqueEdge G label complete e=f.1 at h
      rcases f.2 with hf|hf
      · exact ((both_label_clique G label complete e).1 (h.symm ▸ hf.1)).elim
      · exact ((both_label_clique G label complete e).2 (h.symm ▸ hf.2)).elim
    · have he := clique_joins G label complete e
      have hf := clique_joins G label complete f
      change cliqueEdge G label complete e = cliqueEdge G label complete f at h
      have hh := eq_pairs_of_joins G he (h.symm ▸ hf)
      rcases hh with hh | hh
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Prod.ext
          (label.injective (congrArg Prod.fst hh)) (label.injective (congrArg Prod.snd hh))))
      · have hx := label.injective (congrArg Prod.fst hh)
        have hy := label.injective (congrArg Prod.snd hh)
        have hl := e.2
        rw [hx,hy] at hl
        exact (lt_asymm hl f.2).elim

theorem labelledEdgeOut_surjective (hG : G.IsSimple) :
    Function.Surjective (labelledEdgeOut G label complete) := by
  intro e
  by_cases h0 : Ordinary label (G.ends e).1 <;> by_cases h1 : Ordinary label (G.ends e).2
  · exact ⟨.inl ⟨e,h0,h1⟩,rfl⟩
  · exact ⟨.inr (.inl ⟨e,Or.inl ⟨h0,h1⟩⟩),rfl⟩
  · exact ⟨.inr (.inl ⟨e,Or.inr ⟨h0,h1⟩⟩),rfl⟩
  · obtain ⟨a,ha⟩ := Classical.not_not.mp h0
    obtain ⟨b,hb⟩ := Classical.not_not.mp h1
    have hab : a≠b := fun hh => hG.1 e (ha.symm.trans ((congrArg label hh).trans hb))
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨.inr (.inr ⟨(a,b),h⟩),?_⟩
      change cliqueEdge G label complete ⟨(a,b),h⟩=e
      exact hG.2 (by simpa only [ha,hb] using clique_joins G label complete ⟨(a,b),h⟩)
    · refine ⟨.inr (.inr ⟨(b,a),h⟩),?_⟩
      change cliqueEdge G label complete ⟨(b,a),h⟩=e
      exact hG.2 (by simpa only [ha,hb] using (clique_joins G label complete ⟨(b,a),h⟩).symm)

def relabel (hG : G.IsSimple) : GraphRelabel (full (frame G label)) G where
  node := labelledNode label
  edge := Equiv.ofBijective (labelledEdgeOut G label complete)
    ⟨labelledEdgeOut_injective G label complete,labelledEdgeOut_surjective G label complete hG⟩
  joins e a b := by
    have hh := labelledEdgeOut_joins G label complete e
    constructor
    · intro h
      rcases h with h | h
      · rwa [h] at hh
      · rw [h] at hh
        exact hh.symm
    · intro he
      change G.Joins (labelledEdgeOut G label complete e) (labelledNode label a) (labelledNode label b) at he
      rcases eq_pairs_of_joins G hh he with h | h
      · exact Or.inl (Prod.ext ((labelledNode label).injective (congrArg Prod.fst h))
                              ((labelledNode label).injective (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext ((labelledNode label).injective (congrArg Prod.fst h))
                              ((labelledNode label).injective (congrArg Prod.snd h)))

#print axioms GraphRelabel.path
#print axioms relabel
end MarkedFrame
end
end Kuratowski
