import Kuratowski.BGInterior
import Kuratowski.MarkedFrame

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))

def BGStage.label : ↥R ↪ A.Node where
  toFun c := Classical.choose (A.terminals c.1 c.2)
  inj' a b h := Subtype.ext ((Classical.choose_spec (A.terminals a.1 a.2)).symm.trans
    ((congrArg A.embed.branch h).trans (Classical.choose_spec (A.terminals b.1 b.2))))

@[simp] theorem BGStage.label_branch (c : ↥R) : A.embed.branch (A.label c)=c.1 :=
  Classical.choose_spec (A.terminals c.1 c.2)

theorem BGStage.ordinary_iff (a : A.Node) :
    MarkedFrame.Ordinary A.label a ↔ A.embed.branch a∉R := by
  constructor
  · intro hn h
    let c : ↥R := ⟨A.embed.branch a,h⟩
    exact hn ⟨c,A.embed.branch.injective (A.label_branch c)⟩
  · rintro hn ⟨c,rfl⟩
    exact hn (by rw [A.label_branch]; exact c.2)

def BGStage.frame : Frame (MarkedFrame.Interior A.label) ↥R
    (MarkedFrame.Internal A.graph A.label) (MarkedFrame.Feet A.graph A.label) :=
  MarkedFrame.frame A.graph A.label

private theorem unit_joins_to_stage {j : A.Edge} {a b : A.Node} {e : E}
    (hu : (A.embed.wire j).length=1) (he : e∈(A.embed.wire j).edges)
    (h : G.Joins e (A.embed.branch a) (A.embed.branch b)) : A.graph.Joins j a b := by
  let P := A.embed.wire j
  obtain ⟨i,hi⟩ := P.mem_edges e |>.mp he
  have hi₀ : i.castSucc=0 := Fin.ext (by
    have hh := i.isLt
    change i.val<(A.embed.wire j).length at hh
    change i.val=0
    omega)
  have hi₁ : i.succ=Fin.last P.length := Fin.ext (by
    have hh := i.isLt
    change i.val<(A.embed.wire j).length at hh
    change i.val+1=(A.embed.wire j).length
    omega)
  have hj := P.adjacent i
  rw [hi,hi₀,hi₁,P.first,P.last] at hj
  rcases hj with hj | hj <;> rcases h with h | h
  · have hh := hj.symm.trans h
    exact Or.inl (Prod.ext (A.embed.branch.injective (congrArg Prod.fst hh))
                           (A.embed.branch.injective (congrArg Prod.snd hh)))
  · have hh := hj.symm.trans h
    exact Or.inr (Prod.ext (A.embed.branch.injective (congrArg Prod.fst hh))
                           (A.embed.branch.injective (congrArg Prod.snd hh)))
  · have hh := hj.symm.trans h
    exact Or.inr (Prod.ext (A.embed.branch.injective (congrArg Prod.snd hh))
                           (A.embed.branch.injective (congrArg Prod.fst hh)))
  · have hh := hj.symm.trans h
    exact Or.inl (Prod.ext (A.embed.branch.injective (congrArg Prod.snd hh))
                           (A.embed.branch.injective (congrArg Prod.fst hh)))

theorem BGStage.clique_complete (complete : CompleteTerminals G R) :
    ∀ c d : ↥R, c≠d → ∃ j : A.Edge, A.graph.Joins j (A.label c) (A.label d) := by
  intro c d hcd
  obtain ⟨e,he⟩ := complete _ c.2 _ d.2 (fun h => hcd (Subtype.ext h))
  have heR : e∈terminalEdges G R := by
    rw [mem_terminalEdges]
    rcases he with h|h
    · simpa only [h] using And.intro c.2 d.2
    · simpa only [h] using And.intro d.2 c.2
  obtain ⟨j,hj⟩ := A.unit_protected e heR
  have hlen : (A.embed.wire j).length=1 := by rw [←wire_card,hj]; simp
  have hm : e∈(A.embed.wire j).edges := hj.symm ▸ Finset.mem_singleton_self e
  have hn : G.Joins e (A.embed.branch (A.label c)) (A.embed.branch (A.label d)) := by
    simpa only [A.label_branch] using he
  exact ⟨j,unit_joins_to_stage A hlen hm hn⟩

def BGStage.frameRelabel (complete : CompleteTerminals G R) :
    GraphRelabel (full A.frame) A.graph :=
  MarkedFrame.relabel A.graph A.label (A.clique_complete complete) A.simple

theorem BGStage.frame_simple (complete : CompleteTerminals G R) :
    (full A.frame).IsSimple := (A.frameRelabel complete).simple_iff.mpr A.simple

theorem BGStage.frame_vertex_card (complete : CompleteTerminals G R) :
    letI := A.nodeFinite
    letI : Fintype (MarkedFrame.Interior A.label) := Fintype.ofFinite _
    4≤Fintype.card (MarkedFrame.Interior A.label ⊕ ↥R) := by
  classical
  let := A.nodeFinite
  let : Fintype (MarkedFrame.Interior A.label) := Fintype.ofFinite _
  exact (Fintype.card_congr (A.frameRelabel complete).node).symm ▸ A.size

theorem BGStage.frame_connectivity (complete : CompleteTerminals G R) :
    FullConnection A.frame := by
  let I := A.frameRelabel complete
  constructor
  intro X hx a b hab ha hb
  let Y := X.map I.node.toEmbedding
  have hy : Y.card<3 := by rw [Finset.card_map]; omega
  have ha' : I.node a∉Y := fun h => ha (by simpa only [Equiv.symm_apply_apply] using Finset.mem_map_equiv.mp h)
  have hb' : I.node b∉Y := fun h => hb (by simpa only [Equiv.symm_apply_apply] using Finset.mem_map_equiv.mp h)
  obtain left | ⟨P,hP⟩ := A.connected Y hy (I.node a) (I.node b) ha' hb'
  · exact (hab (I.node.injective left.1)).elim
  · let Q := I.symm.path P
    let qa := I.node.symm_apply_apply a
    let qb := I.node.symm_apply_apply b
    refine ⟨Q.adjust qa qb,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := Q.adjust_vertex qa qb i
    have hJ : Q.vertex j∈X := hj.symm ▸ hi
    exact hP j ((I.node.apply_symm_apply (P.vertex j)) ▸ Finset.mem_map_of_mem I.node.toEmbedding hJ)

theorem BGStage.frame_interior_connected (hA : A.InteriorConnected)
    (a b : MarkedFrame.Interior A.label) (hab : a≠b) :
    Nonempty (A.frame.inside.Path a b) := by
  have ha : a.1∉A.terminalPositions :=
    fun h => (A.ordinary_iff a.1).mp a.2 ((A.mem_terminalPositions _).mp h)
  have hb : b.1∉A.terminalPositions :=
    fun h => (A.ordinary_iff b.1).mp b.2 ((A.mem_terminalPositions _).mp h)
  obtain han | ⟨P,hP⟩ := hA a.1 b.1 ha hb
  · exact (hab (Subtype.ext han.1)).elim
  · have hin (i : Fin (P.length+1)) : MarkedFrame.Ordinary A.label (P.vertex i) :=
      (A.ordinary_iff _).mpr (fun h => hP _ ((A.mem_terminalPositions _).mpr h))
    have hi (i : Fin P.length) :
        MarkedFrame.Ordinary A.label (A.graph.ends (P.edge i)).1 ∧
        MarkedFrame.Ordinary A.label (A.graph.ends (P.edge i)).2 := by
      rcases P.adjacent i with h|h
      · rw [h]; exact ⟨hin _,hin _⟩
      · rw [h]; exact ⟨hin _,hin _⟩
    refine ⟨⟨P.length,P.positive,
      ⟨fun i => ⟨P.vertex i,hin i⟩,fun _ _ h => P.vertex.injective (congrArg Subtype.val h)⟩,
      ⟨fun i => ⟨P.edge i,hi i⟩,fun _ _ h => P.edge.injective (congrArg Subtype.val h)⟩,
      Subtype.ext P.first,Subtype.ext P.last,?_⟩⟩
    intro i
    rcases P.adjacent i with h|h
    · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

#print axioms BGStage.frameRelabel
#print axioms BGStage.frame_connectivity
#print axioms BGStage.frame_interior_connected
end
end Kuratowski.UnitRouting.Stage
