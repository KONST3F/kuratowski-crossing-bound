import Kuratowski.BGRootFan

namespace Kuratowski.UnitRouting.Stage

universe u v
open Split
variable {V : Type u} {E : Type v}
variable [DecidableEq V] [Fintype E]
variable (G : Graph V E) (R : Finset V)

def terminalEdges : Finset E :=
  Finset.univ.filter fun e => (G.ends e).1∈R ∧ (G.ends e).2∈R

@[simp] theorem mem_terminalEdges (e : E) :
    e∈terminalEdges G R ↔ (G.ends e).1∈R ∧ (G.ends e).2∈R := by simp [terminalEdges]

def terminalPrototype :
    Graph (ULift.{v} ↥R) (ULift.{u} ↥(terminalEdges G R)) where
  ends e := (⟨⟨(G.ends e.down.1).1,((mem_terminalEdges G R e.down.1).mp e.down.2).1⟩⟩,
             ⟨⟨(G.ends e.down.1).2,((mem_terminalEdges G R e.down.1).mp e.down.2).2⟩⟩)

def terminalBranch : ULift.{v} ↥R ↪ V :=
  ⟨fun a => a.down.1,fun _ _ h => ULift.ext (Subtype.ext h)⟩

theorem terminalPrototype_simple (hG : G.IsSimple) : (terminalPrototype G R).IsSimple := by
  constructor
  · intro e h
    exact hG.1 e.down.1 (congrArg (fun x : ULift.{v} ↥R => x.down.1) h)
  · intro e f h
    have hh : G.Joins e.down.1 (G.ends f.down.1).1 (G.ends f.down.1).2 := by
      rcases h with h | h
      · exact Or.inl (Prod.ext (congrArg (fun x => x.1.down.1) h)
          (congrArg (fun x => x.2.down.1) h))
      · exact Or.inr (Prod.ext (congrArg (fun x => x.1.down.1) h)
          (congrArg (fun x => x.2.down.1) h))
    exact ULift.ext (Subtype.ext (hG.2 hh))

def terminalSubdivision (hG : G.Loopless) : Subdivision (terminalPrototype G R) G where
  branch := terminalBranch R
  wire := fun e => oneWire (hG e.down.1) (Or.inl rfl)
  interior_avoids_branch := fun e a => oneWire_interior_empty (hG e.down.1) (Or.inl rfl) _
  internal_disjoint := fun e _ _ v h _ => oneWire_interior_empty (hG e.down.1) (Or.inl rfl) v h
  edge_disjoint := by
    intro e f h
    apply Finset.disjoint_left.mpr
    intro j he hf
    have he' := oneWire_edge (hG e.down.1) (Or.inl rfl) he
    have hf' := oneWire_edge (hG f.down.1) (Or.inl rfl) hf
    exact h (ULift.ext (Subtype.ext (he'.symm.trans hf')))

theorem used_terminal_mem (hG : G.Loopless) : ∀ v, subdividedUses (terminalSubdivision G R hG) v → v∈R := by
  intro v hv
  rcases hv with ⟨a,ha⟩ | ⟨e,he⟩
  · exact ha ▸ a.down.2
  · exact False.elim (oneWire_interior_empty (hG e.down.1) (Or.inl rfl) v he)

theorem terminal_wire_edges (hG : G.Loopless) (e : ULift.{u} ↥(terminalEdges G R)) :
    ((terminalSubdivision G R hG).wire e).edges={e.down.1} := by
  ext f
  constructor
  · exact fun h => Finset.mem_singleton.mpr (oneWire_edge (hG e.down.1) (Or.inl rfl) h)
  · intro h
    have hh := Finset.mem_singleton.mp h
    subst f
    exact (((terminalSubdivision G R hG).wire e).mem_edges _).mpr
      ⟨⟨0,((terminalSubdivision G R hG).wire e).positive⟩,rfl⟩

theorem terminalDeletionConnectivity
    (hc : ∀ a∈R, ∀ b∈R, a≠b → ∃ e : E, G.Joins e a b) :
    ThreeConnectedOnDeletion (terminalPrototype G R) := by
  classical
  intro X _ a b ha hb
  by_cases hab : a=b
  · exact Or.inl ⟨hab,ha⟩
  have hab' : a.down.1≠b.down.1 := fun h => hab (ULift.ext (Subtype.ext h))
  obtain ⟨e,he⟩ := hc a.down.1 a.down.2 b.down.1 b.down.2 hab'
  have heR : e∈terminalEdges G R := by
    rw [mem_terminalEdges]
    rcases he with h | h
    · simp [h]
    · simp [h]
  let f : ULift.{u} ↥(terminalEdges G R) := ⟨⟨e,heR⟩⟩
  have hf : (terminalPrototype G R).Joins f a b := by
    rcases he with h | h
    · exact Or.inl (Prod.ext (ULift.ext (Subtype.ext (congrArg Prod.fst h)))
                             (ULift.ext (Subtype.ext (congrArg Prod.snd h))))
    · exact Or.inr (Prod.ext (ULift.ext (Subtype.ext (congrArg Prod.fst h)))
                             (ULift.ext (Subtype.ext (congrArg Prod.snd h))))
  refine Or.inr ⟨oneWire hab hf,fun i => ?_⟩
  refine Fin.cases ha (fun _ => hb) i

noncomputable def BGSeed (U₀ : Finset V) (r : V) (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card)
    (hG : G.IsSimple) (complete : ∀ a∈R, ∀ b∈R, a≠b → ∃ e : E, G.Joins e a b)
    (F : RootFan G R r) : BGStage.{u,v,max u v} G R U₀ (terminalEdges G R) := by
  classical
  let D := terminalSubdivision G R hG.1
  let nb : Fin 3 ↪ ULift.{v} ↥R := ⟨fun i => ⟨F.target i⟩,
    fun _ _ h => F.target.injective (congrArg ULift.down h)⟩
  have hc : ¬subdividedUses D r := fun h => hr (used_terminal_mem G R hG.1 _ h)
  have hscene (i : Fin 3) (v : V) (hv : Use G (F.arm i) v) :
      ¬subdividedUses D v ∨ v=D.branch (nb i) := by
    obtain ⟨j,hj⟩ := hv
    by_cases h₀ : j=0
    · rw [h₀,(F.arm i).first] at hj
      exact Or.inl (fun h => hc (hj.symm ▸ h))
    by_cases h₁ : j=Fin.last (F.arm i).length
    · rw [h₁,(F.arm i).last] at hj
      exact Or.inr hj.symm
    · exact Or.inl (fun h => F.clean i v ⟨j,h₀,h₁,hj⟩ (used_terminal_mem G R hG.1 _ h))
  let T : TripodAttach D nb := tripodAttachOfArms D nb r hc F.arm hscene F.only_root
  have hsize : 4≤Fintype.card ((ULift.{v} ↥R) ⊕ Unit) := by
    rw [Fintype.card_sum,Fintype.card_ulift,Fintype.card_coe,Fintype.card_unit]
    omega
  refine ⟨_,_,inferInstance,inferInstance,tripodPrototype (terminalPrototype G R) nb,
    tripodSubdivision D nb T,tripodPrototype_isSimple _ nb (terminalPrototype_simple G R hG),
    hsize,tripodPrototype_deletion_connectivity _ nb (terminalDeletionConnectivity G R complete),
    ?_,?_,?_⟩
  · intro v hv
    exact ⟨Sum.inl ⟨⟨v,hv⟩⟩,rfl⟩
  · exact ⟨Sum.inr (),hrU⟩
  · intro e he
    let j : ULift.{u} ↥(terminalEdges G R) := ⟨⟨e,he⟩⟩
    exact ⟨Sum.inl j,(tripod_keep_branch D nb T j).trans (terminal_wire_edges G R hG.1 j)⟩

theorem rooted_seed_spanning [Fintype V] [DecidableEq E]
    (U₀ : Finset V) (r : V) (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card)
    (hG : G.IsSimple) (hc : ThreeConnectedOnDeletion G)
    (complete : ∀ a∈R, ∀ b∈R, a≠b → ∃ e : E, G.Joins e a b)
    (cover : ∀ v, v∈R ∨ v∈U₀) (hU : InteriorConnected G U₀) :
    ∃ (F : RootFan G R r) (B : BGStage.{u,v,max u v} G R U₀ (terminalEdges G R)),
      BGRun (BGSeed G R U₀ r hr hrU hR hG complete F) B ∧
        B.support=Finset.univ ∧ ∀ v, subdividedUses B.embed v := by
  obtain ⟨F⟩ := root_fan G r R hr hR hc
  obtain ⟨B,hB,hEdges,hVertices⟩ := (BGSeed G R U₀ r hr hrU hR hG complete F).spanning hG hc cover hU
  exact ⟨F,B,hB,hEdges,hVertices⟩

#print axioms terminalSubdivision
#print axioms BGSeed
#print axioms rooted_seed_spanning

end Kuratowski.UnitRouting.Stage
