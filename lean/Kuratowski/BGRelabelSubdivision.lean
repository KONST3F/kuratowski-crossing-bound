import Kuratowski.BGNativeExtension

namespace Kuratowski.GraphRelabel
open scoped Classical
universe u v p q u' v' p' q'
noncomputable section
variable {U : Type u} {L : Type v} {V : Type p} {E : Type q}
variable {U₀ : Type u'} {L₀ : Type v'} {V₀ : Type p'} {E₀ : Type q'}
variable {H : Graph U L} {G : Graph V E} {H₀ : Graph U₀ L₀} {G₀ : Graph V₀ E₀}
variable (I : GraphRelabel H₀ H) (J : GraphRelabel G G₀) (S : Subdivision H G)

def transportBranch : U₀ ↪ V₀ :=
  (I.node.toEmbedding.trans S.branch).trans J.node.toEmbedding

private theorem adjust_length {a b a' b' : V₀} (P : G₀.Path a b)
    (h₁ : a=a') (h₂ : b=b') : (P.adjust h₁ h₂).length=P.length := by
  subst a'; subst b'; rfl

private theorem transport_wire_exists (j : L₀) :
    ∃ P : G₀.Path (transportBranch I J S (H₀.ends j).1) (transportBranch I J S (H₀.ends j).2),
      P.edges=((S.wire (I.edge j)).edges.map J.edge.toEmbedding) ∧
      (∀ w, P.Interior w ↔ (S.wire (I.edge j)).Interior (J.node.symm w)) ∧
      P.length=(S.wire (I.edge j)).length := by
  let e := I.edge j
  let W := S.wire e
  have he := (I.joins j (H₀.ends j).1 (H₀.ends j).2).mp (Or.inl rfl)
  rcases he with he | he
  · have hb₀ : J.node (S.branch (H.ends e).1) = transportBranch I J S (H₀.ends j).1 :=
      congrArg (J.node ∘ S.branch) (congrArg Prod.fst he)
    have hb₁ : J.node (S.branch (H.ends e).2) = transportBranch I J S (H₀.ends j).2 :=
      congrArg (J.node ∘ S.branch) (congrArg Prod.snd he)
    refine ⟨(J.path W).adjust hb₀ hb₁,?_ ,?_ ,?_⟩
    · simp [J.path_edges,W,e]
    · intro w
      exact (Graph.Path.adjust_interior _ _ _ _).trans (J.path_interior W w)
    · exact adjust_length (J.path W) hb₀ hb₁
  · have hb₀ : J.node (S.branch (H.ends e).2) = transportBranch I J S (H₀.ends j).1 :=
      congrArg (J.node ∘ S.branch) (congrArg Prod.snd he)
    have hb₁ : J.node (S.branch (H.ends e).1) = transportBranch I J S (H₀.ends j).2 :=
      congrArg (J.node ∘ S.branch) (congrArg Prod.fst he)
    refine ⟨(J.path W.reverse).adjust hb₀ hb₁,?_ ,?_ ,?_⟩
    · simp [J.path_edges,W,e]
    · intro w
      exact (Graph.Path.adjust_interior _ _ _ _).trans
        ((J.path_interior W.reverse w).trans (W.reverse_interior (J.node.symm w)))
    · exact adjust_length (J.path W.reverse) hb₀ hb₁

def transportWire (j : L₀) :
    G₀.Path (transportBranch I J S (H₀.ends j).1) (transportBranch I J S (H₀.ends j).2) :=
  Classical.choose (transport_wire_exists I J S j)

theorem transportWire_edges (j : L₀) :
    (transportWire I J S j).edges = (S.wire (I.edge j)).edges.map J.edge.toEmbedding :=
  (Classical.choose_spec (transport_wire_exists I J S j)).1

theorem transportWire_interior (j : L₀) (w : V₀) :
    (transportWire I J S j).Interior w ↔ (S.wire (I.edge j)).Interior (J.node.symm w) :=
  (Classical.choose_spec (transport_wire_exists I J S j)).2.1 w

theorem transportWire_length (j : L₀) :
    (transportWire I J S j).length = (S.wire (I.edge j)).length :=
  (Classical.choose_spec (transport_wire_exists I J S j)).2.2

def transportSubdivision : Subdivision H₀ G₀ where
  branch := transportBranch I J S
  wire := transportWire I J S
  interior_avoids_branch j a h := by
    have hh := (transportWire_interior I J S j _).mp h
    change (S.wire (I.edge j)).Interior (J.node.symm (J.node (S.branch (I.node a)))) at hh
    rw [Equiv.symm_apply_apply] at hh
    exact S.interior_avoids_branch _ _ hh
  internal_disjoint j k h w hj hk :=
    S.internal_disjoint _ _ (fun hh => h (I.edge.injective hh)) _
      ((transportWire_interior I J S j w).mp hj) ((transportWire_interior I J S k w).mp hk)
  edge_disjoint j k h := by
    rw [transportWire_edges,transportWire_edges,Finset.disjoint_map]
    exact S.edge_disjoint _ _ (fun hh => h (I.edge.injective hh))

#print axioms transportSubdivision
end
end Kuratowski.GraphRelabel

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v p
noncomputable section
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V}
variable {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
variable (N : NativeExtension A B) (complete : CompleteTerminals G R)

def NativeExtension.fullSubdivision : Subdivision (full A.frame) (full B.frame) :=
  (A.frameRelabel complete).transportSubdivision (B.frameRelabel complete).symm N.native

theorem NativeExtension.full_label (c : ↥R) :
    (N.fullSubdivision complete).branch (Sum.inr c)=Sum.inr c := by
  change (B.frameRelabel complete).node.symm (N.native.branch (A.label c)) = Sum.inr c
  rw [N.label_exact]
  exact (B.frameRelabel complete).node.symm_apply_apply (Sum.inr c)

theorem NativeExtension.full_edges (j : MarkedFrame.MarkEdge A.graph A.label) :
    ((N.fullSubdivision complete).wire j).edges =
      (N.native.wire ((A.frameRelabel complete).edge j)).edges.map
        (B.frameRelabel complete).edge.symm.toEmbedding :=
  GraphRelabel.transportWire_edges _ _ _ j

#print axioms NativeExtension.full_label
#print axioms NativeExtension.full_edges
end
end Kuratowski.UnitRouting.Stage
