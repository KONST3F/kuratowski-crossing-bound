import Kuratowski.BGSeedClique

namespace Kuratowski.UnitRouting.Stage

universe u v p
open Split
variable {V : Type u} {E : Type v}
variable [DecidableEq V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V} {fixed : Finset E}

noncomputable def BGStage.terminalPositions (A : BGStage.{u,v,p} G R U₀ fixed) : Finset A.Node := by
  classical
  letI := A.nodeFinite
  exact Finset.univ.filter fun a => A.embed.branch a∈R

omit [Fintype E] in
@[simp] theorem BGStage.mem_terminalPositions (A : BGStage.{u,v,p} G R U₀ fixed) (a : A.Node) :
    a∈A.terminalPositions ↔ A.embed.branch a∈R := by
  classical
  simp [BGStage.terminalPositions]

def BGStage.InteriorConnected (A : BGStage.{u,v,p} G R U₀ fixed) : Prop :=
  ∀ a b, a∉A.terminalPositions → b∉A.terminalPositions →
    ConnectsWithout A.graph A.terminalPositions a b

def CompleteTerminals (G : Graph V E) (R : Finset V) : Prop :=
  ∀ a∈R, ∀ b∈R, a≠b → ∃ e : E, G.Joins e a b

omit [DecidableEq V] [Fintype E] in
private theorem native_wire_joins_to_prototype (A : BGStage.{u,v,p} G R U₀ fixed)
    {j : A.Edge} {a b : A.Node} {e : E}
    (hu : (A.embed.wire j).length=1) (he : e∈(A.embed.wire j).edges)
    (h : G.Joins e (A.embed.branch a) (A.embed.branch b)) : A.graph.Joins j a b := by
  let P := A.embed.wire j
  obtain ⟨i,hi⟩ := P.mem_edges e |>.mp he
  have hi₀ : i.castSucc=0 := by
    apply Fin.ext
    have hh := i.isLt
    change i.val<(A.embed.wire j).length at hh
    change i.val=0
    omega
  have hi₁ : i.succ=Fin.last P.length := by
    apply Fin.ext
    have hh := i.isLt
    change i.val<(A.embed.wire j).length at hh
    change i.val+1=(A.embed.wire j).length
    omega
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

theorem terminal_terminal_wire_unit (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    (complete : CompleteTerminals G R) (j : A.Edge)
    (h₁ : (A.graph.ends j).1∈A.terminalPositions)
    (h₂ : (A.graph.ends j).2∈A.terminalPositions) :
    (A.embed.wire j).length=1 := by
  have hne : A.embed.branch (A.graph.ends j).1 ≠ A.embed.branch (A.graph.ends j).2 :=
    fun h => A.simple.1 j (A.embed.branch.injective h)
  obtain ⟨e,he⟩ := complete _ ((A.mem_terminalPositions _).mp h₁)
    _ ((A.mem_terminalPositions _).mp h₂) hne
  have heR : e∈terminalEdges G R := by
    have ha := (A.mem_terminalPositions _).mp h₁
    have hb := (A.mem_terminalPositions _).mp h₂
    rw [mem_terminalEdges]
    rcases he with h | h
    · simpa only [h] using And.intro ha hb
    · simpa only [h] using And.intro hb ha
  obtain ⟨j',hj'⟩ := A.unit_protected e heR
  have hjlen : (A.embed.wire j').length=1 := by rw [←wire_card,hj']; simp
  have hep : e∈(A.embed.wire j').edges := hj'.symm ▸ Finset.mem_singleton_self e
  have h := native_wire_joins_to_prototype A hjlen hep he
  have hh : j'=j := A.simple.2 h
  cases hh
  exact hjlen

omit [Fintype E] in
theorem ear_old_terminal (A : BGStage.{u,v,p} G R U₀ fixed)
    {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) (a : A.Node) :
    Sum.inl a∈(A.ear I K Q).terminalPositions ↔ a∈A.terminalPositions :=
  ((A.ear I K Q).mem_terminalPositions (.inl a)).trans (A.mem_terminalPositions a).symm

omit [Fintype E] in
theorem ear_new_not_terminal (A : BGStage.{u,v,p} G R U₀ fixed)
    {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) (j : S) :
    Sum.inr j∉(A.ear I K Q).terminalPositions := by
  intro h
  have hp : I.point j∈R := ((A.ear I K Q).mem_terminalPositions _).mp h
  obtain ⟨a,ha⟩ := A.terminals _ hp
  exact A.embed.interior_avoids_branch j.1 a (ha.symm ▸ I.point_interior j)

theorem ear_preserves_interior (A : BGStage.{u,v,p} G R U₀ (terminalEdges G R))
    {S : Finset A.Edge} (I : SplitSites A.embed S) (K : EarLink A.graph S)
    (Q : EarAttach I K) (hc : CompleteTerminals G R) (hA : A.InteriorConnected) :
    (A.ear I K Q).InteriorConnected := by
  classical
  let _ := A.nodeFinite
  let _ := A.edgeFinite
  let B := A.ear I K Q
  let D := B.terminalPositions
  have hnew (j : S) : Sum.inr j∉D := ear_new_not_terminal A I K Q j
  have old_conn (s t : A.Node) (hs : Sum.inl s∉D) (ht : Sum.inl t∉D) :
      AvoidRoute B.graph D (Sum.inl s) (Sum.inl t) := by
    rcases hA s t (fun h => hs ((ear_old_terminal A I K Q s).mpr h))
      (fun h => ht ((ear_old_terminal A I K Q t).mpr h)) with h | ⟨P,hP⟩
    · rw [h.1]
      exact avoidRoute_self ht
    · have hV (i : Fin (P.length+1)) : (Sum.inl (P.vertex i) : PrototypeVertex A.Node S)∉D :=
        fun h => hP i ((ear_old_terminal A I K Q _).mp h)
      have hE (e : A.Edge) : e∉edgeDeleted D := by
        intro h
        obtain ⟨j,hj,_⟩ := Finset.mem_map.mp h
        exact hnew j ((mem_splitDeleted D j).mp hj)
      have h := avoidRoute_array P.length (fun i => Sum.inl (P.vertex i)) hV
        (fun i => lift_old_step K D (P.adjacent i) (hV i.castSucc) (hV i.succ) (hE (P.edge i)))
      obtain ⟨w,hw⟩ := h
      let w' := w.reindex
        (congrArg (fun x : A.Node => (Sum.inl x : PrototypeVertex A.Node S)) P.first)
        (congrArg (fun x : A.Node => (Sum.inl x : PrototypeVertex A.Node S)) P.last)
      have hvr : w'.vertices = w.vertices := Walk.reindex_vertices _ _ w
      exact ⟨w',fun v hv => hw v (hvr ▸ hv)⟩
  have to_old (a : PrototypeVertex A.Node S) (ha : a∉D) :
      ∃ s, Sum.inl s∉D ∧ AvoidRoute B.graph D a (Sum.inl s) := by
    cases a with
    | inl a => exact ⟨a,ha,avoidRoute_self ha⟩
    | inr j =>
      by_cases h₁ : (A.graph.ends j.1).1∉A.terminalPositions
      · have h : Sum.inl (A.graph.ends j.1).1∉D :=
          fun h => h₁ ((ear_old_terminal A I K Q _).mp h)
        exact ⟨_,h,new_to_endpoint K D j false ha h⟩
      by_cases h₂ : (A.graph.ends j.1).2∉A.terminalPositions
      · have h : Sum.inl (A.graph.ends j.1).2∉D :=
          fun h => h₂ ((ear_old_terminal A I K Q _).mp h)
        exact ⟨_,h,new_to_endpoint K D j true ha h⟩
      · have hh := terminal_terminal_wire_unit A hc j.1
          (Classical.not_not.mp h₁) (Classical.not_not.mp h₂)
        exact False.elim (unit_wire_not_split A.embed I j.1 hh j.2)
  intro a b ha hb
  obtain ⟨s,hs,hr⟩ := to_old a ha
  obtain ⟨t,ht,hq⟩ := to_old b hb
  exact avoidRoute_native (avoidRoute_trans (avoidRoute_trans hr (old_conn s t hs ht)) (avoidRoute_symm hq))

omit [Fintype E] in
theorem tripod_old_terminal (A : BGStage.{u,v,p} G R U₀ fixed)
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb) (a : A.Node) :
    Sum.inl a∈(A.tripod nb T).terminalPositions ↔ a∈A.terminalPositions :=
  ((A.tripod nb T).mem_terminalPositions (.inl a)).trans (A.mem_terminalPositions a).symm

omit [Fintype E] in
theorem tripod_preserves_interior (A : BGStage.{u,v,p} G R U₀ fixed)
    (nb : Fin 3 ↪ A.Node) (T : TripodAttach A.embed nb)
    (attached_interior : ∃ i, A.embed.branch (nb i)∈U₀)
    (hRU : Disjoint R U₀) (hA : A.InteriorConnected) :
    (A.tripod nb T).InteriorConnected := by
  classical
  let B := A.tripod nb T
  let D := B.terminalPositions
  have old_conn (s t : A.Node) (hs : Sum.inl s∉D) (ht : Sum.inl t∉D) :
      AvoidRoute B.graph D (Sum.inl s) (Sum.inl t) := by
    rcases hA s t (fun h => hs ((tripod_old_terminal A nb T s).mpr h))
      (fun h => ht ((tripod_old_terminal A nb T t).mpr h)) with h | ⟨P,hP⟩
    · rw [h.1]
      exact avoidRoute_self ht
    · have hV (i : Fin (P.length+1)) : (Sum.inl (P.vertex i) : A.Node ⊕ Unit)∉D :=
        fun h => hP i ((tripod_old_terminal A nb T _).mp h)
      have hh := avoidRoute_array P.length (fun i => Sum.inl (P.vertex i)) hV (fun i => by
        have h : B.graph.Joins (.inl (P.edge i))
            (Sum.inl (P.vertex i.castSucc)) (Sum.inl (P.vertex i.succ)) := by
          rcases P.adjacent i with h | h <;> simp [B,BGStage.tripod,Graph.Joins,tripodPrototype,h]
        exact avoidRoute_edge h (hV i.castSucc) (hV i.succ))
      obtain ⟨w,hw⟩ := hh
      let w' := w.reindex
        (congrArg (fun x : A.Node => (Sum.inl x : A.Node ⊕ Unit)) P.first)
        (congrArg (fun x : A.Node => (Sum.inl x : A.Node ⊕ Unit)) P.last)
      have hvr : w'.vertices = w.vertices := Walk.reindex_vertices _ _ w
      exact ⟨w',fun v hv => hw v (hvr ▸ hv)⟩
  have to_old (a : A.Node ⊕ Unit) (ha : a∉D) :
      ∃ s, Sum.inl s∉D ∧ AvoidRoute B.graph D a (Sum.inl s) := by
    rcases a with a | ⟨⟩
    · exact ⟨a,ha,avoidRoute_self ha⟩
    · obtain ⟨i,hi⟩ := attached_interior
      have hb : (Sum.inl (nb i) : A.Node ⊕ Unit)∉D :=
        fun h => (Finset.disjoint_left.mp hRU)
          ((A.mem_terminalPositions _).mp ((tripod_old_terminal A nb T _).mp h)) hi
      have hj : B.graph.Joins (.inr i) (.inr ()) (.inl (nb i)) := Or.inl rfl
      exact ⟨_,hb,avoidRoute_edge hj ha hb⟩
  intro a b ha hb
  obtain ⟨s,hs,hr⟩ := to_old a ha
  obtain ⟨t,ht,hq⟩ := to_old b hb
  exact avoidRoute_native (avoidRoute_trans (avoidRoute_trans hr (old_conn s t hs ht)) (avoidRoute_symm hq))

omit [Fintype E] in
theorem insert_preserves_interior (A : BGStage.{u,v,p} G R U₀ fixed)
    (hG : G.IsSimple) (hUnit : ∀ j, (A.embed.wire j).length=1)
    {a b : A.Node} {e : E} (he : e∉A.support)
    (hab : G.Joins e (A.embed.branch a) (A.embed.branch b)) (hA : A.InteriorConnected) :
    (A.insert hG hUnit he hab).InteriorConnected := by
  classical
  let B := A.insert hG hUnit he hab
  have hT (v : A.Node) : v∈B.terminalPositions ↔ v∈A.terminalPositions :=
    (B.mem_terminalPositions v).trans (A.mem_terminalPositions v).symm
  intro s t hs ht
  change ConnectsWithout B.graph B.terminalPositions s t
  rcases hA s t (fun h => hs ((hT s).mpr h)) (fun h => ht ((hT t).mpr h)) with h | ⟨P,hP⟩
  · exact Or.inl ⟨h.1,fun hn => h.2 ((hT s).mp hn)⟩
  · exact Or.inr ⟨keep_path_under_old_edge P,fun i hn => hP i ((hT _).mp hn)⟩

theorem BGStep.preserves_interior {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
    (h : BGStep A B) (hRU : Disjoint R U₀) (complete : CompleteTerminals G R)
    (hA : A.InteriorConnected) : B.InteriorConnected := by
  cases h with
  | ear I K Q => exact ear_preserves_interior _ I K Q complete hA
  | tripod nb T hi => exact tripod_preserves_interior _ nb T hi hRU hA
  | insert hG hUnit he hab => exact insert_preserves_interior _ hG hUnit he hab hA

theorem BGRun.preserves_interior {A B : BGStage.{u,v,p} G R U₀ (terminalEdges G R)}
    (h : BGRun A B) (hRU : Disjoint R U₀) (complete : CompleteTerminals G R)
    (hA : A.InteriorConnected) : B.InteriorConnected := by
  induction h with
  | start => exact hA
  | next _ h ih => exact h.preserves_interior hRU complete ih

theorem seed_interior_connected {r : V} (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card)
    (hG : G.IsSimple) (complete : CompleteTerminals G R) (F : RootFan G R r) :
    (BGSeed G R U₀ r hr hrU hR hG complete F).InteriorConnected := by
  classical
  let A := BGSeed G R U₀ r hr hrU hR hG complete F
  have nonterminal_hub (a : ULift.{v} ↥R ⊕ Unit) (ha : a∉A.terminalPositions) :
      a=Sum.inr () := by
    rcases a with a | ⟨⟩
    · exact False.elim (ha ((A.mem_terminalPositions _).mpr a.down.2))
    · rfl
  intro a b ha hb
  change ConnectsWithout A.graph A.terminalPositions a b
  exact Or.inl ⟨(nonterminal_hub a ha).trans (nonterminal_hub b hb).symm,ha⟩

#print axioms terminal_terminal_wire_unit
#print axioms BGStep.preserves_interior
#print axioms BGRun.preserves_interior
#print axioms seed_interior_connected

theorem rooted_seed_spanning_connected [Fintype V] [DecidableEq E]
    (U₀ : Finset V) (r : V) (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card)
    (hG : G.IsSimple) (hc : ThreeConnectedOnDeletion G)
    (complete : CompleteTerminals G R) (hRU : Disjoint R U₀)
    (cover : ∀ v, v∈R ∨ v∈U₀) (hU : InteriorConnected G U₀) :
    ∃ (F : RootFan G R r) (B : BGStage.{u,v,max u v} G R U₀ (terminalEdges G R)),
      BGRun (BGSeed G R U₀ r hr hrU hR hG complete F) B ∧
        B.support=Finset.univ ∧ (∀ v, subdividedUses B.embed v) ∧ B.InteriorConnected := by
  obtain ⟨F,B,hB,hEdges,hVertices⟩ := rooted_seed_spanning G R U₀ r hr hrU hR hG hc complete cover hU
  have hI := seed_interior_connected hr hrU hR hG complete F
  exact ⟨F,B,hB,hEdges,hVertices,hB.preserves_interior hRU complete hI⟩

#print axioms rooted_seed_spanning_connected

end Kuratowski.UnitRouting.Stage
