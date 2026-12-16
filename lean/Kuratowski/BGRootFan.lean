import Kuratowski.BGSequence

namespace Kuratowski.UnitRouting.Stage

universe u v
open Split
variable {V : Type u} {E : Type v}
variable [DecidableEq V]
variable (G : Graph V E)

abbrev NonRoot (r : V) := {v : V // v≠r}

abbrev NonRootEdge (r : V) := {e : E // (G.ends e).1≠r ∧ (G.ends e).2≠r}

def rootDeleted (r : V) : Graph (NonRoot r) (NonRootEdge G r) :=
  ⟨fun e => (⟨(G.ends e.1).1,e.2.1⟩,⟨(G.ends e.1).2,e.2.2⟩)⟩

noncomputable def rootNeighbors [Fintype V] (r : V) : Finset (NonRoot r) := by
  classical
  exact Finset.univ.filter fun v => ∃ e : E, G.Joins e r v.1

def rootTerminals [Fintype V] (r : V) (R : Finset V) : Finset (NonRoot r) :=
  Finset.univ.filter fun v => v.1∈R

@[simp] theorem mem_rootNeighbors [Fintype V] (r : V) (v : NonRoot r) :
    v∈rootNeighbors G r ↔ ∃ e : E, G.Joins e r v.1 := by
  classical
  simp [rootNeighbors]

@[simp] theorem mem_rootTerminals [Fintype V] (r : V) (R : Finset V) (v : NonRoot r) :
    v∈rootTerminals r R ↔ v.1∈R := by simp [rootTerminals]

omit [DecidableEq V] in
theorem rootDeleted_joins {r : V} {e : NonRootEdge G r} {a b : NonRoot r}
    (h : G.Joins e.1 a.1 b.1) : (rootDeleted G r).Joins e a b := by
  rcases h with ha | hb
  · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst ha))
      (Subtype.ext (congrArg Prod.snd ha)))
  · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst hb))
      (Subtype.ext (congrArg Prod.snd hb)))

omit [DecidableEq V] in
private theorem suffix_vertex_ne {r b : V} (P : G.Path r b) (i : Fin (P.length+1))
    (h : 0<i.val) : P.vertex i≠r := by
  intro he
  have hh := P.vertex.injective (he.trans P.first.symm)
  exact (Nat.ne_of_gt h) (congrArg Fin.val hh)

private def suffixVertex {r b : V} (P : G.Path r b) (i : Fin (P.length-1+1)) : NonRoot r :=
  let j : Fin (P.length+1) := ⟨i.val+1,by
    have hi := i.isLt
    have hp := P.positive
    omega⟩
  ⟨P.vertex j,suffix_vertex_ne G P j (Nat.succ_pos _)⟩

private def suffixEdge {r b : V} (P : G.Path r b) (i : Fin (P.length-1)) : NonRootEdge G r :=
  let j : Fin P.length := ⟨i.val+1,by have hi := i.isLt; omega⟩
  ⟨P.edge j,by
    have h₀ : 0<j.castSucc.val := Nat.succ_pos _
    have h₁ : 0<j.succ.val := Nat.succ_pos _
    have hv₀ := suffix_vertex_ne G P j.castSucc h₀
    have hv₁ := suffix_vertex_ne G P j.succ h₁
    rcases P.adjacent j with h | h
    · simpa [h] using And.intro hv₀ hv₁
    · simpa [h] using And.intro hv₁ hv₀⟩

omit [DecidableEq V] in
private theorem suffix_adjacent {r b : V} (P : G.Path r b) (i : Fin (P.length-1)) :
    (rootDeleted G r).Joins (suffixEdge G P i)
      (suffixVertex G P i.castSucc) (suffixVertex G P i.succ) := by
  apply rootDeleted_joins
  let j : Fin P.length := ⟨i.val+1,by have hi := i.isLt; omega⟩
  have h₀ : (⟨i.castSucc.val+1,by have hi := i.isLt; omega⟩ : Fin (P.length+1))=j.castSucc :=
    Fin.ext rfl
  have h₁ : (⟨i.succ.val+1,by have hi := i.isLt; omega⟩ : Fin (P.length+1))=j.succ :=
    Fin.ext (by change i.val+1+1=i.val+1+1; rfl)
  change G.Joins (P.edge j)
    (P.vertex ⟨i.castSucc.val+1,_⟩) (P.vertex ⟨i.succ.val+1,_⟩)
  rw [h₀,h₁]
  exact P.adjacent j

def rootDeletedSuffix {r b : V} (P : G.Path r b) :
    UWalk (rootDeleted G r) (suffixVertex G P 0) (suffixVertex G P (Fin.last (P.length-1))) :=
  Walk.ofTuple (oriented (rootDeleted G r)) (P.length-1) (suffixVertex G P)
    (fun i => direction _ (suffixEdge G P i) (suffixVertex G P i.castSucc))
    (fun i => direction_endpoints (suffix_adjacent G P i))

theorem rootDeletedSuffix_vertices {r b : V} (P : G.Path r b) :
    (rootDeletedSuffix G P).vertices=List.ofFn (suffixVertex G P) :=
  Walk.ofTuple_vertices _ _ _ _ _

omit [DecidableEq V] in
private theorem suffixBegin_edge {r b : V} (P : G.Path r b) :
    ∃ e : E, G.Joins e r (suffixVertex G P 0).1 := by
  let i : Fin P.length := ⟨0,P.positive⟩
  have h₀ : i.castSucc=0 := Fin.ext rfl
  have h := P.adjacent i
  rw [h₀,P.first] at h
  exact ⟨P.edge i,h⟩

omit [DecidableEq V] in
private theorem suffixEnd_eq {r b : V} (P : G.Path r b) :
    (suffixVertex G P (Fin.last (P.length-1))).1=b := by
  change P.vertex ⟨P.length-1+1,_⟩=b
  have hh : (⟨P.length-1+1,by have hp := P.positive; omega⟩ : Fin (P.length+1))=Fin.last P.length :=
    Fin.ext (by have hp := P.positive; change P.length-1+1=P.length; omega)
  rw [hh]
  exact P.last

theorem root_fan_escape [Fintype V] (r : V) (R : Finset V) (hr : r∉R) (hR : 3≤R.card)
    (hc : ThreeConnectedOnDeletion G) :
    Escape (rootDeleted G r) (rootNeighbors G r) (rootTerminals r R) 3 := by
  classical
  intro X hx
  let emb : NonRoot r ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let Y := X.map emb
  have hrY : r∉Y := by
    intro hh
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hh
    exact v.2 hv
  have hY : Y.card<3 := by simpa [Y] using hx
  have hb : ∃ b∈R, b∉Y := by
    by_contra hn
    have hsub : R⊆Y := fun b hb => by by_contra h'; exact hn ⟨b,hb,h'⟩
    have h := Finset.card_le_card hsub
    omega
  obtain ⟨b,hb,hbY⟩ := hb
  have hbr : b≠r := fun h => hr (h ▸ hb)
  rcases hc Y hY r b hrY hbY with hh | ⟨P,hP⟩
  · exact False.elim (hbr hh.1.symm)
  let a' : rootNeighbors G r := ⟨suffixVertex G P 0,
    (mem_rootNeighbors _ _ _).mpr (suffixBegin_edge G P)⟩
  let b' : rootTerminals r R := ⟨suffixVertex G P (Fin.last (P.length-1)),
    (mem_rootTerminals _ _ _).mpr (by simpa only [suffixEnd_eq] using hb)⟩
  refine ⟨a',b',rootDeletedSuffix G P,fun v hv hX => ?_⟩
  rw [rootDeletedSuffix_vertices] at hv
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
  have hh : (suffixVertex G P i).1∈Y := by
    rw [hi]
    exact Finset.mem_map_of_mem emb hX
  exact hP _ hh

#print axioms root_fan_escape
def recoverWalk (r : V) :
    {a b : NonRoot r} → UWalk (rootDeleted G r) a b → UWalk G a.1 b.1
  | _, _, .nil a => .nil a.1
  | _, _, .cons (e,false) w => .cons (e.1,false) (recoverWalk r w)
  | _, _, .cons (e,true) w => .cons (e.1,true) (recoverWalk r w)

omit [DecidableEq V] in
theorem recoverWalk_vertices (r : V) {a b : NonRoot r} (w : UWalk (rootDeleted G r) a b) :
    (recoverWalk G r w).vertices=w.vertices.map Subtype.val := by
  induction w with
  | nil a => rfl
  | cons e w ih =>
    rcases e with ⟨e,bit⟩
    cases bit
    · change (G.ends e.1).1 :: (recoverWalk G r w).vertices =
          (G.ends e.1).1 :: w.vertices.map Subtype.val
      rw [ih]
    · change (G.ends e.1).2 :: (recoverWalk G r w).vertices =
          (G.ends e.1).2 :: w.vertices.map Subtype.val
      rw [ih]

structure RootFan (R : Finset V) (r : V) where
  target : Fin 3 ↪ ↥R
  arm : ∀ i, G.Path r (target i).1
  clean : ∀ i v, (arm i).Interior v → v∉R
  only_root : ∀ i j, i≠j → ∀ v, Use G (arm i) v → Use G (arm j) v → v=r

theorem root_fan [Fintype V] [Fintype E] [DecidableEq E] (r : V) (R : Finset V)
    (hr : r∉R) (hR : 3≤R.card) (hc : ThreeConnectedOnDeletion G) :
    Nonempty (RootFan G R r) := by
  classical
  obtain ⟨ps,hq,hn,hd⟩ := exits_of_escape (root_fan_escape G r R hr hR hc)
  let raw (i : Fin 3) := ps.get (Fin.cast hq.symm i)
  let p (i : Fin 3) := trim (raw i)
  have hpN (i) : (p i).vertices.Nodup :=
    (trim_sublist (raw i)).nodup (hn _ (List.get_mem _ _))
  have hsep (i j : Fin 3) (hne : i≠j) : VertexDisjoint (p i) (p j) := by
    intro v hi hj
    have hi' := (trim_sublist (raw i)).subset hi
    have hj' := (trim_sublist (raw j)).subset hj
    by_cases hlt : i<j
    · have hlt' : Fin.cast hq.symm i < Fin.cast hq.symm j := hlt
      exact hd.rel_get_of_lt hlt' v hi' hj'
    · have hji : j<i := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      have hlt' : Fin.cast hq.symm j < Fin.cast hq.symm i := hji
      exact hd.rel_get_of_lt hlt' v hj' hi'
  let target (i : Fin 3) : R := ⟨(p i).2.1.1.1,(mem_rootTerminals _ _ _).mp (p i).2.1.2⟩
  have ht_inj : Function.Injective target := by
    intro i j hh
    by_contra hij
    have he : (p i).2.1.1=(p j).2.1.1 := Subtype.ext (congrArg (fun x : ↥R => x.1) hh)
    exact hsep i j hij _ (p i).2.2.end_mem (he.symm ▸ (p j).2.2.end_mem)
  have enters (i : Fin 3) : ∃ e : E, G.Joins e r (p i).1.1.1 :=
    (mem_rootNeighbors _ _ _).mp (p i).1.2
  let leg (i : Fin 3) := edgeWalk G (Classical.choose_spec (enters i))
  let full (i : Fin 3) : UWalk G r (target i).1 :=
    (leg i).append (recoverWalk G r (p i).2.2)
  have hvertices (i : Fin 3) : (full i).vertices=r :: (p i).vertices.map Subtype.val := by
    change ((leg i).append (recoverWalk G r (p i).2.2)).vertices=_
    rw [Walk.append_vertices,recoverWalk_vertices]
    change (edgeWalk G (Classical.choose_spec (enters i))).initial ++ _ = _
    rw [edgeWalk_initial]
    rfl
  have hfull (i : Fin 3) : (full i).vertices.Nodup := by
    rw [hvertices,List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro hv
      obtain ⟨v,_,he⟩ := List.mem_map.mp hv
      exact v.2 he
    · apply List.pairwise_map.mpr
      exact (hpN i).imp (fun h hn => h (Subtype.ext hn))
  have hne (i : Fin 3) : r≠(target i).1 := fun h => hr (h.symm ▸ (target i).2)
  let native (i : Fin 3) := toGraphPath (full i) (hfull i) (hne i)
  have hUses (i : Fin 3) (v : V) : Use G (native i) v ↔ v∈(full i).vertices :=
    toGraphPath_vertex_mem (full i) (hfull i) (hne i) v
  refine ⟨⟨⟨target,ht_inj⟩,native,?_,?_⟩⟩
  · intro i v hv hvR
    obtain ⟨j,_,hj,hvj⟩ := hv
    have hu := (hUses i v).mp ⟨j,hvj⟩
    rw [hvertices] at hu
    rcases List.mem_cons.mp hu with h | h
    · exact hr (h ▸ hvR)
    · obtain ⟨w,hw,hv⟩ := List.mem_map.mp h
      have hh := ((trim_clean (raw i) w hw).2)
        ((mem_rootTerminals _ _ _).mpr (hv.symm ▸ hvR))
      have ht : v=(target i).1 := hv.symm.trans (congrArg Subtype.val hh)
      exact hj ((native i).vertex.injective (hvj.trans (ht.trans (native i).last.symm)))
  · intro i j hij v hi hj
    have ha := (hUses i v).mp hi
    have hb := (hUses j v).mp hj
    rw [hvertices] at ha hb
    rcases List.mem_cons.mp ha with h | ha
    · exact h
    rcases List.mem_cons.mp hb with h | hb
    · exact h
    obtain ⟨w,hw,hv⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,hv'⟩ := List.mem_map.mp hb
    have he : w=z := Subtype.ext (hv.trans hv'.symm)
    exact False.elim (hsep i j hij w hw (he.symm ▸ hz))

#print axioms root_fan

end Kuratowski.UnitRouting.Stage
