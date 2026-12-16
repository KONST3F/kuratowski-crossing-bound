
import Kuratowski.PathOps

/-! Concatenation of two simple paths whose only common vertex is the join
and whose edge IDs are disjoint. The result preserves their exact edge union. -/
namespace Kuratowski.Graph.Path
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {a b c : V}

section
variable (P : G.Path a b) (Q : G.Path b c)

abbrev joinLen := P.length+Q.length

private def joinV (i : Fin (joinLen P Q+1)) : V :=
  if h : i.val<P.length then P.vertex ⟨i.val,by omega⟩
  else Q.vertex ⟨i.val-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩

private def joinE (i : Fin (joinLen P Q)) : E :=
  if h : i.val<P.length then P.edge ⟨i.val,h⟩
  else Q.edge ⟨i.val-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩

private theorem joinV_right (i : Fin (joinLen P Q+1)) (h : P.length≤i.val) :
    joinV P Q i = Q.vertex ⟨i.val-P.length, by have hi := i.isLt; unfold joinLen at hi; omega⟩ := by
  simp only [joinV,dite_eq_right (Nat.not_lt.mpr h)]

private theorem joinV_left (i : Fin (joinLen P Q+1)) (h : i.val≤P.length) :
    joinV P Q i = P.vertex ⟨i.val,by omega⟩ := by
  by_cases hh : i.val<P.length
  · simp only [joinV,dite_eq_left hh]
  · have he : i.val=P.length := by omega
    rw [joinV,dite_eq_right hh]
    have hi0 : (⟨i.val-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩ :
        Fin (Q.length+1)) = 0 := Fin.ext (by simp [he])
    have hi1 : (⟨i.val,by omega⟩ : Fin (P.length+1)) = Fin.last P.length := Fin.ext he
    rw [hi0,Q.first,hi1,P.last]

private theorem joinE_left (i : Fin (joinLen P Q)) (h : i.val<P.length) :
    joinE P Q i = P.edge ⟨i.val,h⟩ := by simp only [joinE,dite_eq_left h]

private theorem joinE_right (i : Fin (joinLen P Q)) (h : P.length≤i.val) :
    joinE P Q i = Q.edge ⟨i.val-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩ := by
  simp only [joinE,dite_eq_right (Nat.not_lt.mpr h)]

def OnlyJoin : Prop :=
  ∀ i j, P.vertex i = Q.vertex j → i=Fin.last P.length ∧ j=0

private theorem joinV_inj (hj : OnlyJoin P Q) : Function.Injective (joinV P Q) := by
  intro i j h
  by_cases hi : i.val<P.length <;> by_cases hk : j.val<P.length
  · rw [joinV_left P Q i hi.le,joinV_left P Q j hk.le] at h
    exact Fin.ext (congrArg (fun x : Fin (P.length+1) => x.val) (P.vertex.injective h))
  · rw [joinV_left P Q i hi.le,joinV_right P Q j (by omega)] at h
    have hh := congrArg Fin.val (hj _ _ h).1
    change i.val=P.length at hh
    omega
  · rw [joinV_right P Q i (by omega),joinV_left P Q j hk.le] at h
    have hh := congrArg Fin.val (hj _ _ h.symm).1
    change j.val=P.length at hh
    omega
  · rw [joinV_right P Q i (by omega),joinV_right P Q j (by omega)] at h
    have hh := congrArg Fin.val (Q.vertex.injective h)
    change i.val-P.length=j.val-P.length at hh
    exact Fin.ext (by omega)

private theorem joinE_inj (he : Disjoint P.edges Q.edges) : Function.Injective (joinE P Q) := by
  intro i j h
  by_cases hi : i.val<P.length <;> by_cases hj : j.val<P.length
  · rw [joinE_left P Q i hi,joinE_left P Q j hj] at h
    exact Fin.ext (congrArg (fun x : Fin P.length => x.val) (P.edge.injective h))
  · rw [joinE_left P Q i hi,joinE_right P Q j (by omega)] at h
    exfalso
    exact Finset.disjoint_left.mp he ((P.mem_edges _).mpr ⟨_,rfl⟩)
       ((Q.mem_edges _).mpr ⟨_,h.symm⟩)
  · rw [joinE_right P Q i (by omega),joinE_left P Q j hj] at h
    exfalso
    exact Finset.disjoint_left.mp he ((P.mem_edges _).mpr ⟨_,rfl⟩)
       ((Q.mem_edges _).mpr ⟨_,h⟩)
  · rw [joinE_right P Q i (by omega),joinE_right P Q j (by omega)] at h
    have hh := congrArg Fin.val (Q.edge.injective h)
    change i.val-P.length=j.val-P.length at hh
    exact Fin.ext (by omega)

private theorem joinAdj (i : Fin (joinLen P Q)) :
    G.Joins (joinE P Q i) (joinV P Q i.castSucc) (joinV P Q i.succ) := by
  by_cases hi : i.val<P.length
  · rw [joinE_left P Q i hi,joinV_left P Q i.castSucc (by change i.val≤P.length; omega),
        joinV_left P Q i.succ (by change i.val+1≤P.length; omega)]
    exact P.adjacent ⟨i.val,hi⟩
  · have h : P.length≤i.val := by omega
    rw [joinE_right P Q i h,joinV_right P Q i.castSucc h,
      joinV_right P Q i.succ (by change P.length≤i.val+1; omega)]
    let j : Fin Q.length := ⟨i.val-P.length, by have hi := i.isLt; unfold joinLen at hi; omega⟩
    have je : (⟨i.val+1-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩ :
        Fin (Q.length+1)) = j.succ := Fin.ext (by change i.val+1-P.length=i.val-P.length+1; omega)
    change G.Joins (Q.edge j) (Q.vertex j.castSucc)
      (Q.vertex ⟨i.val+1-P.length,by have hi := i.isLt; unfold joinLen at hi; omega⟩)
    rw [je]
    exact Q.adjacent j

def appendDisjoint (hj : OnlyJoin P Q) (he : Disjoint P.edges Q.edges) : G.Path a c where
  length := joinLen P Q
  positive := by have hp := P.positive; unfold joinLen; omega
  vertex := ⟨joinV P Q,joinV_inj P Q hj⟩
  edge := ⟨joinE P Q,joinE_inj P Q he⟩
  adjacent := joinAdj P Q
  first := by
    change joinV P Q 0=a
    rw [joinV_left P Q 0 (by change 0≤P.length; omega)]
    exact P.first
  last := by
    change joinV P Q (Fin.last (joinLen P Q))=c
    rw [joinV_right P Q (Fin.last (joinLen P Q)) (by change P.length≤P.length+Q.length; omega)]
    have hz : (⟨(Fin.last (joinLen P Q)).val-P.length,by unfold joinLen; simp⟩ :
        Fin (Q.length+1)) = Fin.last Q.length := Fin.ext (by unfold joinLen; simp)
    rw [hz,Q.last]

theorem appendDisjoint_edges [DecidableEq E] (hj : OnlyJoin P Q) (he : Disjoint P.edges Q.edges) :
    (appendDisjoint P Q hj he).edges = P.edges ∪ Q.edges := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ((appendDisjoint P Q hj he).mem_edges e).mp h
    change joinE P Q i=e at hi
    by_cases h : i.val<P.length
    · rw [joinE_left P Q i h] at hi
      exact Finset.mem_union.mpr (Or.inl ((P.mem_edges _).mpr ⟨_,hi⟩))
    · rw [joinE_right P Q i (by omega)] at hi
      exact Finset.mem_union.mpr (Or.inr ((Q.mem_edges _).mpr ⟨_,hi⟩))
  · intro h
    apply ((appendDisjoint P Q hj he).mem_edges e).mpr
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi⟩ := (P.mem_edges e).mp h
      let j : Fin (joinLen P Q) := ⟨i.val,by have il:=i.isLt; unfold joinLen; omega⟩
      refine ⟨j,?_⟩
      change joinE P Q j=e
      rw [joinE_left P Q j i.isLt]
      exact hi
    · obtain ⟨i,hi⟩ := (Q.mem_edges e).mp h
      let j : Fin (joinLen P Q) := ⟨P.length+i.val,by have il:=i.isLt; unfold joinLen; omega⟩
      refine ⟨j,?_⟩
      change joinE P Q j=e
      rw [joinE_right P Q j (by change P.length≤P.length+i.val; omega)]
      simpa only [j,Fin.val_mk,Nat.add_sub_cancel_left] using hi

theorem appendDisjoint_interior (hj : OnlyJoin P Q) (he : Disjoint P.edges Q.edges)
    (x : V) :
    (appendDisjoint P Q hj he).Interior x ↔ P.Interior x ∨ x=b ∨ Q.Interior x := by
  have hP := P.positive
  have hQ := Q.positive
  constructor
  · rintro ⟨i,hi,hl,hx⟩
    change i ≠ Fin.last (joinLen P Q) at hl
    change joinV P Q i=x at hx
    by_cases huu : i.val < P.length
    · rw [joinV_left P Q i huu.le] at hx
      exact Or.inl ⟨_, fun e => hi (Fin.ext (congrArg (fun v : Fin (P.length+1) => v.val) e)),
        fun e => (Nat.ne_of_lt huu) (congrArg Fin.val e), hx⟩
    · rw [joinV_right P Q i (by omega)] at hx
      by_cases h : i.val = P.length
      · have hi0 : (⟨i.val-P.length,by have hi:=i.isLt; omega⟩ :
            Fin (Q.length+1)) = 0 := Fin.ext (by simp [h])
        exact Or.inr (Or.inl (hx.symm.trans (congrArg Q.vertex hi0 |>.trans Q.first)))
      · refine Or.inr (Or.inr ⟨_, ?_,?_,hx⟩)
        · intro e
          have hp := congrArg Fin.val e
          change i.val-P.length=0 at hp
          omega
        · intro e
          have hp := congrArg Fin.val e
          change i.val-P.length=Q.length at hp
          exact hl (Fin.ext (show i.val=P.length+Q.length by omega))
  · rintro (⟨i,hi,hl,hx⟩|hxb|⟨i,hi,hl,hx⟩)
    · let j : Fin (joinLen P Q+1) := ⟨i.val,by have il:=i.isLt; unfold joinLen; omega⟩
      refine ⟨j,fun e=>hi (Fin.ext (congrArg (fun v : Fin (joinLen P Q+1) => v.val) e)),?_,?_⟩
      · intro e
        have h := congrArg Fin.val e
        change i.val=P.length+Q.length at h
        have ill := i.isLt
        omega
      · change joinV P Q j=x
        rw [joinV_left P Q j (by have il:=i.isLt; change i.val≤P.length; omega)]
        exact hx
    · subst x
      let j : Fin (joinLen P Q+1) := ⟨P.length,by unfold joinLen; omega⟩
      refine ⟨j,?_,?_,?_⟩
      · intro e
        have h := congrArg Fin.val e
        change P.length=0 at h
        omega
      · intro e
        have h := congrArg Fin.val e
        change P.length=P.length+Q.length at h
        omega
      · change joinV P Q j=b
        rw [joinV_left P Q j (Nat.le_refl P.length)]
        exact P.last
    · let j : Fin (joinLen P Q+1) := ⟨P.length+i.val,by have il:=i.isLt; unfold joinLen; omega⟩
      refine ⟨j,?_,?_,?_⟩
      · intro e
        have h := congrArg Fin.val e
        change P.length+i.val=0 at h
        omega
      · intro e
        have h := congrArg Fin.val e
        change P.length+i.val=P.length+Q.length at h
        exact hl (Fin.ext (show i.val=Q.length by omega))
      · change joinV P Q j=x
        rw [joinV_right P Q j (by change P.length≤P.length+i.val; omega)]
        simpa only [j,Fin.val_mk,Nat.add_sub_cancel_left] using hx

end
end Kuratowski.Graph.Path
