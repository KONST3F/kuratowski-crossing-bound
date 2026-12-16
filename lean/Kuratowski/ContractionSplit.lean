import Kuratowski.ContractionBranches

namespace Kuratowski.SplitRep
open scoped Classical
universe u v p q r s
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q} {B : Type r} {K : Type s}
variable {G : Graph V E} {Q : Graph W L} {H : Graph B K} {w : W}
variable (A : SplitRep G Q w) (S : Subdivision H Q) (o : B) (ho : S.branch o=w)

abbrev SplitNode := {a : B // a≠o} ⊕ Bool

def splitForget : SplitNode o → B :=
  Sum.elim Subtype.val (fun _ => o)

def splitToG : SplitNode o → V :=
  Sum.elim (fun a => A.ordinary (S.branch a.1)) (fun b => if b=false then A.left else A.right)

include ho in
theorem splitToG_back (x : SplitNode o) :
    A.back (splitToG A S o x)=S.branch (splitForget o x) := by
  rcases x with a|b
  · exact A.ordinary_back _
  · cases b
    · exact A.back_left.trans ho.symm
    · exact A.back_right.trans ho.symm

include ho in
theorem splitToG_injective : Function.Injective (splitToG A S o) := by
  intro x y he
  have hh := S.branch.injective (((splitToG_back A S o ho x).symm.trans (congrArg A.back he)).trans
    (splitToG_back A S o ho y))
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (Subtype.ext hh)
  · exact (x.2 hh).elim
  · exact (y.2 hh.symm).elim
  · cases x <;> cases y
    · rfl
    · exact (A.distinct he).elim
    · exact (A.distinct he.symm).elim
    · rfl

def splitEnd (a : B) (j : L) : SplitNode o :=
  if h : a=o then .inr (if A.lift j w=A.left then false else true) else .inl ⟨a,h⟩

theorem splitEnd_forget (a : B) (j : L) : splitForget o (splitEnd A o a j)=a := by
  unfold splitEnd
  split
  · exact (by rename_i h; exact h.symm)
  · rfl

include ho in
theorem splitEnd_physical (a : B) (j : L) :
    splitToG A S o (splitEnd A o a j)=A.lift j (S.branch a) := by
  unfold splitEnd
  split
  · rename_i h
    have hh := (congrArg S.branch h).trans ho
    rw [hh]
    by_cases hL : A.lift j w=A.left
    · simp [splitToG,hL]
    · have hR := (A.lift_w j).resolve_left hL
      exact (by simpa [splitToG,hL] using hR.symm)
  · rename_i h
    exact (A.lift_ordinary j (S.branch a) (fun h' => h (S.branch.injective (h'.trans ho.symm)))).symm

def splitGraph : Graph (SplitNode o) (K ⊕ Unit) where
  ends e := e.elim
    (fun j => (splitEnd A o (H.ends j).1 (firstEdge (S.wire j)),
               splitEnd A o (H.ends j).2 (lastEdge (S.wire j))))
    (fun _ => (.inr false,.inr true))

theorem splitGraph_old_ordinary {j : K} {a b : B} (h : H.Joins j a b)
    (ha : a≠o) (hb : b≠o) :
    (splitGraph A S o).Joins (.inl j) (.inl ⟨a,ha⟩) (.inl ⟨b,hb⟩) := by
  rcases h with h|h
  · exact Or.inl (by simp [splitGraph,h,splitEnd,ha,hb])
  · exact Or.inr (by simp [splitGraph,h,splitEnd,ha,hb])

def splitOriginalWire (j : K) :
    G.Path (splitToG A S o ((splitGraph A S o).ends (.inl j)).1)
      (splitToG A S o ((splitGraph A S o).ends (.inl j)).2) :=
  (liftPath A (S.wire j) (ho ▸ S.interior_avoids_branch j o)).adjust
    (splitEnd_physical A S o ho _ _).symm (splitEnd_physical A S o ho _ _).symm

theorem splitOriginalWire_edges (j : K) :
    (splitOriginalWire A S o ho j).edges=(S.wire j).edges.map A.repr := by
  rw [splitOriginalWire,Graph.Path.adjust_edges,liftPath_edges]

theorem splitOriginalWire_interior (j : K) (x : V)
    (h : (splitOriginalWire A S o ho j).Interior x) :
    (S.wire j).Interior (A.back x) :=
  liftPath_interior_back A _ _ ((Graph.Path.adjust_interior _ _ _ _).mp h)

def splitBridgeWire :
    G.Path (splitToG A S o ((splitGraph A S o).ends (.inr ())).1)
           (splitToG A S o ((splitGraph A S o).ends (.inr ())).2) := by
  let R : Graph.Ramp G (fun x => if x=A.right then 1 else 0) A.left A.right :=
    .cons A.bridge A.bridge_joins (by simp [A.distinct]) (.nil _)
  exact R.toPath A.distinct

theorem splitBridgeWire_edges : (splitBridgeWire A S o).edges={A.bridge} := by
  rw [splitBridgeWire,Graph.Ramp.path_edges]
  simp [Graph.Ramp.support,Graph.Ramp.edgesList]

theorem splitBridgeWire_interior (x : V) : ¬(splitBridgeWire A S o).Interior x := by
  rintro ⟨i,h0,h1,_⟩
  have hi := i.isLt
  change i.val<2 at hi
  by_cases hh : i.val=0
  · exact h0 (Fin.ext hh)
  · exact h1 (Fin.ext (by change i.val=1; omega))

def splitNativeSubdivision : Subdivision (splitGraph A S o) G where
  branch := ⟨splitToG A S o,splitToG_injective A S o ho⟩
  wire j := match j with
    | .inl j => splitOriginalWire A S o ho j
    | .inr () => splitBridgeWire A S o
  interior_avoids_branch j a h := by
    rcases j with j|⟨⟩
    · have h' := splitOriginalWire_interior A S o ho j _ h
      change (S.wire j).Interior (A.back (splitToG A S o a)) at h'
      rw [splitToG_back A S o ho] at h'
      exact S.interior_avoids_branch j _ h'
    · exact splitBridgeWire_interior A S o _ h
  internal_disjoint j k h x hx hy := by
    rcases j with j|⟨⟩
    · rcases k with k|⟨⟩
      · exact S.internal_disjoint _ _ (fun h' => h (congrArg Sum.inl h')) _
          (splitOriginalWire_interior A S o ho j _ hx) (splitOriginalWire_interior A S o ho k _ hy)
      · exact splitBridgeWire_interior A S o _ hy
    · exact splitBridgeWire_interior A S o _ hx
  edge_disjoint j k h := by
    have hbr (i : K) : A.bridge∉(S.wire i).edges.map A.repr := by
      intro hx
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp hx
      exact A.bridge_unused e he
    rcases j with j|⟨⟩ <;> rcases k with k|⟨⟩
    · change Disjoint (splitOriginalWire A S o ho j).edges (splitOriginalWire A S o ho k).edges
      rw [splitOriginalWire_edges,splitOriginalWire_edges]
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨a,ha,ha'⟩ := Finset.mem_map.mp he
      obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hf
      have hh := A.repr.injective (ha'.trans hb'.symm)
      exact Finset.disjoint_left.mp (S.edge_disjoint _ _ (fun h' => h (congrArg Sum.inl h'))) ha (hh.symm ▸ hb)
    · change Disjoint (splitOriginalWire A S o ho j).edges (splitBridgeWire A S o).edges
      rw [splitOriginalWire_edges,splitBridgeWire_edges,Finset.disjoint_singleton_right]
      exact hbr j
    · change Disjoint (splitBridgeWire A S o).edges (splitOriginalWire A S o ho k).edges
      rw [splitOriginalWire_edges,splitBridgeWire_edges,Finset.disjoint_singleton_left]
      exact hbr k
    · exact (h rfl).elim

#print axioms splitNativeSubdivision
end
end Kuratowski.SplitRep
