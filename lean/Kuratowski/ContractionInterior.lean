import Kuratowski.ContractionBranches

/-! Native lifting when the contracted vertex is not a branch vertex.
If touched at all, it lies inside just one old wire. -/
namespace Kuratowski.SplitRep
open scoped Classical
universe u v p q r s
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q} {B : Type r} {K : Type s}
variable {G : Graph V E} {Q : Graph W L} {H : Graph B K} {w : W}
variable (A : SplitRep G Q w)

theorem bridge_not_mem_map (F : Finset L) : A.bridge∉F.map A.repr := by
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
  exact A.bridge_unused j hj

/-- Only use the physical bridge if a unique original interior vertex splits. -/
theorem nativePath_exists {a b : W} (P : Q.Path a b) (ha : a≠w) (hb : b≠w) :
    ∃ (R : G.Path (A.ordinary a) (A.ordinary b)) (bridgeUsed : Prop),
      (bridgeUsed → P.Interior w) ∧
      R.edges=(if bridgeUsed then insert A.bridge (P.edges.map A.repr) else P.edges.map A.repr) ∧
      ∀ x,R.Interior x → P.Interior (A.back x) := by
  by_cases hI : P.Interior w
  · obtain ⟨m,hm0,hmn,hm⟩ := hI
    have hl : (0 : Fin (P.length+1))<m := Nat.pos_of_ne_zero (fun h => hm0 (Fin.ext h))
    have hr : m<Fin.last P.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
      (fun h => hmn (Fin.ext h))
    let P₁ := P.slice 0 m hl
    let P₂ := P.slice m (Fin.last P.length) hr
    have no₁ : ¬P₁.Interior w := by
      intro hx
      obtain ⟨i,_,hi,he⟩ := (P.slice_interior_exact hl w).mp hx
      have hh := P.vertex.injective (he.trans hm.symm)
      exact (Nat.ne_of_lt hi) (congrArg Fin.val hh)
    have no₂ : ¬P₂.Interior w := by
      intro hx
      obtain ⟨i,hi,_,he⟩ := (P.slice_interior_exact hr w).mp hx
      have hh := P.vertex.injective (he.trans hm.symm)
      exact (Nat.ne_of_lt hi) (congrArg Fin.val hh.symm)
    let c := A.lift (lastEdge P₁) (P.vertex m)
    have hc : c=A.left ∨ c=A.right := by
      have he : c=A.lift (lastEdge P₁) w := congrArg (A.lift (lastEdge P₁)) hm
      exact he.symm ▸ A.lift_w (lastEdge P₁)
    have hcb : A.back c=w := (A.lift_back _ _).trans hm
    have hStart : A.lift (firstEdge P₁) (P.vertex 0)=A.ordinary a := by
      exact (congrArg (A.lift (firstEdge P₁)) P.first).trans (A.lift_ordinary _ _ ha)
    let R₁ := (liftPath A P₁ no₁).adjust hStart (rfl : c=c)
    have r₁edges : R₁.edges=P₁.edges.map A.repr := by
      rw [Graph.Path.adjust_edges,liftPath_edges]
    have r₁back (x : V) (hx : R₁.Interior x) : P₁.Interior (A.back x) :=
      liftPath_interior_back A P₁ no₁ ((Graph.Path.adjust_interior _ _ _ _).mp hx)
    obtain ⟨R₂,r₂edges,r₂back⟩ := retarget_exists A c hc P₂ no₂
    have he₀ : fixed A c (P.vertex m)=c := by rw [hm,fixed_w]
    have he₁ : fixed A c (P.vertex (Fin.last P.length))=A.ordinary b := by
      rw [P.last,fixed,ite_eq_right hb]
    let T := R₂.adjust he₀ he₁
    have tedges : T.edges=(if NeedsBridge A c P₂ then insert A.bridge (P₂.edges.map A.repr)
        else P₂.edges.map A.repr) := by rw [Graph.Path.adjust_edges,r₂edges]
    have tback (x : V) (hx : T.Interior x) :
        P₂.Interior (A.back x) ∨ (NeedsBridge A c P₂ ∧ A.back x=w ∧ x≠c) :=
      r₂back x ((Graph.Path.adjust_interior _ _ _ _).mp hx)
    have side (i : Fin (R₁.length+1)) : ∃ k, P₁.vertex k=A.back (R₁.vertex i) := by
      obtain ⟨j,hj⟩ := (liftPath A P₁ no₁).adjust_vertex hStart (rfl : c=c) i
      exact ⟨j,(liftPath_vertex_back A P₁ no₁ j).symm.trans (congrArg A.back hj)⟩
    have other (j : Fin (T.length+1)) : ∃ k, P₂.vertex k=A.back (T.vertex j) := by
      rcases T.ends_or_interior j with h|h|h
      · exact ⟨0,P₂.first.trans (hm.trans ((congrArg A.back ((congrArg T.vertex h).trans T.first)).trans hcb).symm)⟩
      · exact ⟨Fin.last P₂.length,P₂.last.trans (P.last.trans
          (((congrArg A.back ((congrArg T.vertex h).trans T.last))).trans (A.ordinary_back b)).symm)⟩
      · rcases tback (T.vertex j) h with hi|hi
        · obtain ⟨k,_,_,hk⟩ := hi
          exact ⟨k,hk⟩
        · exact ⟨0,P₂.first.trans (hm.trans hi.2.1.symm)⟩
    have joint : R₁.OnlyJoin T := by
      intro i j h
      obtain ⟨i',hi'⟩ := side i
      obtain ⟨j',hj'⟩ := other j
      have hh := P.adjacent_slices_onlyJoin hl hr i' j' (hi'.trans ((congrArg A.back h).trans hj'.symm))
      have hh₀ : A.back (R₁.vertex i)=w :=
        hi'.symm.trans (((congrArg P₁.vertex hh.1).trans P₁.last).trans hm)
      have hi : i=Fin.last R₁.length := by
        rcases R₁.ends_or_interior i with h₀|h₁|h₂
        · exfalso
          exact ha ((((congrArg A.back ((congrArg R₁.vertex h₀).trans R₁.first))).trans
            (A.ordinary_back a)).symm.trans hh₀)
        · exact h₁
        · exact (no₁ (hh₀ ▸ r₁back _ h₂)).elim
      have hx : T.vertex j=c := h.symm.trans ((congrArg R₁.vertex hi).trans R₁.last)
      exact ⟨hi,T.vertex.injective (hx.trans T.first.symm)⟩
    have hd : Disjoint R₁.edges T.edges := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      rw [r₁edges] at he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
      rw [tedges] at hf
      have hh : A.repr i∈P₂.edges.map A.repr := by
        by_cases h : NeedsBridge A c P₂
        · rw [ite_eq_left h] at hf
          exact (Finset.mem_insert.mp hf).resolve_left (A.bridge_unused i)
        · rwa [ite_eq_right h] at hf
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hh
      exact Finset.disjoint_left.mp (P.adjacent_slices_edges_disjoint hl hr)
        hi ((A.repr.injective he) ▸ hj)
    let R := R₁.appendDisjoint T joint hd
    refine ⟨R,NeedsBridge A c P₂,fun _ => ⟨m,hm0,hmn,hm⟩,?_,?_⟩
    · have hUnion : P₁.edges ∪ P₂.edges=P.edges :=
        (P.adjacent_slices_edges_union hl hr).trans P.full_slice_edges
      have hMap : P₁.edges.map A.repr ∪ P₂.edges.map A.repr=P.edges.map A.repr := by
        rw [←Finset.map_union,hUnion]
      rw [Graph.Path.appendDisjoint_edges,r₁edges,tedges]
      by_cases h : NeedsBridge A c P₂
      · rw [ite_eq_left h,ite_eq_left h,Finset.union_insert,hMap]
      · rw [ite_eq_right h,ite_eq_right h,hMap]
    · intro x hx
      rcases (R₁.appendDisjoint_interior T joint hd x).mp hx with h|h|h
      · exact P.slice_interior hl _ (r₁back _ h)
      · exact h.symm ▸ hcb.symm ▸ (show P.Interior w from ⟨m,hm0,hmn,hm⟩)
      · rcases tback x h with h|h
        · exact P.slice_interior hr _ h
        · exact h.2.1.symm ▸ (show P.Interior w from ⟨m,hm0,hmn,hm⟩)
  · let R := (liftPath A P hI).adjust (A.lift_ordinary _ _ ha) (A.lift_ordinary _ _ hb)
    refine ⟨R,False,False.elim,?_,?_⟩
    · rw [Graph.Path.adjust_edges,liftPath_edges,ite_eq_right (not_false)]
    · intro x hx
      exact liftPath_interior_back A P hI ((Graph.Path.adjust_interior _ _ _ _).mp hx)

variable (S : Subdivision H Q) (hS : ∀ o,S.branch o≠w)

def nativeOrdinaryBranch : B ↪ V :=
  ⟨fun a => A.ordinary (S.branch a), fun _ _ h => S.branch.injective
    ((A.ordinary_back _).symm.trans ((congrArg A.back h).trans (A.ordinary_back _)))⟩

include A hS in
theorem nonbranch_lifts : Nonempty (Subdivision H G) := by
  have hw (j : K) := nativePath_exists A (S.wire j) (hS _) (hS _)
  choose R b hb he hi using hw
  refine ⟨⟨nativeOrdinaryBranch A S,R,?_,?_,?_⟩⟩
  · intro j o hj
    have hh := hi j _ hj
    change (S.wire j).Interior (A.back (A.ordinary (S.branch o))) at hh
    rw [A.ordinary_back] at hh
    exact S.interior_avoids_branch j o hh
  · intro j k hjk x h₁ h₂
    exact S.internal_disjoint j k hjk _ (hi j x h₁) (hi k x h₂)
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro e hj hk
    have splitMem (j : K) {e : E} (h : e∈(R j).edges) :
        (b j ∧ e=A.bridge) ∨ e∈(S.wire j).edges.map A.repr := by
      rw [he] at h
      by_cases g : b j
      · rw [ite_eq_left g] at h
        exact (Finset.mem_insert.mp h).imp (fun h => ⟨g,h⟩) id
      · rw [ite_eq_right g] at h
        exact Or.inr h
    rcases splitMem j hj with g|g <;> rcases splitMem k hk with f|f
    · exact S.internal_disjoint j k hjk w (hb j g.1) (hb k f.1)
    · exact bridge_not_mem_map A _ (g.2 ▸ f)
    · exact bridge_not_mem_map A _ (f.2 ▸ g)
    · obtain ⟨i,hi,hei⟩ := Finset.mem_map.mp g
      obtain ⟨l,hl,hel⟩ := Finset.mem_map.mp f
      exact Finset.disjoint_left.mp (S.edge_disjoint j k hjk)
        hi (A.repr.injective (hel.trans hei.symm) ▸ hl)

#print axioms nativePath_exists
#print axioms nonbranch_lifts
end
end Kuratowski.SplitRep
