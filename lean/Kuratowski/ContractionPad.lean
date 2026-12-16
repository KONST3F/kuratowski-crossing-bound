import Kuratowski.ContractionPath
import Kuratowski.BGMixedDeletions

namespace Kuratowski.UnitRouting.Stage
open scoped Classical
universe u v
noncomputable section
variable {V : Type u} {E : Type v} {G : Graph V E} {a z b : V} {e : E}
variable (P : G.Path z b) (he : G.Joins e a z) (ha : ∀ i,P.vertex i≠a)

theorem prepend_exact_edges : (prepend G P he ha).edges=insert e P.edges := by
  ext f
  constructor
  · intro hf
    obtain ⟨i,hi⟩ := ((prepend G P he ha).mem_edges f).mp hf
    rcases prepend_edge_cases G P he ha i with hh|⟨j,hj⟩
    · exact Finset.mem_insert.mpr (Or.inl (hi.symm.trans hh))
    · exact Finset.mem_insert.mpr (Or.inr ((P.mem_edges _).mpr ⟨j,hj.symm.trans hi⟩))
  · intro hf
    rcases Finset.mem_insert.mp hf with h|h
    · exact ((prepend G P he ha).mem_edges _).mpr ⟨⟨0,(prepend G P he ha).positive⟩,h.symm⟩
    · obtain ⟨j,hj⟩ := (P.mem_edges _).mp h
      exact ((prepend G P he ha).mem_edges _).mpr ⟨j.succ,hj⟩

theorem prepend_interior_cases (x : V) (h : (prepend G P he ha).Interior x) :
    x=z ∨ P.Interior x := by
  obtain ⟨i,h0,h1,hi⟩ := h
  refine Fin.cases ?_ (fun j => ?_) i h0 h1 hi
  · intro h
    exact (h rfl).elim
  · intro _ h₁ h'
    change Fin (P.length+1) at j
    change P.vertex j=x at h'
    by_cases hj : j=0
    · exact Or.inl (h'.symm.trans ((congrArg P.vertex hj).trans P.first))
    · have hlast : j≠Fin.last P.length := fun h =>
        h₁ ((congrArg Fin.succ h).trans (Fin.succ_last _))
      exact Or.inr ⟨j,hj,hlast,h'⟩
end
end Kuratowski.UnitRouting.Stage

namespace Kuratowski.SplitRep
open scoped Classical
open UnitRouting.Stage
universe u v p q
noncomputable section
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q}
variable {G : Graph V E} {Q : Graph W L} {w : W}
variable (A : SplitRep G Q w) (c : V) (hc : c=A.left ∨ c=A.right)
variable {s t : W} (P : Q.Path s t)

def fixed (x : W) : V := if x=w then c else A.ordinary x

theorem fixed_w : fixed A c w=c := by simp [fixed]

include hc in
theorem fixed_back (a : W) : A.back (fixed A c a)=a := by
  unfold fixed
  split
  · rename_i h
    rcases hc with h₀|h₀
    · exact h₀.symm ▸ h.symm ▸ A.back_left
    · exact h₀.symm ▸ h.symm ▸ A.back_right
  · exact A.ordinary_back _

def NeedsBridge : Prop :=
  A.lift (firstEdge P) s≠fixed A c s ∨ A.lift (lastEdge P) t≠fixed A c t

theorem wrong_only_at_w {j : L} {a : W} (h : A.lift j a≠fixed A c a) : a=w := by
  by_contra hn
  exact h ((A.lift_ordinary j a hn).trans (ite_eq_right hn).symm)

theorem bridge_between {x y : V}
    (hx : x=A.left ∨ x=A.right) (hy : y=A.left ∨ y=A.right) (hne : x≠y) :
    G.Joins A.bridge x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (hne rfl).elim
  · exact A.bridge_joins
  · exact A.bridge_joins.symm
  · exact (hne rfl).elim

include hc in
theorem retarget_exists (hI : ¬P.Interior w) :
    ∃ B : G.Path (fixed A c s) (fixed A c t),
      B.edges = (if NeedsBridge A c P then insert A.bridge (P.edges.map A.repr) else P.edges.map A.repr) ∧
      ∀ x,B.Interior x → P.Interior (A.back x) ∨ (NeedsBridge A c P ∧ A.back x=w ∧ x≠c) := by
  let R := liftPath A P hI
  by_cases hs : A.lift (firstEdge P) s=fixed A c s
  · by_cases ht : A.lift (lastEdge P) t=fixed A c t
    · refine ⟨R.adjust hs ht,?_,?_⟩
      · rw [Graph.Path.adjust_edges,liftPath_edges,ite_eq_right (by simp [NeedsBridge,hs,ht])]
      · intro x hx
        exact Or.inl (liftPath_interior_back A P hI ((Graph.Path.adjust_interior _ _ _ _).mp hx))
    · have htW := wrong_only_at_w A c ht
      have hsW : s≠w := fun h => P.endpoints_ne (h.trans htW.symm)
      have hopen : fixed A c t=c := by rw [htW,fixed_w]
      have hwrong : A.lift (lastEdge P) t≠c := fun h => ht (h.trans hopen.symm)
      have hjoin : G.Joins A.bridge (fixed A c t) (A.lift (lastEdge P) t) := by
        have he := congrArg (A.lift (lastEdge P)) htW
        rw [hopen,he]
        exact bridge_between A hc (A.lift_w _) (fun h => hwrong (he.trans h.symm))
      have hb₀ : A.back (fixed A c t)=w := (fixed_back A c hc t).trans htW
      have hskip (i : Fin (R.reverse.length+1)) : R.reverse.vertex i≠fixed A c t := by
        have hFirst : A.lift (firstEdge P) s≠fixed A c t := by
          intro h
          apply hsW
          exact (A.lift_back _ _).symm.trans ((congrArg A.back h).trans hb₀)
        exact liftPath_avoids A P hI i.rev _ hb₀ hFirst ht
      let S := (prepend G R.reverse hjoin hskip).reverse
      have hNeed : NeedsBridge A c P := Or.inr ht
      refine ⟨S.adjust hs rfl,?_,?_⟩
      · rw [Graph.Path.adjust_edges,Graph.Path.reverse_edges,prepend_exact_edges,
          Graph.Path.reverse_edges,liftPath_edges,ite_eq_left hNeed]
      · intro x hx
        have hx := (Graph.Path.adjust_interior _ _ _ _).mp hx
        have hx := (Graph.Path.reverse_interior _ _).mp hx
        rcases prepend_interior_cases _ _ _ x hx with hx|hx
        · exact Or.inr ⟨hNeed,(congrArg A.back hx).trans ((A.lift_back _ _).trans htW),hx.symm ▸ hwrong⟩
        · exact Or.inl (liftPath_interior_back A P hI ((Graph.Path.reverse_interior _ _).mp hx))
  · have hsW := wrong_only_at_w A c hs
    have htW : t≠w := fun h => P.endpoints_ne (hsW.trans h.symm)
    have ht : A.lift (lastEdge P) t=fixed A c t := (A.lift_ordinary _ _ htW).trans (ite_eq_right htW).symm
    have hopen : fixed A c s=c := by rw [hsW,fixed_w]
    have hwrong : A.lift (firstEdge P) s≠c := fun h => hs (h.trans hopen.symm)
    have hjoin : G.Joins A.bridge (fixed A c s) (A.lift (firstEdge P) s) := by
      have he := congrArg (A.lift (firstEdge P)) hsW
      rw [hopen,he]
      exact bridge_between A hc (A.lift_w _) (fun h => hwrong (he.trans h.symm))
    have hb₀ : A.back (fixed A c s)=w := (fixed_back A c hc s).trans hsW
    have hskip (i : Fin (R.length+1)) : R.vertex i≠fixed A c s := by
      have hLast : A.lift (lastEdge P) t≠fixed A c s := by
        intro h
        apply htW
        exact (A.lift_back _ _).symm.trans ((congrArg A.back h).trans hb₀)
      exact liftPath_avoids A P hI i _ hb₀ hs hLast
    let S := prepend G R hjoin hskip
    have hNeed : NeedsBridge A c P := Or.inl hs
    refine ⟨S.adjust rfl ht,?_,?_⟩
    · rw [Graph.Path.adjust_edges,prepend_exact_edges,liftPath_edges,ite_eq_left hNeed]
    · intro x hx
      rcases prepend_interior_cases _ _ _ x ((Graph.Path.adjust_interior _ _ _ _).mp hx) with hx|hx
      · exact Or.inr ⟨hNeed,(congrArg A.back hx).trans ((A.lift_back _ _).trans hsW),hx.symm ▸ hwrong⟩
      · exact Or.inl (liftPath_interior_back A P hI hx)

#print axioms retarget_exists
end
end Kuratowski.SplitRep
