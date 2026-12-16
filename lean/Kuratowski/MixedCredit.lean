import Kuratowski.MixedFork
import WitnessResolve
import Kuratowski.MixedChecks

/-! Binding the finite four-site checker to a physical mixed thread
and a rooted nodal pair. No shadow owner is substituted for an edge. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

variable {C : P.Com} {r : P.Thread}

theorem mixed_less (hr : MarkOf P.D (P.source r).val) :
    (P.source r).val < (P.target r).val := by
  apply lt_of_le_of_ne _ (P.trace_link r).ne
  rcases r with ⟨N,l⟩|e
  · exact depart_le P.D F N P.conn ⟨_,foot_mem (P.a N),hr⟩ l.val.val
  · exact min_le_max

omit [Fintype V] in
private theorem cmp4 {X : Subdivision k.graph G} (a b c d : On X) (x y : k.Vertex)
    (hx : X.branch x=c.val) (hy : X.branch y=d.val) (h : a.val < b.val)
    (i j : Fin 4) (e : k.Edge)
    (hi : site X (Pass.four a b c d i) = .inr e)
    (hj : site X (Pass.four a b c d j) = .inr e) :
    Pass.increasing i j =
      compare (Pass.four a b c d i).val (Pass.four a b c d j).val := by
  have two {t : Fin 4} (he : site X (Pass.four a b c d t) = .inr e) : t=0 ∨ t=1 := by
    fin_cases t
    · exact .inl rfl
    · exact .inr rfl
    · change site X c = _ at he
      rw [site_branch _ _ hx] at he; contradiction
    · change site X d = _ at he
      rw [site_branch _ _ hy] at he; contradiction
  rcases two hi with rfl|rfl <;> rcases two hj with rfl|rfl
  · exact (compare_eq_iff_eq.mpr (rfl : a.val=a.val)).symm
  · exact (compare_lt_iff_lt.mpr h).symm
  · exact (compare_gt_iff_gt.mpr h).symm
  · exact (compare_eq_iff_eq.mpr (rfl : b.val=b.val)).symm

theorem credit_pair (d : P.componentOf r ≠ .inl C)
    (hr : MarkOf P.D (P.source r).val) (x y : k.Vertex)
    (ok : Pass.eligible (P.fromSite r) (P.toSite r) (.inl x) (.inl y) Pass.increasing = true) :
    P.Credit C r (P.D.branch x) (P.D.branch y) := by
  let c : On P.D := ⟨P.D.branch x,branch_on _ _⟩
  let b : On P.D := ⟨P.D.branch y,branch_on _ _⟩
  rintro _ ⟨Q,rfl,hq⟩ hs
  obtain ⟨A,ha,ho,hi⟩ := P.trace_resident r
  have hsub : A.edges ⊆ P.zone (P.componentOf r) := ha.symm ▸ P.trace_zone r
  rw [←ha]
  apply Payout.one
  apply Pass.resolve_with P.D P.ord (P.source r) (P.target r) c b A Q ho hq
    (Disjoint.mono hsub hs (P.apart d)) (fun z hz hw =>
      P.resident_apart d (hi z hz) (outside_inside hq hs hw)) Pass.increasing
  · rw [site_branch _ c (a:=x) rfl,site_branch _ b (a:=y) rfl]
    exact ok
  · exact cmp4 _ _ _ _ x y rfl rfl (P.mixed_less hr)

#print axioms credit_pair
end
end Kuratowski.OnePart.Plan
