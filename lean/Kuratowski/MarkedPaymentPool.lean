import Kuratowski.MarkedCash

/-! Native one-owner sums. These include every admissible local edge
pair, irrespective of how many such pairs alternate in the drawing. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

theorem sum_cell {I J : Type} [Fintype I] (U : Finset J) (f : J → ℕ)
    (pay : I → ℕ) (B : I → Finset J) (sub : ∀ i, B i ⊆ U)
    (disj : ∀ i j x, x∈B i → x∈B j → i=j)
    (paid : ∀ i, pay i ≤ ∑ j ∈ B i, f j) :
    ∑ i,pay i ≤ ∑ j∈U,f j := by
  have hd : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint B := by
    intro i _ j _ hn
    exact Finset.disjoint_left.mpr fun x hx hy => hn (disj i j x hx hy)
  calc
    _ ≤ ∑ i,∑ x∈B i, f x := Finset.sum_le_sum (fun i _ => paid i)
    _ = ∑ x∈Finset.univ.biUnion B,f x := (Finset.sum_biUnion hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun x hx => by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact sub i hi

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (C : P.Com) (B : Physical P.D)

theorem zone_active (i : P.Part) : P.zone i ⊆ F := by
  intro e he
  exact ((mem_piece _ _ _ _ _).mp he).choose

theorem zone_identifies {i j : P.Part} {x : E} (h : x ∈ P.zone i)
    (g : x ∈ P.zone j) : i=j := by
  by_contra hn
  exact Finset.disjoint_left.mp (P.apart hn) h g

theorem exterior_active {S : Finset E} (h : S \ P.D.edges ⊆ F) : S ⊆ F := by
  intro e he
  by_cases hc : e∈P.D.edges
  · exact P.inside hc
  · exact h (Finset.mem_sdiff.mpr ⟨he,hc⟩)

def sole (i : P.Part) (S : Finset E) :=
  (S \ P.D.edges).Nonempty ∧ S \ P.D.edges ⊆ P.zone i

theorem sole_disjoint {i j : P.Part} {S : Finset E} (h : P.sole i S)
    (g : P.sole j S) : i=j := by
  obtain ⟨e,he⟩ := h.1
  exact P.zone_identifies (h.2 he) (g.2 he)

theorem cells :
    ∃ cell : P.Key C → Finset (Finset E),
      (∀ r S, S ∈ cell r → IsKuratowski G S ∧ P.sole (.inl C) S) ∧
      (∀ r t S, S ∈ cell r → S ∈ cell t → r=t) ∧
      ∀ r (w : E → ℕ), (∀ e, 1 ≤ w e) →
          faceValue w (P.requires C r) (P.debit C B r) ≤ ∑ S ∈ cell r, edgeMass w S := by
  obtain ⟨T,ht⟩ := P.triple_cells C B
  let ex (r : P.Key C) := Exceptional P.D ((P.alloc C).trace r)
  have pl (r : P.Key C) (h : ¬ex r) :=
    (P.debit_paid C B r h).bundle ((P.alloc C).contains r) (P.debit_old C B r)
  let cell (r : P.Key C) : Finset (Finset E) :=
    if h : ex r then {T ⟨r,h⟩} else (pl r h).choose
  have tr {r : P.Key C} {S : Finset E} (h : ex r) (hs : S∈cell r) :
      S=T ⟨r,h⟩ := by simpa [cell,h] using hs
  have rg {r : P.Key C} {S : Finset E} (h : ¬ex r) (hs : S∈cell r) :
      IsKuratowski G S ∧ S \ P.D.edges = (P.alloc C).trace r := by
    exact (pl r h).choose_spec.1 S (by simpa only [cell,dite_eq_right h] using hs)
  have impossible {r t : P.Key C} {S : Finset E} (h : ex r) (hh : ¬ex t)
      (hs : S ∈ cell r) (hs' : S∈cell t) : False := by
    obtain ⟨s,u,L⟩ := Link.request (P.alloc C) t
    rw [← (rg hh hs').2,tr h hs] at L
    exact (ht ⟨r,h⟩).2.2.2.1 s.val u.val L
  refine ⟨cell,?_,?_,?_⟩
  · intro r S hs
    by_cases h : ex r
    · rw [tr h hs]
      obtain ⟨h0,h1,h2,_⟩ := ht ⟨r,h⟩
      exact ⟨h0,(P.path_hit C r).mono h1,h2⟩
    · obtain ⟨h0,h1⟩ := rg h hs
      refine ⟨h0,?_⟩
      unfold sole
      rw [h1]
      exact ⟨P.path_hit C r,P.path_zone C r⟩
  · intro r t S hs hs'
    by_cases h : ex r <;> by_cases hh : ex t
    · exact congrArg Subtype.val (T.injective ((tr h hs).symm.trans (tr hh hs')))
    · exact (impossible h hh hs hs').elim
    · exact (impossible hh h hs' hs).elim
    · exact (P.alloc C).trace.injective ((rg h hs).2.symm.trans (rg hh hs').2)
  · intro r w hw
    by_cases h : ex r
    · simp only [cell,dite_eq_left h,Finset.sum_singleton]
      exact (ht ⟨r,h⟩).2.2.2.2 w hw
    · simp only [cell,dite_eq_right h]
      exact (pl r h).choose_spec.2 w hw

variable [Fintype E]
def purse (i : P.Part) : Finset (Finset E) :=
  (kuratowskiSets G F).filter (P.sole i)

theorem mem_purse (i : P.Part) (S : Finset E) :
    S ∈ P.purse i ↔ IsKuratowski G S ∧ P.sole i S := by
  rw [purse,Finset.mem_filter,mem_kuratowskiSets]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨P.exterior_active (h.2.2.trans
    (P.zone_active i)),h.1⟩,h.2⟩⟩

theorem component_cost (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    (∑ l : P.Out C, w l.val.val.edge.val * ((P.old B (.inl ⟨C,l⟩)).map w).sum) +
    (∑ q : P.PairKey C, edgeMass w q.val) ≤ ∑ S ∈ P.purse (.inl C),edgeMass w S := by
  obtain ⟨cell,hsub,hinj,hpaid⟩ := P.cells C B
  have h := sum_cell (P.purse (.inl C)) (edgeMass w)
      (fun r => faceValue w (P.requires C r) (P.debit C B r)) cell
      (fun r S hs => (P.mem_purse _ S).mpr (hsub r S hs)) hinj (fun r => hpaid r w hw)
  rw [Fintype.sum_sum_type] at h
  refine le_trans (Nat.add_le_add (Finset.sum_le_sum fun l _ => ?_)
    (Finset.sum_le_sum fun q _ => ?_)) h
  · simp only [requires,required,faceValue,edgeMass,Finset.prod_singleton,debit]
    exact Nat.mul_le_mul_left _ (le_max_right _ _)
  · simp [requires,required,faceValue,debit]

theorem extra_cost (e : P.Extra) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    w e.val * ((P.old B (.inr e)).map w).sum ≤ ∑ S ∈ P.purse (.inr e),edgeMass w S := by
  obtain ⟨cell,hsub,hpaid⟩ := (P.settles B (.inr e) (P.extra_regular e)).bundle
    (Finset.Subset.refl _) (B.paid_old _ _ _)
  refine le_trans ?_ ((hpaid w hw).trans (Finset.sum_le_sum_of_subset ?_))
  · simp only [faceValue,trace,edgeMass,Finset.prod_singleton]
    exact Nat.mul_le_mul_left _ (le_max_right _ _)
  intro S hs
  obtain ⟨h0,h1⟩ := hsub S hs
  apply (P.mem_purse _ _).mpr
  refine ⟨h0,?_⟩
  unfold sole
  rw [h1]
  exact ⟨Finset.singleton_nonempty _,P.trace_zone (.inr e)⟩

#print axioms component_cost
#print axioms extra_cost
end Plan
end
end Kuratowski.OnePart
