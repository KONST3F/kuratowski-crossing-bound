import Kuratowski.NodalTrip

/-! The four small two-part templates used in the bipartite nodal
case. The values 3, 9, 2 and 1 count distinct actual edge sets. -/
namespace Kuratowski.OnePart.Trip
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
  FiniteWitness Bank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] {P : Plan G F .K33} {C N : P.Com}
    {U B : Finset E} {s : Bool}

omit [Fintype V] [LinearOrder V] in
theorem left_match (D : Subdivision Kind.K33.graph G) {U : Finset E}
    (h : Trip D U (seat D s)) (p q : Perm3) :
    Trip D U ((marks ((Aut.six p q s).on D)).place ∘ L) :=
  h.permute p (fun i => (left_at _ _ _ _ i).symm)

omit [Fintype V] [LinearOrder V] in
theorem right_match (D : Subdivision Kind.K33.graph G) {U : Finset E}
    (h : Trip D U (seat D (!s))) (p q : Perm3) :
    Trip D U ((marks ((Aut.six p q s).on D)).place ∘ R) :=
  h.permute q (fun i => (right_at _ _ _ _ i).symm)

theorem same (d : C≠N) (ht : Trip P.D U (seat P.D s)) (hs : U ⊆ P.zone (.inl C))
    (hu : Trip P.D B (seat P.D s)) (hv : B ⊆ P.zone (.inl N)) :
    Payout P.D (U ∪ B) 3 := by
  let p := Equiv.refl (Fin 3)
  apply two (l:=L) (r:=L) d (Aut.six p p s)
    (left_match _ ht _ _) hs (left_match _ hu _ _) hv
  rw [left_menu]
  exact menu249

theorem opposite (d : C≠N) (ht : Trip P.D U (seat P.D s)) (hs : U ⊆ P.zone (.inl C))
    (hu : Trip P.D B (seat P.D (!s))) (hv : B ⊆ P.zone (.inl N)) :
    Payout P.D (U ∪ B) 9 := by
  let p := Equiv.refl (Fin 3)
  apply two (l:=L) (r:=R) d (Aut.six p p s)
    (left_match _ ht _ _) hs (right_match _ hu _ _) hv
  rw [left_menu,right_menu]
  exact menu250

theorem to_row (d : C≠N) {i : Kind.K33.Edge} (ht : Over P.D i U)
    (hs : U ⊆ P.zone (.inl C)) (hu : Trip P.D B (seat P.D s)) (hv : B ⊆ P.zone (.inl N)) :
    Payout P.D (U ∪ B) 2 := by
  obtain ⟨a,b,ha⟩ : ∃ a b,Link P.D (seat P.D s a) (seat P.D (!s) b) U := by
    cases s
    · exact ⟨i.1,i.2,ht⟩
    · exact ⟨i.2,i.1,ht.symm⟩
  let p : Perm3 := Equiv.swap 0 a
  let q : Perm3 := Equiv.swap 0 b
  apply with_path (a:=L 0) (b:=R 0) (l:=L) d (Aut.six p q s) _ hs
    (left_match _ hu _ _) hv
  · rw [left_menu]
    exact menu209
  · rw [left_at,right_at]
    simpa [p,q] using ha

def turn : Perm3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

theorem reversed (d : C≠N) {a b c e : Fin 3} (hac : a≠c) (hbe : b≠e)
    (ht : Trip P.D U (TripodAttach.leaves (seat P.D s a) (seat P.D (!s) b) (seat P.D (!s) e)))
    (hs : U ⊆ P.zone (.inl C))
    (hu : Trip P.D B (TripodAttach.leaves (seat P.D (!s) b) (seat P.D s a) (seat P.D s c)))
    (hv : B ⊆ P.zone (.inl N)) :
    Payout P.D (U ∪ B) 1 := by
  obtain ⟨p,h₀,h₁⟩ := perm2 (by decide : 2≤3) a c hac
  obtain ⟨q,g₀,g₁⟩ := perm2 (by decide : 2≤3) b e hbe
  change p 0=a at h₀
  change p 1=c at h₁
  change q 0=b at g₀
  change q 1=e at g₁
  let A := Aut.six p q s
  have E₁ : Trip P.D B ((marks (A.on P.D)).place ∘ LLR) := by
    apply hu.permute turn
    intro i
    fin_cases i
    · exact ((left_at P.D p q s 0).trans (congrArg (seat P.D s) h₀)).symm
    · exact ((left_at P.D p q s 1).trans (congrArg (seat P.D s) h₁)).symm
    · exact ((right_at P.D p q s 0).trans (congrArg (seat P.D (!s)) g₀)).symm
  have E₂ : Trip P.D U ((marks (A.on P.D)).place ∘ LRR) := by
    apply ht.permute (Equiv.refl _)
    intro i
    fin_cases i
    · exact ((left_at P.D p q s 0).trans (congrArg (seat P.D s) h₀)).symm
    · exact ((right_at P.D p q s 0).trans (congrArg (seat P.D (!s)) g₀)).symm
    · exact ((right_at P.D p q s 1).trans (congrArg (seat P.D (!s)) g₁)).symm
  apply Payout.flip
  apply two (l:=LLR) (r:=LRR) d.symm A E₁ hv E₂ hs
  rw [llr_menu,lrr_menu]
  exact menu253

#print axioms same
#print axioms opposite
#print axioms to_row
#print axioms reversed
end
end Kuratowski.OnePart.Trip
