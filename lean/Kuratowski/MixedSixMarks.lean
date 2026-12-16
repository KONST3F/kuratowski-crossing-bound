import Kuratowski.MixedSixNodes

/-! A mixed path with two marked terminals and a monochromatic
nodal part. The disjoint-carrier case normalizes the entire nodal
class to the left row before reading the checked packet. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33)
open Bank
variable {C : P.Com} {r : P.Thread} {i j : Kind.K33.Edge} {s : Bool}
    {x y z : V}

attribute [local instance] FiniteWitness.edgeDE
variable {a b c t : Fin 3} {u : Bool}

theorem mixed_row_adjacent (d : P.componentOf r ≠ .inl C)
    (cover : ∀j,seat P.D s j∈({x,y,z} : Finset V))
    (hi : (P.D.wire (host6 u a b)).Interior (P.source r).val)
    (hj : (P.D.wire (host6 u a t)).Interior (P.target r).val) (bt : b≠t) :
    P.Third C r x y z 2 := by
  let p := Equiv.swap (0:Fin 3) a
  have hp : p 0=a := Equiv.swap_apply_left _ _
  obtain ⟨q,hq,hq'⟩ := perm2 (by decide : 2≤3) b t bt
  change q 0=b at hq
  change q 1=t at hq'
  let A := Aut.six p q u
  have h0 : A.e (old50.carrier 0)=host6 u a b := by
    change (Aut.six p q u).e (0,0)=_
    rw [host6_edge,hp,hq]
  have h1 : A.e (old50.carrier 1)=host6 u a t := by
    change (Aut.six p q u).e (0,1)=_
    rw [host6_edge,hp,hq']
  obtain ⟨M,hm,hM⟩ := P.two_marks6 old50 A h0 h1 (by decide) hi hj
  intro T H hs
  by_cases hu : u=s
  · rw [←hu] at cover
    refine P.third_menu d _ M (bank false) (.inr 0) (.inr 1)
      (.inl ⟨hm,hM⟩) (bank_injective _) ?_ packet238 H hs
    intro i
    change P.D.branch ((Aut.six p q u).v (left i))∈_
    rw [host6_left];exact cover _
  have hn : (!u)=s := by cases s <;> cases u <;> first | rfl | contradiction
  rw [←hn] at cover
  refine P.third_menu d _ M (bank true) (.inr 0) (.inr 1)
    (.inl ⟨hm,hM⟩) (bank_injective _) ?_ packet241 H hs
  intro i
  change P.D.branch ((Aut.six p q u).v (right i))∈_
  rw [host6_right];exact cover _

theorem mixed_row_disjoint (d : P.componentOf r ≠ .inl C)
    (cover : ∀j,seat P.D s j∈({x,y,z} : Finset V))
    (hi : (P.D.wire (host6 s a b)).Interior (P.source r).val)
    (hj : (P.D.wire (host6 s c t)).Interior (P.target r).val)
    (ac : a≠c) (bt : b≠t) : P.Third C r x y z 2 := by
  obtain ⟨p,hp,hp'⟩ := perm2 (by decide : 2≤3) a c ac
  obtain ⟨q,hq,hq'⟩ := perm2 (by decide : 2≤3) b t bt
  change p 0=a at hp
  change p 1=c at hp'
  change q 0=b at hq
  change q 1=t at hq'
  let A := Aut.six p q s
  have h0 : A.e (old79.carrier 0)=host6 s a b := by
    change (Aut.six p q s).e (0,0)=_
    rw [host6_edge,hp,hq]
  have h1 : A.e (old79.carrier 1)=host6 s c t := by
    change (Aut.six p q s).e (1,1)=_
    rw [host6_edge,hp',hq']
  obtain ⟨M,hm,hM⟩ := P.two_marks6 old79 A h0 h1 (by decide) hi hj
  intro T H hs
  refine P.third_menu d _ M (bank false) (.inr 0) (.inr 1)
    (.inl ⟨hm,hM⟩) (bank_injective _) ?_ packet245 H hs
  intro i
  change P.D.branch ((Aut.six p q s).v (left i))∈_
  rw [host6_left];exact cover _

theorem mixed_row_marks (d : P.componentOf r ≠ .inl C)
    (cover : ∀j,seat P.D s j∈({x,y,z} : Finset V))
    (hi : (P.D.wire i).Interior (P.source r).val)
    (hj : (P.D.wire j).Interior (P.target r).val)
    (ij : i≠j) : P.Third C r x y z 2 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,t⟩ := j
  by_cases ac : a=c
  · subst c
    exact P.mixed_row_adjacent (a:=a) (b:=b) (t:=t) (u:=false) d cover hi hj
      (fun h => ij (Prod.ext rfl h))
  by_cases bt : b=t
  · subst t
    exact P.mixed_row_adjacent (a:=b) (b:=a) (t:=c) (u:=true) d cover hi hj ac
  cases s
  · exact P.mixed_row_disjoint d cover hi hj ac bt
  · exact P.mixed_row_disjoint d cover hi hj bt ac

theorem mixed_row (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire i).Interior (P.source r).val) (h : AllRow P.D F C s) :
    P.MixedGrant C r := by
  have card : (footLabels P.D F C).card ≤ 3 := by
    let L := (Finset.univ : Finset (Fin 3)).image (seat P.D s)
    have sub : footLabels P.D F C ⊆ L := by
      intro x hx
      obtain ⟨v,hv⟩ := h _ hx
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by decide))
  apply P.double_grant d card
  intro l z hz xz yz T U hU
  have cover : ∀j, seat P.D s j ∈ ({P.origin C,P.dest l.val,z} : Finset V) := by
    have eq : ({P.origin C,P.dest l.val,z} : Finset V)=footLabels P.D F C := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨foot_mem _,Finset.insert_subset_iff.mpr
          ⟨foot_mem _,Finset.singleton_subset_iff.mpr hz⟩⟩
      · have xy : P.origin C ≠ P.dest l.val := l.val.property.symm
        change P.origin C≠z at xz
        change P.dest l.val≠z at yz
        rw [Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz]
        exact card
    rw [eq]; exact all_row_full P.conn h
  rcases (on_iff_branch_or_mark _ _).mp (P.target r).property with ⟨c,hc⟩|⟨j,hj⟩
  · obtain ⟨a,b⟩ := i
    cases c with
    | inl c => exact P.mixed_row_node (u:=false) (a:=a) (b:=b) (c:=c) d cover hi hc U hU
    | inr c => exact P.mixed_row_node (u:=true) (a:=b) (b:=a) (c:=c) d cover hi hc U hU
  · have ne : i≠j := by
      intro eq;subst j
      exact (l.property.2 rfl).1 i (site_mark P.D _ hi) (site_mark P.D _ hj)
    exact P.mixed_row_marks d cover hi hj ne U hU

#print axioms mixed_row
end
end Kuratowski.OnePart.Plan
