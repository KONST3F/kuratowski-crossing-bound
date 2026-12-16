import Kuratowski.MixedSixMenus

/-! A mixed thread with a nodal target, in either colour and
with either a local or a nonlocal mark. -/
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

variable {a b c t : Fin 3} {u : Bool}

theorem mixed_row_node (d : P.componentOf r ≠ .inl C)
    (cover : ∀j,seat P.D s j∈({x,y,z} : Finset V))
    (hi : (P.D.wire (host6 u a b)).Interior (P.source r).val)
    (hc : seat P.D u c = (P.target r).val) : P.Third C r x y z 2 := by
  let q := Equiv.swap (0:Fin 3) b
  have hq : q 0=b := Equiv.swap_apply_left _ _
  have make (p : Perm3) (ha : p 0=a) :
      ∃ M : Marks ((Aut.six p q u).on P.D) old10,
        M.place (.inr 0)=(P.source r).val := by
    exact P.one_mark6 _ (by rw [host6_edge,ha,hq]) hi
  have cov (p : Perm3) (side : Bool)
      (hs : (if side then !u else u)=s) (j : Fin 3) :
      ((Aut.six p q u).on P.D).branch (bank side j)∈({x,y,z} : Finset V) := by
    rw [←hs] at cover
    cases side
    · change P.D.branch ((Aut.six p q u).v (left j))∈_
      rw [host6_left];exact cover _
    · change P.D.branch ((Aut.six p q u).v (right j))∈_
      rw [host6_right];exact cover _
  have hc' (p : Perm3) (j : Fin 3) (h : p j=c)
      (M : Marks ((Aut.six p q u).on P.D) old10) : M.place (.inl (left j))=(P.target r).val := by
    change P.D.branch ((Aut.six p q u).v (left j))=_
    rw [host6_left,h];exact hc
  intro T H hs
  by_cases ac : a=c
  · let p := Equiv.swap (0:Fin 3) a
    have hp : p 0=a := Equiv.swap_apply_left _ _
    obtain ⟨M,hm⟩ := make p hp
    have h := hc' p 0 (hp.trans ac) M
    by_cases su : u=s
    · exact P.third_menu d _ M (bank false) (.inl (left 0)) (.inr 0)
        (.inr ⟨h,hm⟩) (bank_injective _) (cov p false su) packet210 H hs
    have hu : (!u)=s := by cases s <;> cases u <;> first | rfl | contradiction
    exact P.third_menu d _ M (bank true) (.inl (left 0)) (.inr 0)
      (.inr ⟨h,hm⟩) (bank_injective _) (cov p true hu) packet217 H hs
  obtain ⟨p,hp,hp'⟩ := perm2 (by decide : 2≤3) a c ac
  obtain ⟨M,hm⟩ := make p hp
  have h := hc' p 1 hp' M
  by_cases su : u=s
  · exact P.third_menu d _ M (bank false) (.inl (left 1)) (.inr 0)
      (.inr ⟨h,hm⟩) (bank_injective _) (cov p false su) packet220 H hs
  have hu : (!u)=s := by cases s <;> cases u <;> first | rfl | contradiction
  exact P.third_menu d _ M (bank true) (.inl (left 1)) (.inr 0)
    (.inr ⟨h,hm⟩) (bank_injective _) (cov p true hu) packet230 H hs

theorem mixed_special (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire (host6 s a b)).Interior (P.source r).val)
    (hc : seat P.D s c = (P.target r).val) (hac : a≠c) (hbt : b≠t) :
    P.Third C r (seat P.D s c) (seat P.D (!s) b) (seat P.D (!s) t) 1 := by
  obtain ⟨p,hp,hp'⟩ := perm2 (by decide : 2≤3) a c hac
  obtain ⟨q,hq,hq'⟩ := perm2 (by decide : 2≤3) b t hbt
  change p 0=a at hp
  change p 1=c at hp'
  change q 0=b at hq
  change q 1=t at hq'
  let A := Aut.six p q s
  obtain ⟨M,hm⟩ := P.one_mark6 A (by rw [host6_edge,hp,hq]) hi
  have h : M.place (.inl (left 1))=(P.target r).val := by
    change P.D.branch ((Aut.six p q s).v (left 1))=_
    rw [host6_left,hp'];exact hc
  intro T H hs
  refine P.third_menu d A M special_contacts (.inl (left 1)) (.inr 0)
    (.inr ⟨h,hm⟩) special_inj ?_ packet228 H hs
  intro i
  fin_cases i
  · change P.D.branch ((Aut.six p q s).v (left 1))∈_
    rw [host6_left,hp'];exact Finset.mem_insert_self _ _
  · change P.D.branch ((Aut.six p q s).v (right 0))∈_
    rw [host6_right,hq];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · change P.D.branch ((Aut.six p q s).v (right 1))∈_
    rw [host6_right,hq'];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

#print axioms mixed_row_node
#print axioms mixed_special
end
end Kuratowski.OnePart.Plan
