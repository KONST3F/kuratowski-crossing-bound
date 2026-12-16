import Kuratowski.MixedMenus

/-! The exceptional three-node set of the complete base. Both
alternatives retain the physical tripod and the whole mixed link. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K5)

open Bank

def triangle5 (i : Kind.K5.Edge) (c : Fin 5) : Finset V :=
  {P.D.branch i.val.1,P.D.branch i.val.2,P.D.branch c}

private def five_choices :
    Menu old257 (together (one (.inl (2:Fin 5)) (.inr 0)) (three (fun i => .inl ((i.castLE (by decide : 3≤5)) : Fin 5)))) 2 := by
  have eq : three (K:=.K5) (m:=1)
      (fun i => .inl ((i.castLE (by decide : 3≤5)) : Fin 5)) = second413 := by
    unfold second413; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu413

variable {C : P.Com} {r : P.Thread} {i : Kind.K5.Edge} {c : Fin 5}
theorem triple5 (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire i).Interior (P.source r).val) (hc : P.D.branch c=(P.target r).val)
    (hn : ¬Five.inc i c) {x y z : V}
    (hs : P.triangle5 i c ⊆ ({x,y,z} : Finset V)) :
    P.Third C r x y z 2 := by
  obtain ⟨A,hA,hB⟩ := Five.norm_head i c hn
  have mark : ∀j : Fin 1, (P.D.wire (A.e (old257.carrier j))).Interior (P.source r).val := by
    intro j
    have hh : old257.carrier j=K5NativeCut.markP := by fin_cases j; rfl
    rwa [hh,hA]
  obtain ⟨M,hm⟩ := insert_marks A (fun _ => (P.source r).val)
    (X:=old257) (fun _ _ _ => Subsingleton.elim _ _) mark
  let s : Fin 3 → Fin 5 := fun i => i.castLE (by decide)
  intro T U hu
  refine P.third_menu (x:=x) (y:=y) (z:=z) d A M s (.inl (2:Fin 5)) (.inr 0)
    (.inr ⟨by change P.D.branch (A.v (2:Fin 5))=_
              rw [hB,hc],hm 0⟩) (fun _ _ h => Fin.ext (congrArg (Fin.val (n:=5)) h)) ?_ five_choices U hu
  intro t
  apply hs
  have e : Kind.K5.graph.Joins i (A.v (0:Fin 5)) (A.v (1:Fin 5)) := by
    rw [←hA];exact A.respects K5NativeCut.markP
  change (i.val.1,i.val.2)=(A.v (0:Fin 5),A.v (1:Fin 5)) ∨
    (i.val.1,i.val.2)=(A.v (1:Fin 5),A.v (0:Fin 5)) at e
  change P.D.branch (A.v (s t))∈_
  fin_cases t
  · change P.D.branch (A.v (0:Fin 5))∈_
    rcases e with e|e
    · rw [←show i.val.1=A.v (0:Fin 5) from congrArg Prod.fst e];simp [triangle5]
    · rw [←show i.val.2=A.v (0:Fin 5) from congrArg Prod.snd e];simp [triangle5]
  · change P.D.branch (A.v (1:Fin 5))∈_
    rcases e with e|e
    · rw [←show i.val.2=A.v (1:Fin 5) from congrArg Prod.snd e];simp [triangle5]
    · rw [←show i.val.1=A.v (1:Fin 5) from congrArg Prod.fst e];simp [triangle5]
  · change P.D.branch (A.v (2:Fin 5))∈_
    rw [hB];simp [triangle5]

theorem triple_grant5 (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire i).Interior (P.source r).val) (hc : P.D.branch c=(P.target r).val)
    (hn : ¬Five.inc i c) (hs : footLabels P.D F C ⊆ P.triangle5 i c) :
    P.MixedGrant C r := by
  have le : (P.triangle5 i c).card ≤ 3 := Finset.card_le_three
  have eq := Finset.eq_of_subset_of_card_le hs (le.trans (three_labels P.D F C P.conn))
  apply P.double_grant d ((Finset.card_le_card hs).trans le)
  intro j z hz xz yz
  apply P.triple5 d hi hc hn
  rw [←eq]
  apply Finset.subset_of_eq
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨foot_mem _,Finset.insert_subset_iff.mpr
      ⟨foot_mem _,Finset.singleton_subset_iff.mpr hz⟩⟩
  · have xy : (P.a C).label.val ≠ j.val.val.val.label.val := j.val.property.symm
    rw [Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz,eq]
    exact le

#print axioms triple_grant5
end
end Kuratowski.OnePart.Plan
