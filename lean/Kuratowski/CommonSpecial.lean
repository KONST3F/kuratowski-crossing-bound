import Kuratowski.MixedSixMenus
import Kuratowski.CommonFinite

/-! The common-mark exception in which the first two nodal arms
lie in one class, neither at the marked carrier. The support leg and
the true crossing leg may already have been chosen; only the full
three-arm trace enters the packet. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33)
open Bank
variable {C : P.Com} {r : P.Thread} {i j : Kind.K33.Edge} {b : Bool}
    {x y z : V}

def contact232 : Fin 3 → Address .K33 1 :=
  TripodAttach.leaves (.inl (right 1)) (.inl (right 2)) (.inr 0)

def packet232 :
    Menu old10 (together (one (.inl (left 1)) (.inr 0)) (three contact232)) 1 := by
  have eq : three contact232 = second232 := by
    unfold second232; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu232

private theorem restore (A : Aut .K33) (s : P.Thread)
    (h : (x=(P.source s).val ∧ y=(P.target s).val) ∨
      (x=(P.target s).val ∧ y=(P.source s).val)) :
    ∃ Q : G.Path x y,Q.edges=P.trace s ∧ Outside (A.on P.D) Q ∧
      ∀ v,Q.Interior v → P.resident (P.componentOf s) v := by
  obtain ⟨Q,hq,ho,hi⟩ := P.trace_resident s
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Q,hq,Pass.renamedOut ho A,hi⟩
  exact ⟨Q.reverse,Q.reverse_edges.trans hq,Pass.renamedOut (Pass.revOut ho) A,
    fun v h => hi v ((Q.reverse_interior v).mp h)⟩

theorem special6 (C : P.Com) (t x u v : On P.D) (s : P.Thread)
    (d : P.componentOf s ≠ .inl C)
    (hs : (P.source s=t ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=t))
    {R : Finset E} (U : Fork P.D x.val u.val t.val R) (hu : U.tree.trace ⊆ P.zone (.inl C))
    (h : Bool) (a b i j l : Fin 3) (he : (P.D.wire (host6 h a b)).Interior t.val)
    (hx : seat P.D h i=x.val) (hy : seat P.D h j=u.val)
    (hv : seat P.D (!h) l=v.val) (sp : i≠j ∧ i≠a ∧ j≠a ∧ l≠b) :
    Payout P.D (U.tree.trace ∪ P.trace s) 1 := by
  obtain ⟨p,hp,hp'⟩ := perm2 (by decide : 2≤3) b l sp.2.2.2.symm
  obtain ⟨q,hq,hq'⟩ := perm2 (by decide : 2≤3) a i sp.2.1.symm
  change p 0=b at hp
  change p 1=l at hp'
  change q 0=a at hq
  change q 1=i at hq'
  have hq'' : q 2=j := by
    rcases three_cases q j with h|h|h
    · exact (sp.2.2.1 (h.trans hq)).elim
    · exact (sp.1 (hq'.symm.trans h.symm)).elim
    · exact h.symm
  let A := Aut.six p q (!h)
  have old : A.e (0,0)=host6 h a b := by
    rw [host6_edge,hp,hq]
    cases h <;> rfl
  have mark : ∀j : Fin 1, (P.D.wire (A.e (old10.carrier j))).Interior t.val := by
    intro j
    have hh : old10.carrier j=(0,0) := by fin_cases j; rfl
    rwa [hh,old]
  obtain ⟨M,hm⟩ := insert_marks A (fun _ => t.val)
    (X:=old10) (fun _ _ _ => Subsingleton.elim _ _) mark
  have hv' : M.place (.inl (left 1))=v.val := by
    change P.D.branch ((Aut.six p q (!h)).v (left 1))=_
    rw [host6_left,hp'];exact hv
  have hu' : M.place ∘ contact232 = TripodAttach.leaves x.val u.val t.val := by
    funext k
    fin_cases k
    · change P.D.branch ((Aut.six p q (!h)).v (right 1))=x.val
      rw [host6_right,hq',Bool.not_not];exact hx
    · change P.D.branch ((Aut.six p q (!h)).v (right 2))=u.val
      rw [host6_right,hq'',Bool.not_not];exact hy
    · exact hm 0
  have hpath : (M.place (.inl (left 1))=(P.source s).val ∧ M.place (.inr 0)=(P.target s).val) ∨
      (M.place (.inl (left 1))=(P.target s).val ∧ M.place (.inr 0)=(P.source s).val) := by
    rw [hv',hm]
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  have hh : Trip (A.on P.D) U.tree.trace (M.place ∘ contact232) := by
    rw [hu'];exact (Trip.from_fork U).rename A
  obtain ⟨o,T,ho,ho'⟩ := hh
  obtain ⟨Q,hq1,hq2,hq3⟩ := P.restore A s hpath
  have sub : Q.edges ⊆ P.zone (P.componentOf s) := hq1.symm ▸ P.trace_zone s
  have sub' : T.trace ⊆ P.zone (.inl C) := ho'.symm ▸ hu
  rw [←ho',←hq1]
  exact (Home.path_tripod (Q:=P) (M':=M) (s:=contact232) (a:=.inl (left 1)) (b:=.inr 0) d
    (A.edges P.D) (Trip.old_in P.D A) hq2 sub hq3 ho sub' packet232).flip

end
end Kuratowski.OnePart.Plan

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem common_special (C : P.Com) (t x u v : On P.D) (s : P.Thread)
    (d : P.componentOf s ≠ .inl C)
    (hs : (P.source s=t ∧ P.target s=v) ∨ (P.source s=v ∧ P.target s=t))
    {R : Finset E} (U : Fork P.D x.val u.val t.val R) (hu : U.tree.trace ⊆ P.zone (.inl C))
    (e : k.Edge) (he : site P.D t=.inr e)
    (sp : Pass.Common.special e (site P.D x) (site P.D u) (site P.D v)) :
    Payout P.D (U.tree.trace ∪ P.trace s) 1 := by
  cases k
  · exact False.elim sp
  have ht := lives P.D t
  have hx := lives P.D x
  have hy := lives P.D u
  have hv := lives P.D v
  rw [he] at ht
  cases ex : site P.D x with
  | inr _ => rw [ex] at sp; exact False.elim sp
  | inl a =>
    rw [ex] at hx sp
    cases ey : site P.D u with
    | inr _ => rw [ey] at sp; cases a <;> exact False.elim sp
    | inl b =>
      rw [ey] at hy sp
      cases ev : site P.D v with
      | inr _ => rw [ev] at sp; cases a <;> cases b <;> exact False.elim sp
      | inl c =>
        rw [ev] at hv sp
        rcases a with a'|a' <;> rcases b with b'|b' <;> rcases c with c'|c' <;>
          first | exact False.elim sp
                | exact P.special6 C t x u v s d hs U hu false e.1 e.2 a' b' c' ht hx hy hv sp
                | exact P.special6 C t x u v s d hs U hu true e.2 e.1 a' b' c' ht hx hy hv sp

#print axioms common_special
end
end Kuratowski.OnePart.Plan
