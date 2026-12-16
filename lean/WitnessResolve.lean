import WitnessAssign
import WitnessEligible

/-! Pairing and reorienting genuine exterior paths while retaining their
entire exterior edge union. No order on their two exterior parts is used. -/
namespace Kuratowski.OnePart.Pass
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind}
variable {X : Subdivision k.graph G} {p : Fin 4 → V} {L : Finset E}

def Duo (X : Subdivision k.graph G) (p : Fin 4 → V) (L : Finset E) : Prop :=
  ∃ (A : G.Path (p 0) (p 1)) (B : G.Path (p 2) (p 3)),
    Outside X A ∧ Outside X B ∧ Disjoint A.edges B.edges ∧
    (∀ z, A.Interior z → ¬ B.Interior z) ∧ A.edges ∪ B.edges = L

theorem revOut {s t : V} {A : G.Path s t} (h : Outside X A) : Outside X A.reverse := by
  refine ⟨by rw [A.reverse_edges]; exact h.1,?_⟩
  intro z hz
  exact h.2 z ((A.reverse_interior z).mp hz)

theorem Duo.exchange (h : Duo X p L) : Duo X (p ∘ Pass.exchange) L := by
  obtain ⟨A,B,a,b,c,d,e⟩ := h
  exact ⟨B,A,b,a,c.symm,fun z hz h' => d z h' hz,(Finset.union_comm _ _).trans e⟩

theorem Duo.reverseA (h : Duo X p L) : Duo X (p ∘ Pass.reverseA) L := by
  obtain ⟨A,B,a,b,c,d,e⟩ := h
  refine ⟨A.reverse,B,revOut a,b,?_,fun z hz => d z ((A.reverse_interior z).mp hz),?_⟩
  · rw [A.reverse_edges]; exact c
  · rw [A.reverse_edges]; exact e

theorem Duo.reverseB (h : Duo X p L) : Duo X (p ∘ Pass.reverseB) L := by
  obtain ⟨A,B,a,b,c,d,e⟩ := h
  refine ⟨A,B.reverse,a,revOut b,?_,fun z hz hx => d z hz ((B.reverse_interior z).mp hx),?_⟩
  · rw [B.reverse_edges]; exact c
  · rw [B.reverse_edges]; exact e

theorem Duo.flip (h : Duo X p L) (n : ℕ) : Duo X (p ∘ Pass.flip n) L := by
  have a : Duo X (p ∘ (if n/4%2=1 then Pass.exchange else id)) L := by
    split
    · exact h.exchange
    · exact h
  have b : Duo X ((p ∘ (if n/4%2=1 then Pass.exchange else id)) ∘
      (if n/2%2=1 then Pass.reverseA else id)) L := by
    by_cases q : n/2%2=1
    · rw [ite_eq_left q]; exact a.reverseA
    · rw [ite_eq_right q]; exact a
  unfold Pass.flip
  by_cases q : n%2=1
  · rw [ite_eq_left q]; exact b.reverseB
  · rw [ite_eq_right q]; exact b

theorem renamedOut {s t : V} {A : G.Path s t} (h : Outside X A) (C : Aut k) :
    Outside (C.on X) A := by
  refine ⟨by rw [C.edges]; exact h.1,?_⟩
  intro z hz j i hi
  obtain ⟨m,hm⟩ := (C.vertex X j z).mp ⟨i,hi⟩
  exact h.2 z hz _ m hm

theorem Duo.renamed (h : Duo X p L) (C : Aut k) : Duo (C.on X) p L := by
  obtain ⟨A,B,a,b,c,d,e⟩ := h
  exact ⟨A,B,renamedOut a C,renamedOut b C,c,d,e⟩

theorem Row.native (R : Row k) (M : Marks X R.C)
    (h : Duo X (M.place ∘ R.ports) L) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = L := by
  obtain ⟨A,B,a,b,c,d,e⟩ := h
  let L₁ : Placement M (one (R.ports 0) (R.ports 1)) :=
    Placement.single A a.fresh a.1
  let L₂ : Placement M (one (R.ports 2) (R.ports 3)) :=
    Placement.single B b.fresh b.1
  have h₁ : L₁.trace = A.edges := Placement.single_trace A a.fresh a.1
  have h₂ : L₂.trace = B.edges := Placement.single_trace B b.fresh b.1
  have apart : L₁.Apart L₂ := by
    exact ⟨fun i => Fin.elim0 i,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ => d,by rw [h₁,h₂]; exact c⟩
  obtain ⟨f,_,hf⟩ := L₁.native_pair L₂ apart R.menu
  refine ⟨f 0,(hf 0).1,?_⟩
  rw [(hf 0).2,h₁,h₂]; exact e

theorem Row.lift [LinearOrder V] (R : Row k) (A : Aut k)
    (X : Subdivision k.graph G) (ord : Arrange.Ordered X)
    (p : Fin 4 → On X) (cmp : Compare) (agree : Agree X p cmp)
    (valid : R.aligned A (fun i => site X (p i)) cmp)
    (h : Duo X (fun i => (p i).val) L) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = L := by
  obtain ⟨M,hm⟩ := R.assign A X ord p cmp agree valid
  have hp : M.place ∘ R.ports = fun i => (p i).val := funext hm
  have hh := R.native (L:=L) M (by rw [hp]; exact h.renamed A)
  rw [A.edges] at hh
  exact hh

theorem satisfy [LinearOrder V] (X : Subdivision k.graph G) (ord : Arrange.Ordered X)
    (p : Fin 4 → On X) (cmp : Compare) (agree : Agree X p cmp)
    (ok : eligible (site X (p 0)) (site X (p 1)) (site X (p 2)) (site X (p 3)) cmp = true)
    (h : Duo X (fun i => (p i).val) L) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = L := by
  let s := fun i => site X (p i)
  let n := guess (s 0) (s 1) (s 2) (s 3) cmp
  let f := flip n
  let R := offer k (n / 1024)
  let A := relabel k (n / 8 % 128)
  let cmp' := fun i j => cmp (f i) (f j)
  have hc : R.aligned A (four (s 0) (s 1) (s 2) (s 3) ∘ f) cmp' :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have hs : four (s 0) (s 1) (s 2) (s 3) = s := by
    funext j
    fin_cases j <;> rfl
  rw [hs] at hc
  exact R.lift A X ord (p ∘ f) cmp' (fun i j => agree (f i) (f j)) hc (h.flip n)

theorem resolve_with [LinearOrder V] (X:Subdivision k.graph G) (ord:Arrange.Ordered X)
    (a b c d : On X) (A:G.Path a.val b.val) (B:G.Path c.val d.val)
    (ho:Outside X A) (ho':Outside X B) (hd:Disjoint A.edges B.edges)
    (hi:∀ z,A.Interior z→¬ B.Interior z) (cmp : Compare)
    (ok:eligible (site X a) (site X b) (site X c) (site X d) cmp = true)
    (agree : ∀ i j e, site X (four a b c d i) = .inr e → site X (four a b c d j) = .inr e →
       cmp i j = compare (four a b c d i).val (four a b c d j).val) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = A.edges ∪ B.edges :=
  satisfy X ord (four a b c d) cmp agree ok ⟨A,B,ho,ho',hd,hi,rfl⟩

theorem resolve [LinearOrder V] (X:Subdivision k.graph G) (ord:Arrange.Ordered X)
    (a b c d : On X) (A:G.Path a.val b.val) (B:G.Path c.val d.val)
    (ho:Outside X A) (ho':Outside X B) (hd:Disjoint A.edges B.edges)
    (hi:∀ z,A.Interior z→¬ B.Interior z)
    (ok:eligible (site X a) (site X b) (site X c) (site X d)
       (fun i j => compare (four a b c d i).val (four a b c d j).val) = true) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = A.edges ∪ B.edges :=
  resolve_with X ord a b c d A B ho ho' hd hi _ ok (fun _ _ _ _ _ => rfl)

end
end Kuratowski.OnePart.Pass

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def labels (r s : P.Thread) := Pass.four (P.source r) (P.target r) (P.source s) (P.target s)

def eligible (r s : P.Thread) : Prop :=
  Pass.eligible (P.fromSite r) (P.toSite r) (P.fromSite s) (P.toSite s)
    (fun i j => compare (P.labels r s i).val (P.labels r s j).val) = true

theorem two_part (r s : P.Thread) (d : P.componentOf r ≠ P.componentOf s)
    (h : P.eligible r s) :
    ∃ S, IsKuratowski G S ∧ S \ P.D.edges = P.trace r ∪ P.trace s := by
  obtain ⟨A,B,ha,hb,ho,ho',hd,hi⟩ := P.separate r s d
  rw [← ha,← hb]
  exact Pass.resolve P.D P.ord _ _ _ _ A B ho ho' hd hi h

end
end Kuratowski.OnePart.Plan
