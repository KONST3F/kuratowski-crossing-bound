import Kuratowski.NodalGrant
import Kuratowski.NodalParent
import Kuratowski.TripodPayment

/-! Exterior traces identify the two pieces separately. A fixed
canonical choice of supports for each exterior trace lets us use its
variant number as one extra finite label, without imposing any
orientation convention on the physical tree. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

def Payout (D : Subdivision k.graph G) (T : Finset E) (n : ℕ) :=
  ∃ f : Fin n → Finset E, Function.Injective f ∧
    ∀ i, IsKuratowski G (f i) ∧ f i \ D.edges = T

namespace Payout
variable {D : Subdivision k.graph G} {T U : Finset E} {n : ℕ}

theorem one (h : ∃ S, IsKuratowski G S ∧ S \ D.edges=T) : Payout D T 1 := by
  obtain ⟨S,h⟩ := h
  exact ⟨fun _ => S,fun _ _ _ => Subsingleton.elim _ _,fun _ => h⟩

def take (p : Payout D T n) (i : Fin n) : Finset E := p.choose i

theorem data (p : Payout D T n) (i : Fin n) :
    IsKuratowski G (p.take i) ∧ p.take i \ D.edges=T := p.choose_spec.2 i

theorem distinguish (p : Payout D T n) (q : Payout D U n) {i j : Fin n}
    (eq : p.take i=q.take j) : T=U ∧ i=j := by
  have he := (p.data i).2
  rw [eq,(q.data j).2] at he
  subst U
  exact ⟨rfl,p.choose_spec.1 eq⟩

theorem flip (p : Payout D (T∪U) n) : Payout D (U∪T) n := by rwa [Finset.union_comm]
end Payout

theorem outside_contact [Fintype V] {D : Subdivision k.graph G} {C : Component D F}
    {chord : E → Prop} {x y : V} (A : G.Path x y)
    (hs : A.edges ⊆ pieceEdges D F chord (.outside C)) {i : Fin (A.length+1)}
    (hi : i≠0) (hn : ¬ OnCore D (A.vertex i)) : BelongsTo D F C (A.vertex i) := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hm := physical_endpoints_omega D F chord C (hs ((A.mem_edges _).mpr ⟨j,rfl⟩))
  have ih : InOmega D F C (A.vertex j.succ) := by
    rcases (A.adjacent j).incident_right with h|h
    · exact h ▸ hm.1
    · exact h ▸ hm.2
  apply ih.resolve_right
  intro hh
  obtain ⟨f,he⟩ := (mem_footLabels D F C _).mp hh
  exact hn (he ▸ f.label.property)

theorem outside_inside [Fintype V] {D : Subdivision k.graph G} {C : Component D F}
    {chord : E → Prop} {x y : V} {A : G.Path x y}
    (ho : Outside D A) (hs : A.edges ⊆ pieceEdges D F chord (.outside C))
    {z : V} (hz : A.Interior z) : BelongsTo D F C z := by
  obtain ⟨i,hi,_,he⟩ := hz
  subst z
  apply outside_contact A hs hi
  rintro ⟨j,t,ht⟩
  exact ho.2 _ (by exact ⟨i,hi,by assumption,rfl⟩) j t ht

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
    {C N : P.Com}

theorem resplit (d : C≠N) {A B A' B' : Finset E}
    (hl : A ⊆ P.zone (.inl C)) (hr : B ⊆ P.zone (.inl N))
    (hl' : A' ⊆ P.zone (.inl C)) (hr' : B' ⊆ P.zone (.inl N))
    (eq : A ∪ B = A' ∪ B') : A=A' ∧ B=B' := by
  have hd := P.apart (i:=.inl C) (j:=.inl N) (fun h => d (Sum.inl.inj h))
  have h {L R T W : Finset E} (dis : Disjoint L R)
      (ls : T ⊆ L) (rs : W ⊆ R) : (T ∪ W) ∩ L = T := by
    ext e
    rw [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right (fun g => Finset.disjoint_left.mp dis h.2 (rs g)),
      fun h => ⟨.inl h,ls h⟩⟩
  constructor
  · rw [← h hd hl hr,eq,h hd hl' hr']
  · rw [← h hd.symm hr hl,Finset.union_comm,eq,Finset.union_comm,h hd.symm hr' hl']

theorem grant_by (C N : P.Com) (d : C≠N)
    (L R : P.Clash C N → Finset E) {n : ℕ} (u : P.Clash C N → Fin n)
    (hl : ∀z, L z ⊆ P.zone (.inl C)) (hr : ∀z, R z ⊆ P.zone (.inl N))
    (hc : ∀z, z.val.1.val.val.edge.val ∈ L z) (hn : ∀z, z.val.2.val.val.edge.val ∈ R z)
    (pay : ∀z, Payout P.D (L z ∪ R z) n)
    (recover : ∀z z',L z=L z' → R z=R z' → u z=u z' → z=z') : P.CrossGrant C N := by
  let f := fun z => (pay z).take (u z)
  have hi : Function.Injective f := by
    intro z z' eq
    obtain ⟨hh,hcode⟩ := (pay z).distinguish (pay z') eq
    obtain ⟨h₁,h₂⟩ := P.resplit d (hl z) (hr z) (hl z') (hr z') hh
    exact recover _ _ h₁ h₂ hcode
  refine ⟨⟨f,hi⟩,fun z => ?_⟩
  obtain ⟨hk,he⟩ := (pay z).data (u z)
  have sub : L z ∪ R z ⊆ f z := by rw [←he]; exact Finset.sdiff_subset
  exact ⟨hk,he ▸ Finset.union_subset_union (hl z) (hr z),
    sub (Finset.mem_union_left _ (hc z)),sub (Finset.mem_union_right _ (hn z))⟩

#print axioms grant_by
end Plan
end
end Kuratowski.OnePart
