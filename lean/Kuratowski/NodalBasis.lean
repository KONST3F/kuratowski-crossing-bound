import Kuratowski.NodalPlacement

/-! A connected family of allowed pairs accepts each outgoing edge in
a distinct path. The second allowed family may depend on the first
choice: only its carrier must avoid the first carrier. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

def Via (D : Subdivision k.graph G) (i : k.Edge) (x y : V) : Prop :=
  (D.branch (k.graph.ends i).1=x ∧ D.branch (k.graph.ends i).2=y) ∨
  (D.branch (k.graph.ends i).2=x ∧ D.branch (k.graph.ends i).1=y)

theorem Via.symm {D : Subdivision k.graph G} {i : k.Edge} {x y : V}
    (h : Via D i x y) : Via D i y x :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

abbrev Over (D : Subdivision k.graph G) (i : k.Edge) (T : Finset E) :=
  Link D (D.branch (k.graph.ends i).1) (D.branch (k.graph.ends i).2) T

theorem over_via {D : Subdivision k.graph G} {i : k.Edge} {x y : V} {T : Finset E}
    (h : Via D i x y) (l : Link D y x T) : Over D i T := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l.symm
  · exact l

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
    {C N : P.Com}

structure Basis (C : P.Com) (keep : k.Edge → Prop) where
  row : P.Out C ↪ Finset E
  label : P.Out C → k.Edge
  eligible : ∀ l, keep (label l)
  link : ∀ l, Over P.D (label l) (row l)
  zone : ∀ l, row l ⊆ P.zone (.inl C)
  contains : ∀ l, l.val.val.edge.val ∈ row l

theorem basis_of_reach (C : P.Com) (keep : k.Edge → Prop)
    (R : V → V → Prop)
    (hr : Reach (footLabels P.D F C) (P.a C).label.val R)
    (ok : ∀ x∈footLabels P.D F C,∀y∈footLabels P.D F C,x≠y → R x y →
        ∃ i, keep i ∧ Via P.D i x y) : Nonempty (P.Basis C keep) := by
  obtain ⟨t,ht⟩ := rooted_bank (P.tree C) (chord P.D) (a:=P.a C) hr
  have lift (l : P.Out C) : ∃ i, keep i ∧ Over P.D i (t l) := by
    obtain ⟨_,_,b,hb,hL,_⟩ := ht l
    obtain ⟨i,hi,h⟩ := ok _ (foot_mem l.val.val) _ (foot_mem b) hL.ne.symm hb
    exact ⟨i,hi,over_via h hL⟩
  choose i hi hl using lift
  exact ⟨t,i,hi,hl,fun l => (ht l).2.1,fun l => (ht l).1⟩

theorem pair_paths (d : C≠N) {i j : k.Edge} (hne : i≠j) {A B : Finset E}
    (l : Over P.D i A) (r : Over P.D j B)
    (hl : A ⊆ P.zone (.inl C)) (hr : B ⊆ P.zone (.inl N)) :
    Payout P.D (A∪B) 1 := by
  obtain ⟨x,rfl,hx⟩ := l
  obtain ⟨y,rfl,hy⟩ := r
  have hd : (Sum.inl C : P.Part) ≠ .inl N := fun h => d (Sum.inl.inj h)
  apply Payout.one
  exact nodal_pair P.D i j hne x y hx hy (Disjoint.mono hl hr (P.apart hd))
    (fun z hz hw => P.resident_apart hd (outside_inside hx hl hz) (outside_inside hy hr hw))

theorem basis_grant (d : C≠N) (A : P.Basis C (fun _ => True))
    (av : ∀ i, Nonempty (P.Basis N (fun j => i≠j))) : P.CrossGrant C N := by
  let B i := Classical.choice (av i)
  apply P.grant_by C N d (fun z => A.row z.val.1)
    (fun z => (B (A.label z.val.1)).row z.val.2) (fun _ => (0 : Fin 1))
    (fun z => A.zone _) (fun z => (B _).zone _) (fun z => A.contains _) (fun z => (B _).contains _)
  · intro z
    exact P.pair_paths d ((B _).eligible _) (A.link _) ((B _).link _) (A.zone _) ((B _).zone _)
  · rintro ⟨⟨l,r⟩,_⟩ ⟨⟨l',r'⟩,_⟩ hi hj _
    have hl : l=l' := A.row.injective hi
    subst l'
    have hr : r=r' := (B (A.label l)).row.injective hj
    exact Subtype.ext (Prod.ext rfl hr)

#print axioms basis_grant
end Plan
end
end Kuratowski.OnePart
