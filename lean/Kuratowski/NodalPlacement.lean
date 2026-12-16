import Kuratowski.NodalPurse
import WitnessNodal
import WitnessArms

/-! Interpretation of two-part packet menus inside different physical
components, also after permuting the names of the old nodes. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
  FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] {P : Plan G F k}
    {m l c d t r n : ℕ} {D : Subdivision k.graph G}
    {X : Cut k m l} {M : Marks D X}
    {L : Exterior k m c t} {R : Exterior k m d r}

structure Home (P : Plan G F k) (p : P.Part) (A : Placement M L) : Prop where
  trace : A.trace ⊆ P.zone p
  centers : ∀ i, P.resident p (A.center i)
  interior : ∀ i x,(A.wire i).Interior x → P.resident p x

theorem Home.apart {p q : P.Part} {A : Placement M L} {B : Placement M R}
    (h : Home P p A) (g : Home P q B) (hd : p≠q) : A.Apart B where
  centers i j e := P.resident_apart hd (h.centers i) (e.symm ▸ g.centers j)
  left i j hi := P.resident_apart hd (h.interior i _ hi) (g.centers j)
  right i j hi := P.resident_apart hd (h.centers i) (g.interior j _ hi)
  interiors i j x hi hj := P.resident_apart hd (h.interior i x hi) (g.interior j x hj)
  edges := Disjoint.mono h.trace g.trace (P.apart hd)

theorem Home.single {p : P.Part} {a b : Address k m} {A : G.Path (M.place a) (M.place b)}
    (ho : Outside D A) (hs : A.edges ⊆ P.zone p)
    (hi : ∀x,A.Interior x → P.resident p x) :
    Home P p (Placement.single (M:=M) (a:=a) (b:=b) A ho.fresh ho.1) where
  trace := by rw [Placement.single_trace]; exact hs
  centers := fun i => Fin.elim0 i
  interior := fun _ => hi

variable {Q : Plan G F .K33} {D' : Subdivision Kind.K33.graph G}
    {X' : Cut .K33 m l} {M' : Marks D' X'} {s : Fin 3 → Address .K33 m}
    {o : V} {T : Tripod G (M'.place ∘ s) o} {C : Q.Com}

theorem Home.triple (ht : K33Tripod.Exterior.BetweenCore D' T)
    (hs : T.trace ⊆ Q.zone (.inl C)) (h : ∀x, OnCore Q.D x → OnCore D' x) :
    Home Q (.inl C) (Placement.triple33 (M':=M') (leaf:=s) T ht) := by
  have move (i : Fin 3) (j : Fin ((T.arm i).length+1)) (hj : j≠0) :
       Q.resident (.inl C) ((T.arm i).vertex j) := by
    refine outside_contact _ (Finset.Subset.trans (T.arm_in_trace i) hs) hj ?_
    intro hc
    obtain ⟨e,u,he⟩ := h _ hc
    exact ht.2 i j hj e u he
  refine ⟨hs,?_,?_⟩
  · intro _
    have hl := move 0 (Fin.last _) (fun e => (Nat.ne_of_gt (T.arm 0).positive) (congrArg Fin.val e))
    rw [(T.arm 0).last] at hl
    exact hl
  · rintro i x ⟨j,hj,_,rfl⟩
    exact move i j hj

theorem Home.path_tripod {p : Q.Part} (hd : p ≠ .inl C)
    (he : D'.edges = Q.D.edges) (h : ∀x,OnCore Q.D x → OnCore D' x)
    {a b : Address .K33 m} {A : G.Path (M'.place a) (M'.place b)}
    (ho : Outside D' A) (hs : A.edges ⊆ Q.zone p)
    (hi : ∀x,A.Interior x → Q.resident p x)
    (ht : K33Tripod.Exterior.BetweenCore D' T) (hu : T.trace ⊆ Q.zone (.inl C))
    (W : Menu X' (together (one a b) (three s)) n) :
    Payout Q.D (A.edges ∪ T.trace) n := by
  have hl := Home.single (M:=M') (a:=a) (b:=b) ho hs hi
  have hr := Home.triple (M':=M') (s:=s) ht hu h
  have hp := Placement.native_pair _ _ (hl.apart hr hd) W
  rw [Placement.single_trace,Placement.triple33_trace,he] at hp
  exact hp

theorem Home.tripods {N : Q.Com} (hd : C ≠ N)
    (he : D'.edges = Q.D.edges) (h : ∀x,OnCore Q.D x → OnCore D' x)
    {s' : Fin 3 → Address .K33 m} {o' : V} {U : Tripod G (M'.place ∘ s') o'}
    (ht : K33Tripod.Exterior.BetweenCore D' T) (hs : T.trace ⊆ Q.zone (.inl C))
    (hu : K33Tripod.Exterior.BetweenCore D' U) (hv : U.trace ⊆ Q.zone (.inl N))
    (W : Menu X' (together (three s) (three s')) n) :
    Payout Q.D (T.trace ∪ U.trace) n := by
  have hl := Home.triple (M':=M') (s:=s) ht hs h
  have hr := Home.triple (M':=M') (s:=s') hu hv h
  have hp := Placement.native_pair _ _ (hl.apart hr (fun e => hd (Sum.inl.inj e))) W
  rw [Placement.triple33_trace,Placement.triple33_trace,he] at hp
  exact hp

#print axioms Home.path_tripod
#print axioms Home.tripods
end
end Kuratowski.OnePart.Plan
