import Kuratowski.NodalWide
import WitnessBankMixed
import WitnessBankTripod

/-! A tripod witness is indexed by its trace and the physical
positions of its leaves. Permuting leaves and renaming the base do
not change that trace. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
  FiniteWitness Bank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E}

def Trip (D : Subdivision Kind.K33.graph G) (U : Finset E) (x : Fin 3 → V) : Prop :=
  ∃ (o : V) (T : Tripod G x o), K33Tripod.Exterior.BetweenCore D T ∧ T.trace=U

namespace Trip
variable {D : Subdivision Kind.K33.graph G} {U : Finset E} {x y : Fin 3 → V}

theorem reindex (h : Trip D U x) (p : Perm3) : Trip D U (x ∘ p) := by
  obtain ⟨o,T,ht,rfl⟩ := h
  let A : Tripod G (x ∘ p) o := {
    arm i := T.arm (p i)
    onlyCenter i j h := T.onlyCenter _ _ (fun e => h (p.injective e))
    separated i j h := T.separated _ _ (fun e => h (p.injective e)) }
  have he : A.trace=T.trace := by
    ext e
    rw [A.mem_trace,T.mem_trace]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨p i,hi⟩
    · rintro ⟨i,hi⟩; obtain ⟨j,rfl⟩ := p.surjective i; exact ⟨j,hi⟩
  exact ⟨o,A,⟨he.symm ▸ ht.1,fun i => ht.2 (p i)⟩,he⟩

theorem rename (h : Trip D U x) (A : Aut .K33) : Trip (A.on D) U x := by
  obtain ⟨o,T,ht,rfl⟩ := h
  refine ⟨o,T,⟨by rw [A.edges]; exact ht.1,?_⟩,rfl⟩
  intro i j hj k t he
  obtain ⟨r,hr⟩ := (A.vertex D k _).mp ⟨t,he⟩
  exact ht.2 i j hj _ r hr

theorem permute (h : Trip D U x) (p : Perm3) (he : ∀ i,x (p i)=y i) : Trip D U y := by
  have he' : x ∘ p=y := funext he
  rw [← he']
  exact h.reindex p

theorem row (h : Trip D U x) {s : Bool} (p : Perm3) (he : ∀ i,x i=seat D s (p i)) :
    Trip D U (seat D s) :=
  h.permute p.symm (fun i => (he _).trans (congrArg _ (p.apply_symm_apply i)))

theorem from_fork {u v w : V} {R : Finset E} (T : Fork D u v w R) :
    Trip D T.tree.trace (TripodAttach.leaves u v w) := ⟨T.center,T.tree,T.out,rfl⟩

theorem old_in (D : Subdivision Kind.K33.graph G) (A : Aut .K33)
    (x : V) (h : OnCore D x) : OnCore (A.on D) x := by
  obtain ⟨j,t,ht⟩ := h
  obtain ⟨i,rfl⟩ := A.e.surjective j
  exact ⟨i,(A.vertex D _ _).mpr ⟨t,ht⟩⟩

theorem outside_aut {u v : V} {Q : G.Path u v} (h : Outside D Q)
    (A : Aut .K33) : Outside (A.on D) Q := by
  refine ⟨by rw [A.edges]; exact h.1,?_⟩
  intro x hx k t he
  obtain ⟨r,hr⟩ := (A.vertex D k _).mp ⟨t,he⟩
  exact h.2 x hx _ r hr

def marks (D : Subdivision Kind.K33.graph G) : Marks D old4 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def L (i : Fin 3) : Address .K33 0 := .inl (.inl i)
def R (i : Fin 3) : Address .K33 0 := .inl (.inr i)
def LLR := TripodAttach.leaves (L 0) (L 1) (R 0)
def LRR := TripodAttach.leaves (L 0) (R 0) (R 1)

theorem left_menu : three L = first249 := by
  unfold first249; congr 1; funext i; fin_cases i <;> rfl
theorem right_menu : three R = second250 := by
  unfold second250; congr 1; funext i; fin_cases i <;> rfl
theorem llr_menu : three LLR = first253 := by
  unfold first253; congr 1; funext i; fin_cases i <;> rfl
theorem lrr_menu : three LRR = second253 := by
  unfold second253; congr 1; funext i; fin_cases i <;> rfl

theorem left_at (D : Subdivision Kind.K33.graph G) (p q : Perm3) (s : Bool) (i : Fin 3) :
    (marks ((Aut.six p q s).on D)).place (L i)=seat D s (p i) := by cases s <;> rfl

theorem right_at (D : Subdivision Kind.K33.graph G) (p q : Perm3) (s : Bool) (i : Fin 3) :
    (marks ((Aut.six p q s).on D)).place (R i)=seat D (!s) (q i) := by cases s <;> rfl

variable [Fintype V] [LinearOrder V] {P : Plan G F .K33} {C N : P.Com} {n : ℕ}

theorem two (d : C≠N) (A : Aut .K33) {l r : Fin 3→Address .K33 0}
    {B : Finset E}
    (ht : Trip P.D U ((marks (A.on P.D)).place ∘ l)) (hs : U ⊆ P.zone (.inl C))
    (hu : Trip P.D B ((marks (A.on P.D)).place ∘ r)) (hv : B ⊆ P.zone (.inl N))
    (W : Menu old4 (together (three l) (three r)) n) :
    Payout P.D (U ∪ B) n := by
  obtain ⟨o,T,ho,rfl⟩ := ht.rename A
  obtain ⟨o',T',ho',rfl⟩ := hu.rename A
  exact Plan.Home.tripods (M':=marks (A.on P.D)) (s:=l) (s':=r) d (A.edges P.D) (old_in P.D A)
    ho hs ho' hv W

theorem with_path (d : C≠N) (A : Aut .K33) {l : Fin 3→Address .K33 0}
    {B : Finset E} {a b : Address .K33 0}
    (ht : Link P.D ((marks (A.on P.D)).place a) ((marks (A.on P.D)).place b) U)
    (hs : U ⊆ P.zone (.inl C))
    (hu : Trip P.D B ((marks (A.on P.D)).place ∘ l)) (hv : B ⊆ P.zone (.inl N))
    (W : Menu old4 (together (one a b) (three l)) n) :
    Payout P.D (U ∪ B) n := by
  obtain ⟨Q,rfl,hq⟩ := ht
  obtain ⟨o,T,ho,rfl⟩ := hu.rename A
  exact Plan.Home.path_tripod (Q:=P) (M':=marks (A.on P.D)) (s:=l) (a:=a) (b:=b)
    (p:=.inl C) (fun h => d (Sum.inl.inj h)) (A.edges P.D) (old_in P.D A)
    (outside_aut hq A) hs (fun _ hz => outside_inside hq hs hz) ho hv W

#print axioms two
#print axioms with_path
end Trip
end
end Kuratowski.OnePart
