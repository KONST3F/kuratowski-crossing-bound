import Kuratowski.MixedFork
import WitnessResolve
import WitnessBankTripod
import WitnessBankMixed

/-! Used menus consist of a physical path and a full nodal tripod.
Changing the order of the three leaves, the names of the old nodes
or the direction of the path leaves both physical footprints fixed. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

variable {C : P.Com} {r : P.Thread} {n m l : ℕ} {x y z : V}
    {X : Cut k m l} {D : Subdivision k.graph G} {leaf : Fin 3 → V} {o : V}

omit [Fintype V] [LinearOrder V] in
theorem insert_marks (A : Aut k) (v : Fin m → V) (sep : Function.Injective X.carrier)
    (hi : ∀j,(D.wire (A.e (X.carrier j))).Interior (v j)) :
    ∃ M : Marks (A.on D) X, ∀ j,M.place (.inr j)=v j := by
  choose p hp hu he using fun j => interior_index ((A.interior D _ _).mpr (hi j))
  refine ⟨⟨fun i => (p i).val,hp,hu,?_⟩,he⟩
  intro i j h lt
  exact (ne_of_lt lt (congrArg Fin.val (sep h))).elim

omit [Fintype V] [LinearOrder V] in
private theorem reface {L : Fin 3 → V} (A : Aut k) (T : Tripod G leaf o) (ha : Away D T)
    (hL : Function.Injective L) (covers : ∀ i, ∃ j, leaf j = L i) :
    ∃ U : Tripod G L o,Away (A.on D) U ∧ U.trace=T.trace := by
  choose p hp using covers
  have pi : Function.Injective p := fun i j h =>
    hL ((hp i).symm.trans ((congrArg leaf h).trans (hp j)))
  have ps := ((Fintype.bijective_iff_injective_and_card p).mpr ⟨pi,rfl⟩).2
  have e : L=leaf ∘ p := (funext hp).symm
  subst L
  let U : Tripod G (leaf ∘ p) o := {
    arm i := T.arm (p i)
    onlyCenter i j h := T.onlyCenter _ _ (fun e => h (pi e))
    separated i j h := T.separated _ _ (fun e => h (pi e)) }
  have eq : U.trace=T.trace := by
    ext e
    rw [U.mem_trace,T.mem_trace]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨p i,hi⟩
    · rintro ⟨i,hi⟩; obtain ⟨j,rfl⟩ := ps i; exact ⟨j,hi⟩
  refine ⟨U,⟨by rw [A.edges,eq];exact ha.1,?_⟩,eq⟩
  intro i j hj e l he
  obtain ⟨t,ht⟩ := (A.vertex D e _).mp ⟨l,he⟩
  exact ha.2 (p i) j hj _ t ht

private theorem resident_path (A : Aut k)
    (h : (x=(P.source r).val ∧ y=(P.target r).val) ∨
      (x=(P.target r).val ∧ y=(P.source r).val)) :
    ∃ Q : G.Path x y,Q.edges=P.trace r ∧ Outside (A.on P.D) Q ∧
      ∀ v,Q.Interior v → P.resident (P.componentOf r) v := by
  obtain ⟨Q,hq,ho,hi⟩ := P.trace_resident r
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Q,hq,Pass.renamedOut ho A,hi⟩
  exact ⟨Q.reverse,Q.reverse_edges.trans hq,Pass.renamedOut (Pass.revOut ho) A,
    fun v h => hi v ((Q.reverse_interior v).mp h)⟩

theorem third_menu (d : P.componentOf r ≠ .inl C)
    (A : Aut k) (M : Marks (A.on P.D) X) (s : Fin 3 → k.Vertex) (a b : Address k m)
    (path : (M.place a=(P.source r).val ∧ M.place b=(P.target r).val) ∨
      (M.place a=(P.target r).val ∧ M.place b=(P.source r).val))
    (inj : Function.Injective s)
    (covers : ∀ i,(A.on P.D).branch (s i)∈({x,y,z} : Finset V))
    (W : Menu X (together (one a b) (three (fun i => .inl (s i)))) n) :
    P.Third C r x y z n := by
  intro T H hs
  let L : Fin 3 → V := fun i => (A.on P.D).branch (s i)
  have ex (i : Fin 3) : ∃ j,TripodAttach.leaves x y z j=L i := by
    have hh := covers i
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  obtain ⟨U,ho,he⟩ := reface A H.tree H.out ((A.on P.D).branch.injective.comp inj) ex
  have sub : U.trace ⊆ P.zone (.inl C) := he.symm ▸ hs
  have moved (i : Fin 3) (j : Fin ((U.arm i).length+1)) (hj : j≠0) :
       P.resident (.inl C) ((U.arm i).vertex j) := by
    apply outside_contact _ (Finset.Subset.trans (U.arm_in_trace i) sub) hj
    intro h
    obtain ⟨e,u,hu⟩ := (A.old P.D _).mpr h
    exact ho.2 i j hj e u hu
  have live : P.resident (.inl C) H.center := by
    have hl := moved 0 (Fin.last _) (fun e => (Nat.ne_of_gt (U.arm 0).positive) (congrArg Fin.val e))
    rw [(U.arm 0).last] at hl
    exact hl
  have fresh : ¬TwoPartWitness.OldVertex (A.on P.D) H.center :=
    fun h => no_core_in_component P.D F C ((A.old P.D _).mp h) live
  have avoid : ∀ i v, (U.arm i).Interior v → ¬TwoPartWitness.OldVertex (A.on P.D) v := by
    rintro i v ⟨j,hj,_,rfl⟩ ⟨e,t,h⟩
    exact ho.2 i j hj e t h
  let Z := Placement.triple (M:=M) (leaves:=fun i => .inl (s i)) U fresh avoid ho.1
  have home : Home P (.inl C) Z := by
    refine ⟨sub,fun _ => live,?_⟩
    rintro i v ⟨j,hj,_,rfl⟩
    exact moved i j hj
  obtain ⟨Q,hq,hout,hint⟩ := P.resident_path A path
  have hz : Q.edges ⊆ P.zone (P.componentOf r) := hq.symm ▸ P.trace_zone r
  have hx := Home.single (P:=P) (M:=M) (a:=a) (b:=b) hout hz hint
  have hp := Placement.native_pair _ _ (hx.apart home d) W
  rw [Placement.single_trace,A.edges,hq] at hp
  rw [←he]
  exact hp

#print axioms third_menu
end
end Kuratowski.OnePart.Plan
