import Kuratowski.MarkedLinks
import WitnessAut

/-! Payment properties invariant under relabelling a core. -/
namespace Kuratowski.OnePart
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}
variable {X : Subdivision k.graph G} {x y : V} {T : Finset E}

theorem Link.rename (h : Link X x y T) (A : Aut k) : Link (A.on X) x y T := by
  obtain ⟨P,rfl,hd,hi⟩ := h
  refine ⟨P,rfl,by rwa [A.edges],?_⟩
  intro z hz i j hj
  obtain ⟨l,hl⟩ := (A.vertex X i z).mp ⟨j,hj⟩
  exact hi z hz _ l hl

theorem interior_index {s t : V} {P : G.Path s t} (h : P.Interior x) :
    ∃ i : Fin (P.length+1), 0 < i.val ∧ i.val < P.length ∧ P.vertex i=x := by
  obtain ⟨i,h₀,h₁,hi⟩ := h
  have hn : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have he : i.val ≠ P.length := fun h => h₁ (Fin.ext h)
  exact ⟨i,by omega,by omega,hi⟩

/-- All feasible one- and two-crossing charges for a path, subject to
a predicate on the carrier and no repeated crossed carrier. -/
structure Offers (X : Subdivision k.graph G) (T : Finset E) (ok : k.Edge → Prop) : Prop where
  plain : Keeps G X.edges T ∅
  one : ∀ {i e}, ok i → e ∈ (X.wire i).edges → Keeps G X.edges T {e}
  two : ∀ {i j e f}, ok i → ok j → i ≠ j → e ∈ (X.wire i).edges →
    f ∈ (X.wire j).edges → KeepsTwo G X.edges T e f

theorem Offers.rename (A : Aut k) {ok ok' : k.Edge → Prop}
    (h : Offers (A.on X) T ok) (ha : ∀ i, ok' (A.e i) → ok i) :
    Offers X T ok' := by
  refine ⟨by simpa only [A.edges] using h.plain,?_,?_⟩
  · intro j e ho he
    obtain ⟨i,rfl⟩ := A.e.surjective j
    rw [← A.wire_edges X] at he
    simpa only [A.edges] using h.one (ha i ho) he
  · intro i j e f hi hj hn he hf
    obtain ⟨a,rfl⟩ := A.e.surjective i
    obtain ⟨b,rfl⟩ := A.e.surjective j
    rw [← A.wire_edges X] at he hf
    simpa only [A.edges] using h.two (ha _ hi) (ha _ hj)
      (fun heq => hn (congrArg _ heq)) he hf

theorem Link.simple_payment (h : Link X x y T) {j : k.Edge}
    (hx : OnWire X j x) (hy : OnWire X j y) :
    Keeps G X.edges T ∅ ∧ ∀ {i e}, i ≠ j → e ∈ (X.wire i).edges → Keeps G X.edges T {e} := by
  have good := h.one_wire hx hy
  refine ⟨good.mono (Finset.empty_subset _),?_⟩
  intro i e hn he
  exact good.mono (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
    ⟨(X.mem_edges _).mpr ⟨_,he⟩, Finset.disjoint_left.mp (X.edge_disjoint i j hn) he⟩))

#print axioms Offers.rename
#print axioms Link.rename
end
end Kuratowski.OnePart
