import CoreBridges
import NativePathReach
import Kuratowski.ParallelCollapse

/-!
Native finite separators relative to an active edge set.
Unused vertices and edge names play no role. A failed connectivity
test on the incident vertices produces a literal partition of edge IDs.
-/
namespace Kuratowski.SupportCuts
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

def Touch (G : Graph V E) (F : Finset E) (x : V) : Prop :=
  ∃ e ∈ F, G.Incident e x

def Thin (G : Graph V E) (A B : Finset E) : Prop :=
  ∀ x y, Touch G A x → Touch G B x → Touch G A y → Touch G B y → x=y

def NoThin (G : Graph V E) (F : Finset E) : Prop :=
  ∀ A B, A ∪ B = F → Disjoint A B → A.Nonempty → B.Nonempty → ¬Thin G A B

def ActiveThree (G : Graph V E) (F : Finset E) : Prop :=
  ∀ S : Finset V, S.card ≤ 2 → ∀ u v : V, Touch G F u → Touch G F v → u ∉ S → v ∉ S →
    Relation.EqvGen (DeletedAdj G F S) u v

theorem two_common (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ x y, Touch G A x ∧ Touch G B x ∧ Touch G A y ∧ Touch G B y ∧ x ≠ y := by
  by_contra hn
  exact h A B hu hd ha hb (fun x y hx mx hy my => by
    by_contra hne
    exact hn ⟨x,y,hx,mx,hy,my,hne⟩)

theorem incident_join {e : E} {x y : V} (hx : G.Incident e x) (hy : G.Incident e y)
    (hne : x ≠ y) : G.Joins e x y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (hne (hx.symm.trans hy)).elim
  · exact Or.inl (Prod.ext hx hy)
  · exact Or.inr (Prod.ext hy hx)
  · exact (hne (hx.symm.trans hy)).elim

theorem side_two (h : NoThin G F) (hu : A ∪ B = F) (hd : Disjoint A B)
    (hb : B.Nonempty) {u : V} (ha : Touch G A u) (hp : ¬Touch G B u) :
    2 ≤ A.card := by
  obtain ⟨e,he,hI⟩ := ha
  obtain ⟨x,y,⟨a,ha,hx⟩,htx,⟨b,hb,hy⟩,hty,hne⟩ := two_common h hu hd ⟨e,he⟩ hb
  by_contra hn
  have hc : A.card ≤ 1 := by omega
  have ae := Finset.card_le_one.mp hc a ha e he
  have be := Finset.card_le_one.mp hc b hb e he
  subst a b
  rcases incident_join hx hy hne with hh|hh <;> rw [Graph.Incident,hh] at hI
  · exact hp (hI.elim (fun h => h ▸ htx) (fun h => h ▸ hty))
  · exact hp (hI.elim (fun h => h ▸ hty) (fun h => h ▸ htx))

section Reach
variable (G F) (S : Finset V) (u : V)

def Live (v : V) : Prop :=
  v∉S ∧ Relation.EqvGen (DeletedAdj G F S) u v

def shore : Finset E :=
  F.filter fun e => ∃ v, G.Incident e v ∧ Live G F S u v

theorem shore_sub : shore G F S u ⊆ F := Finset.filter_subset _ _

theorem shore_mem {v : V} {e : E} (he : e ∈ F) (hi : G.Incident e v)
    (hv : Live G F S u v) : e ∈ shore G F S u :=
  Finset.mem_filter.mpr ⟨he,v,hi,hv⟩

theorem live_of_incident {v : V} {e : E}
    (he : e ∈ shore G F S u) (hi : G.Incident e v) (hv : v∉S) :
    Live G F S u v := by
  obtain ⟨hF,x,hx,hxs,hr⟩ := Finset.mem_filter.mp he
  by_cases h : x=v
  · exact ⟨hv,h ▸ hr⟩
  · exact ⟨hv,.trans _ _ _ hr (.rel _ _ ⟨hxs,hv,e,hF,incident_join hx hi h⟩)⟩

theorem boundary {v : V}
    (hl : Touch G (shore G F S u) v) (hr : Touch G (F \ shore G F S u) v) :
    v ∈ S := by
  obtain ⟨e,he,hi⟩ := hl
  obtain ⟨f,hf,hj⟩ := hr
  by_contra hn
  exact (Finset.mem_sdiff.mp hf).2 (shore_mem G F S u (Finset.mem_sdiff.mp hf).1 hj
    (live_of_incident G F S u he hi hn))

theorem start_touches (hu : u∉S) (ha : Touch G F u) : Touch G (shore G F S u) u := by
  obtain ⟨e,he,hi⟩ := ha
  exact ⟨e,shore_mem G F S u he hi ⟨hu,.refl _⟩,hi⟩

theorem other_touches {v : V} (hv : v∉S) (ha : Touch G F v)
    (h : ¬ Relation.EqvGen (DeletedAdj G F S) u v) :
    Touch G (F \ shore G F S u) v := by
  obtain ⟨e,he,hi⟩ := ha
  exact ⟨e,Finset.mem_sdiff.mpr ⟨he,fun hs => h (live_of_incident G F S u hs hi hv).2⟩,hi⟩

end Reach

/-- After excluding zero and one-vertex joins, a failed two-deletion
test supplies two sides of at least two real edge names each; consequently
even adding the virtual pole edge strictly decreases the edge count. -/
theorem split_of_not_activeThree (h : NoThin G F) (hc : ¬ActiveThree G F) :
    ∃ Z : TwoPole G, Z.left ∪ Z.right = F ∧ 2 ≤ Z.left.card ∧ 2 ≤ Z.right.card ∧
      Touch G Z.left Z.s ∧ Touch G Z.right Z.s ∧ Touch G Z.left Z.t ∧ Touch G Z.right Z.t := by
  unfold ActiveThree at hc
  push Not at hc
  obtain ⟨S,hS,u,v,ha,hb,hu,hv,hn⟩ := hc
  let A := shore G F S u
  let B := F \ A
  have hj : A ∪ B = F := Finset.union_sdiff_of_subset (shore_sub G F S u)
  have hd : Disjoint A B := Finset.disjoint_sdiff
  have hx : Touch G A u := start_touches G F S u hu ha
  have hy : Touch G B v := other_touches G F S u hv hb hn
  have ma : A.Nonempty := ⟨hx.choose,hx.choose_spec.1⟩
  have mb : B.Nonempty := ⟨hy.choose,hy.choose_spec.1⟩
  have left : 2 ≤ A.card :=
    side_two h hj hd mb hx (fun h' => hu (boundary G F S u hx h'))
  have right : 2 ≤ B.card :=
    side_two h ((Finset.union_comm B A).trans hj) hd.symm ma hy
      (fun h' => hv (boundary G F S u h' hy))
  obtain ⟨x,y,lx,rx,ly,ry,hxy⟩ := two_common h hj hd ma mb
  have hs : ({x,y} : Finset V) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨boundary G F S u lx rx,boundary G F S u ly ry⟩
  have hEq : ({x,y} : Finset V) = S :=
    Finset.eq_of_subset_of_card_le hs (by simpa [hxy])
  have bind : ∀ z, Touch G A z → Touch G B z → z=x ∨ z=y := by
    intro z lz rz
    have hz := boundary G F S u lz rz
    rw [← hEq] at hz
    simpa using hz
  exact ⟨⟨A,B,hd,x,y,hxy,bind⟩,hj,left,right,lx,rx,ly,ry⟩

#print axioms split_of_not_activeThree
end
end Kuratowski.SupportCuts
