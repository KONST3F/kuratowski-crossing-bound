import Kuratowski.NativeSpanningTree
import Kuratowski.BGComponents

/-! A native contractible edge in a finite 3-connected graph. Every failed
contraction corresponds to a separating triple containing its two endpoints.
A smallest component of any such cut forces a contractible exiting edge. -/
namespace Kuratowski.UnitRouting.Stage
open Split
open scoped Classical
noncomputable section
universe u e
variable {V : Type u} {E : Type e} (G : Graph V E)

theorem OutsideReach.trans' {S : Finset V} {x y z : V}
    (h : OutsideReach G S x y) (k : OutsideReach G S y z) : OutsideReach G S x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q,fun v hv => (p.append_mem q hv).elim (hp v) (hq v)⟩

theorem OutsideReach.native {S : Finset V} {x y : V}
    (h : OutsideReach G S x y) : ConnectsWithout G S x y := by
  obtain ⟨p,hp⟩ := h
  by_cases hn : x=y
  · exact Or.inl ⟨hn,hp x p.start_mem⟩
  · obtain ⟨q,hq,hS⟩ := p.simple_subwalk
    exact Or.inr ⟨toGraphPath q hS hn,fun i =>
      hp _ (hq.subset ((toGraphPath_vertex_mem q hS hn _).mp ⟨i,rfl⟩))⟩

theorem OutsideReach.symm' {S : Finset V} {x y : V}
    (h : OutsideReach G S x y) : OutsideReach G S y x := by
  apply avoiding_walk G
  rcases h.native G with ⟨rfl,hx⟩|⟨P,hP⟩
  · exact Or.inl ⟨rfl,hx⟩
  · exact Or.inr ⟨P.reverse,P.good_reverse (fun v => v∉S) hP⟩

private theorem initial_away [Fintype V] {S : Finset V} {k a b : V} (p : UWalk G a b)
    (ha : a∉Component G S k) (hS : ∀ v∈p.initial,v∉S) :
    ∀ v∈p.initial,v∉Component G S k := by
  induction p with
  | nil _ => simp [Walk.initial]
  | cons e p ih =>
    intro i hi
    rcases List.mem_cons.mp hi with hEq|hTail
    · exact hEq ▸ ha
    · have hTail' : (oriented G).head e∉Component G S k := by
        intro he
        exact ha (component_step G he (hS _ (List.mem_cons_self ..)) (arc_joins e).symm)
      exact ih hTail' (fun v hv => hS v (List.mem_cons_of_mem _ hv)) i hTail

private theorem triple_card_le (x y z : V) : ({x,y,z} : Finset V).card≤3 := by
  have h := Finset.card_insert_le x ({y,z} : Finset V)
  have h' := Finset.card_insert_le y ({z} : Finset V)
  rw [Finset.card_singleton] at h'
  omega

private theorem pair_card_lt (z w : V) : ({z,w} : Finset V).card<3 := by
  have h := Finset.card_insert_le z ({w} : Finset V)
  rw [Finset.card_singleton] at h
  omega

/-- Deletion-connectedness in the actual graph on surviving vertices. -/
def DeletionThree : Prop :=
  ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b

private theorem access_new_pole [Fintype V] (hc : DeletionThree G)
    {x y z k v : V} {g : E} (hxy : G.Joins g x y) (hneq : x≠y)
    (hv : v∈Component G ({x,y,z} : Finset V) k) (w : V)
    (hnx : x≠z) (hny : y≠z) :
    ∃ r : V, r∉({z,v,w} : Finset V) ∧ ∀ t, t∉({z,v,w} : Finset V) →
      t∉Component G ({x,y,z} : Finset V) k →
      OutsideReach G ({z,v,w} : Finset V) t r := by
  let S : Finset V := {x,y,z}
  let Z : Finset V := {z,v,w}
  let r := if x=w then y else x
  have hrv : r≠v := by
    intro he
    have hr : r∈S := by unfold r; split <;> simp [S]
    exact component_outside G hv (by rw [← he]; exact hr)
  have hrw : r≠w := by
    unfold r
    split
    · rename_i h
      exact fun he => hneq (h.trans he.symm)
    · assumption
  have hrz : r≠z := by unfold r; split <;> assumption
  have hr : r∉Z := by simp [Z,hrz,hrv,hrw]
  have hrpole : r=x ∨ r=y := by unfold r; split <;> simp
  refine ⟨r,hr,?_⟩
  intro t ht hout
  have ht' : t∉({z,w} : Finset V) := by
    intro hi
    apply ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    exact hi.imp_right Or.inr
  obtain ⟨P,hP⟩ := avoiding_walk G (hc {z,w} (pair_card_lt z w) t r ht'
    (by simp [hrz,hrw]))
  obtain ⟨p,Q,hpole,hsub,hinit⟩ := P.first_hit (fun q => q=x ∨ q=y)
    ⟨r,P.end_mem,hrpole⟩
  have haway : ∀ q∈Q.vertices,q∉({z,w} : Finset V) := fun q hq => hP q (hsub.subset hq)
  have hQ : OutsideReach G Z t p := by
    refine ⟨Q,?_⟩
    intro i hi
    have hiZ := haway i hi
    rw [Q.vertices_eq_initial,List.mem_append] at hi
    suffices h : i≠v by
      exact fun hbad => hiZ (by
        rcases Finset.mem_insert.mp hbad with h'|h'
        · exact Finset.mem_insert.mpr (Or.inl h')
        · exact Finset.mem_insert.mpr (Or.inr (by
            rcases Finset.mem_insert.mp h' with hh|hh
            · exact (h hh).elim
            · exact hh)))
    rcases hi with hi|hi
    · intro he
      have havoid (q : V) (hq : q∈Q.initial) : q∉S := by
        have hno := hinit q hq
        have hqz : q≠z := fun h => haway q (Q.initial_mem hq) (by simp [h])
        simp [S,not_or.mp hno,hqz]
      exact initial_away G Q hout havoid i hi (he ▸ hv)
    · have hip : i=p := by simpa using hi
      intro he
      have hp : p∈S := by rcases hpole with h|h <;> simp [S,h]
      exact component_outside G hv (by rw [← he,hip]; exact hp)
  have hpZ : p∉Z := by
    obtain ⟨P,hP⟩ := hQ
    exact hP p P.end_mem
  apply OutsideReach.trans' G hQ
  by_cases hp : p=r
  · subst p
    exact avoiding_walk G (Or.inl ⟨rfl,hr⟩)
  · have hj : G.Joins g p r := by
      rcases hpole with h|h <;> rcases hrpole with h'|h'
      · exact (hp (h.trans h'.symm)).elim
      · exact h.symm ▸ h'.symm ▸ hxy
      · exact h.symm ▸ h'.symm ▸ hxy.symm
      · exact (hp (h.trans h'.symm)).elim
    refine ⟨edgeWalk G hj,?_⟩
    intro i hi
    rw [edgeWalk_vertices] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> assumption

def edgeTriple (g : E) (z : V) : Finset V := {(G.ends g).1,(G.ends g).2,z}

def ContractionReady (g : E) : Prop :=
  ∀ z a b : V, a∉edgeTriple G g z → b∉edgeTriple G g z →
    OutsideReach G (edgeTriple G g z) a b

private structure BadTriple where
  edge : E
  third : V
  seed : V
  other : V
  seed_out : seed∉edgeTriple G edge third
  other_out : other∉edgeTriple G edge third
  separate : ¬OutsideReach G (edgeTriple G edge third) seed other

private theorem bad_from_not_ready {g : E} (h : ¬ContractionReady G g) :
    ∃ B : BadTriple G, B.edge=g := by
  unfold ContractionReady at h
  push Not at h
  obtain ⟨z,a,b,ha,hb,h⟩ := h
  exact ⟨⟨g,z,a,b,ha,hb,h⟩,rfl⟩

private theorem triple_size (hc : DeletionThree G) (B : BadTriple G) :
    (edgeTriple G B.edge B.third).card=3 := by
  have h := triple_card_le (G.ends B.edge).1 (G.ends B.edge).2 B.third
  change (edgeTriple G B.edge B.third).card≤3 at h
  by_contra hn
  exact B.separate (avoiding_walk G (hc _ (by omega) _ _ B.seed_out B.other_out))

private theorem triple_ends_ne (hc : DeletionThree G) (B : BadTriple G) :
    (G.ends B.edge).1≠(G.ends B.edge).2 ∧
    (G.ends B.edge).1≠B.third ∧ (G.ends B.edge).2≠B.third := by
  let x := (G.ends B.edge).1
  let y := (G.ends B.edge).2
  let z := B.third
  have hs : ({x,y,z} : Finset V).card=3 := triple_size G hc B
  have nxy : x≠y := by
    intro h
    rw [h,Finset.insert_idem] at hs
    have := pair_card_lt y z
    omega
  have nxz : x≠z := by
    intro h
    have hs' : ({y,z} : Finset V).card=3 := by
      simpa [h,Finset.insert_comm z y] using hs
    exact (Nat.ne_of_lt (pair_card_lt y z)) hs'
  have nyz : y≠z := by
    intro h
    have hs' : ({x,z} : Finset V).card=3 := by simpa [h] using hs
    exact (Nat.ne_of_lt (pair_card_lt x z)) hs'
  exact ⟨nxy,nxz,nyz⟩

/-- An edge exists whose contraction preserves connectivity after at most
two vertex deletions; the fused-vertex case uses this only when it is
among the deleted vertices. The exact simple-contraction adapter is separate. -/
theorem exists_contraction_ready [Fintype V] (hc : DeletionThree G) (hne : Nonempty E) :
    ∃ g : E, ContractionReady G g := by
  by_cases h : Nonempty (BadTriple G)
  · let card (B : BadTriple G) :=
      (Component G (edgeTriple G B.edge B.third) B.seed).card
    let ok (n : ℕ) := ∃ B : BadTriple G, card B=n
    have hex : ∃ n, ok n := by obtain ⟨B⟩ := h; exact ⟨_,B,rfl⟩
    obtain ⟨B,hB⟩ : ok (Nat.find hex) := Nat.find_spec hex
    let x := (G.ends B.edge).1
    let y := (G.ends B.edge).2
    let z := B.third
    let S : Finset V := edgeTriple G B.edge z
    let A := Component G S B.seed
    have hS : S.card=3 := triple_size G hc B
    have hEnds := triple_ends_ne G hc B
    have hcA := outside_component_three_contacts G hS.ge B.seed_out hc
    have haS : Contacts G S A = S := by
      have hsub : Contacts G S A ⊆ S := fun _ h => ((mem_contacts _ _ _ _).mp h).1
      apply Finset.eq_of_subset_of_card_le hsub
      exact hS.symm ▸ hcA
    obtain ⟨_,v,hv,g,hg⟩ := (mem_contacts _ _ _ _).mp
      (show z∈Contacts G S A by rw [haS]; simp [S,edgeTriple])
    refine ⟨g,?_⟩
    by_contra hbad
    obtain ⟨D,hD⟩ := bad_from_not_ready G hbad
    let Z : Finset V := edgeTriple G D.edge D.third
    have hZ : Z=({z,v,D.third} : Finset V) := by
      change ({(G.ends D.edge).1,(G.ends D.edge).2,D.third} : Finset V)=_
      rw [hD]
      rcases hg with h|h
      · rw [congrArg Prod.fst h,congrArg Prod.snd h,Finset.insert_comm]
      · rw [congrArg Prod.fst h,congrArg Prod.snd h]
    obtain ⟨r,hr,hreach⟩ := access_new_pole G hc (g:=B.edge) (x:=x) (y:=y) (z:=z)
      (k:=B.seed) (v:=v) (Or.inl rfl) hEnds.1 hv D.third hEnds.2.1 hEnds.2.2
    rw [← hZ] at hr hreach
    have hn : ∃ j, j∉Z ∧ ¬OutsideReach G Z j r := by
      by_cases hj : OutsideReach G Z D.seed r
      · exact ⟨D.other,D.other_out,fun hother =>
          D.separate (OutsideReach.trans' G hj (OutsideReach.symm' G hother))⟩
      · exact ⟨D.seed,D.seed_out,hj⟩
    obtain ⟨j,hj,hjr⟩ := hn
    have hSub : Component G Z j ⊆ A := by
      intro t ht
      by_contra hn
      have h₁ := (mem_component _ _ _ _).mp ht
      have h₂ := hreach t (component_outside G ht) hn
      exact hjr (OutsideReach.trans' G h₁ h₂)
    have hnv : v∉Component G Z j := by
      intro hm
      exact component_outside G hm (by rw [hZ]; simp)
    let D' : BadTriple G := ⟨D.edge,D.third,j,r,hj,hr,hjr⟩
    have hlt : card D' < card B := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun he => hnv (he.symm ▸ hv)⟩)
    exact (Nat.not_lt_of_ge (Nat.find_min' hex (show ok (card D') from ⟨D',rfl⟩))) (hB ▸ hlt)
  · obtain ⟨g⟩ := hne
    refine ⟨g,?_⟩
    by_contra hn
    obtain ⟨B,_⟩ := bad_from_not_ready G hn
    exact h ⟨B⟩

end
end Kuratowski.UnitRouting.Stage

#print axioms Kuratowski.UnitRouting.Stage.exists_contraction_ready

