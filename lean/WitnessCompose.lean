import Kuratowski.TwoPartWitness

/-! Composition of labelled subdivisions, with exact edge support.
No bound on any wire length or on the number of suppressed vertices.
-/
namespace Kuratowski.Subdivision
open Classical
noncomputable section
set_option maxHeartbeats 1300000
universe u v u' v' u'' v''
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
  {G : Graph V E} {H : Graph U L} (S : Subdivision H G)
  {x y : U} (P : H.Path x y)

private theorem expand_prefix (n : ℕ) (hn : n < P.length) :
    ∃ R : G.Path (S.branch (P.vertex 0)) (S.branch (P.vertex (⟨n,hn⟩ : Fin P.length).succ)),
       (∀ e, e∈R.edges ↔ ∃ j : Fin P.length, j.val ≤ n ∧ e∈(S.wire (P.edge j)).edges) ∧
       (∀ z, R.Interior z ↔ (∃ j : Fin P.length, j.val ≤ n ∧ (S.wire (P.edge j)).Interior z)
          ∨ (∃ j : Fin (P.length+1), 0 < j.val ∧ j.val ≤ n ∧ z=S.branch (P.vertex j))) := by
  induction n with
  | zero =>
    let i : Fin P.length := ⟨0,hn⟩
    refine ⟨S.oriented (P.adjacent i),?_,?_⟩
    · intro e
      erw [S.oriented_edges (P.adjacent i)]
      refine ⟨fun h => ⟨i,Nat.le_refl _,h⟩,?_⟩
      rintro ⟨k,hk,h⟩
      have he : k = i := Fin.ext (Nat.eq_zero_of_le_zero hk)
      exact he ▸ h
    · intro z
      erw [S.oriented_interior (P.adjacent i) z]
      refine ⟨fun h => .inl ⟨i,Nat.le_refl _,h⟩,?_⟩
      rintro (⟨k,hk,h⟩|⟨j,hj,hj',_⟩)
      · have he : k = i := Fin.ext (Nat.eq_zero_of_le_zero hk)
        exact he ▸ h
      · omega
  | succ n ih =>
    let i : Fin P.length := ⟨n+1,hn⟩
    let B := S.oriented (P.adjacent i)
    obtain ⟨A,hA,hI⟩ := ih (by omega)
    have edge_ne (j : Fin P.length) (hj : j.val ≤ n) : P.edge j ≠ P.edge i :=
      fun h => (show j.val ≠ n+1 by omega) (congrArg Fin.val (P.edge.injective h))
    have hend : S.branch (P.vertex 0) ≠ S.branch (P.vertex i.succ) := by
      intro h
      have h' := congrArg Fin.val (P.vertex.injective (S.branch.injective h))
      change 0=n+1+1 at h'
      omega
    have hleft : ¬ A.Interior (S.branch (P.vertex i.succ)) := by
      intro h
      rcases (hI _).mp h with ⟨j,_,hj⟩|⟨j,_,hj,he⟩
      · exact S.interior_avoids_branch _ _ hj
      · have h' := congrArg Fin.val (P.vertex.injective (S.branch.injective he))
        change n+1+1=j.val at h'
        omega
    have hright : ¬ B.Interior (S.branch (P.vertex 0)) := by
      intro h
      exact S.interior_avoids_branch _ _ ((S.oriented_interior (P.adjacent i) _).mp h)
    have hi (z : V) (ha : A.Interior z) (hb : B.Interior z) : False := by
      have hb' := (S.oriented_interior (P.adjacent i) z).mp hb
      rcases (hI _).mp ha with ⟨j,hj,h⟩|⟨j,_,_,he⟩
      · exact S.internal_disjoint _ _ (edge_ne j hj) z h hb'
      · exact S.interior_avoids_branch _ (P.vertex j) (he ▸ hb')
    have hj := TwoPartWitness.onlyJoin_of_separate A B hend hleft hright hi
    have he : Disjoint A.edges B.edges := by
      apply Finset.disjoint_left.mpr
      intro e ha hb
      obtain ⟨j,hj,h⟩ := (hA e).mp ha
      rw [show B.edges=(S.wire (P.edge i)).edges from S.oriented_edges (P.adjacent i)] at hb
      exact Finset.disjoint_left.mp (S.edge_disjoint _ _ (edge_ne j hj)) h hb
    refine ⟨A.appendDisjoint B hj he,?_,?_⟩
    · intro e
      rw [Graph.Path.appendDisjoint_edges,Finset.mem_union,hA,
        show B.edges=(S.wire (P.edge i)).edges from S.oriented_edges (P.adjacent i)]
      constructor
      · rintro (⟨j,hj,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨i,Nat.le_refl _,h⟩
      · rintro ⟨j,hj,h⟩
        by_cases h' : j.val ≤ n
        · exact .inl ⟨j,h',h⟩
        · have e' : j=i := Fin.ext (by change j.val=n+1; omega)
          exact .inr (e' ▸ h)
    · intro z
      rw [Graph.Path.appendDisjoint_interior,hI,
        show B.Interior z ↔ (S.wire (P.edge i)).Interior z from S.oriented_interior (P.adjacent i) z]
      constructor
      · rintro ((⟨j,hj,h⟩|⟨j,h₀,hj,h⟩)|h|h)
        · exact .inl ⟨j,by omega,h⟩
        · exact .inr ⟨j,h₀,by omega,h⟩
        · exact .inr ⟨i.castSucc,Nat.succ_pos _,Nat.le_refl _,h⟩
        · exact .inl ⟨i,Nat.le_refl _,h⟩
      · rintro (⟨j,hj,h⟩|⟨j,h₀,hj,h⟩)
        · by_cases h' : j.val ≤ n
          · exact .inl (.inl ⟨j,h',h⟩)
          · have e' : j=i := Fin.ext (by change j.val=n+1; omega)
            exact .inr (.inr (e' ▸ h))
        · by_cases h' : j.val ≤ n
          · exact .inl (.inr ⟨j,h₀,h',h⟩)
          · have e' : j=i.castSucc := Fin.ext (by change j.val=n+1; omega)
            exact .inr (.inl (h.trans (congrArg (fun l => S.branch (P.vertex l)) e')))

theorem expand_wire :
    ∃ R : G.Path (S.branch x) (S.branch y),
      (∀ e, e∈R.edges ↔ ∃ j∈P.edges, e∈(S.wire j).edges) ∧
      (∀ z, R.Interior z ↔ (∃ j∈P.edges, (S.wire j).Interior z) ∨
         (∃ u, P.Interior u ∧ z=S.branch u)) := by
  have hp := P.positive
  let i : Fin P.length := ⟨P.length-1, by omega⟩
  have hi : P.vertex i.succ = y := by
    have h : i.succ = Fin.last P.length := Fin.ext (by change P.length-1+1=P.length; omega)
    rw [h,P.last]
  obtain ⟨A,hA,hI⟩ := S.expand_prefix P (P.length-1) (by omega)
  refine ⟨A.relabelEnds (congrArg S.branch P.first) (congrArg S.branch hi),?_,?_⟩
  · intro e
    rw [Graph.Path.relabelEnds_edges, hA]
    constructor
    · rintro ⟨j,_,hj⟩
      exact ⟨P.edge j,(P.mem_edges _).mpr ⟨j,rfl⟩,hj⟩
    · rintro ⟨f,hf,h⟩
      obtain ⟨j,rfl⟩ := (P.mem_edges _).mp hf
      exact ⟨j,by omega,h⟩
  · intro z
    rw [Graph.Path.relabelEnds_interior, hI]
    constructor
    · rintro (⟨j,_,hj⟩|⟨j,h₀,hj,h⟩)
      · exact .inl ⟨P.edge j,(P.mem_edges _).mpr ⟨j,rfl⟩,hj⟩
      · have hn : j ≠ Fin.last P.length := fun he =>
          (show j.val ≠ P.length by omega) (congrArg Fin.val he)
        exact .inr ⟨P.vertex j,⟨j,fun he => (Nat.ne_of_gt h₀) (congrArg Fin.val he),hn,rfl⟩,h⟩
    · rintro (⟨f,hf,h⟩|⟨u,⟨j,h₀,hj,rfl⟩,h⟩)
      · obtain ⟨j,rfl⟩ := (P.mem_edges _).mp hf
        exact .inl ⟨j,by omega,h⟩
      · have h₀' : j.val ≠ 0 := fun he => h₀ (Fin.ext he)
        have hj' : j.val ≠ P.length := fun he => hj (Fin.ext he)
        exact .inr ⟨j,by omega,by omega,h⟩

variable {W : Type u''} {M : Type v''} {J : Graph W M} (T : Subdivision J H)

def composeExact : Subdivision J G where
  branch := T.branch.trans S.branch
  wire := fun i => (S.expand_wire (T.wire i)).choose
  interior_avoids_branch := by
    intro i d h
    rcases ((S.expand_wire (T.wire i)).choose_spec.2 _).mp h with ⟨e,_,he⟩|⟨u,hu,h⟩
    · exact S.interior_avoids_branch e (T.branch d) he
    · have he : T.branch d=u := S.branch.injective h
      exact T.interior_avoids_branch i d (he.symm ▸ hu)
  internal_disjoint := by
    intro i j hij z hi hj
    rcases ((S.expand_wire (T.wire i)).choose_spec.2 z).mp hi with ⟨e,hei,he⟩|⟨u,hu,heu⟩
    · rcases ((S.expand_wire (T.wire j)).choose_spec.2 z).mp hj with ⟨f,hfj,hf⟩|⟨v,hv,hev⟩
      · have hef : e≠f := by
          intro h
          subst f
          exact Finset.disjoint_left.mp (T.edge_disjoint i j hij) hei hfj
        exact S.internal_disjoint e f hef z he hf
      · exact S.interior_avoids_branch e v (hev ▸ he)
    · rcases ((S.expand_wire (T.wire j)).choose_spec.2 z).mp hj with ⟨f,_,hf⟩|⟨v,hv,hev⟩
      · exact S.interior_avoids_branch f u (heu ▸ hf)
      · have h : u=v := S.branch.injective (heu.symm.trans hev)
        exact T.internal_disjoint i j hij v (h ▸ hu) hv
  edge_disjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    obtain ⟨l,hl,hel⟩ := ((S.expand_wire (T.wire i)).choose_spec.1 e).mp hi
    obtain ⟨r,hr,her⟩ := ((S.expand_wire (T.wire j)).choose_spec.1 e).mp hj
    have hlr : l≠r := by
      intro h
      subst r
      exact Finset.disjoint_left.mp (T.edge_disjoint i j hij) hl hr
    exact Finset.disjoint_left.mp (S.edge_disjoint l r hlr) hel her

theorem composeExact_edge [Fintype M] (e : E) :
    e ∈ (S.composeExact T).edges ↔ ∃ j∈T.edges, e ∈ (S.wire j).edges := by
  rw [mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,h⟩ := ((S.expand_wire (T.wire i)).choose_spec.1 e).mp hi
    exact ⟨j,(T.mem_edges _).mpr ⟨i,hj⟩,h⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨i,hi⟩ := (T.mem_edges j).mp hj
    exact ⟨i,((S.expand_wire (T.wire i)).choose_spec.1 e).mpr ⟨j,hi,h⟩⟩

theorem composeExact_detect [Fintype M] (e : L) (f : E) (hf : f∈(S.wire e).edges) :
    f∈(S.composeExact T).edges ↔ e∈T.edges := by
  rw [S.composeExact_edge]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases hne : e=j
    · exact hne ▸ hj
    · exact (Finset.disjoint_left.mp (S.edge_disjoint e j hne) hf h).elim
  · exact fun h => ⟨e,h,hf⟩

#print axioms composeExact
#print axioms composeExact_detect

end
end Kuratowski.Subdivision
