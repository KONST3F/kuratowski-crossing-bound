import Kuratowski.BGStageAssembly

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
variable {G : Graph V E} {H : Graph U L}

structure SplitSites (D : Subdivision H G) (S : Finset L) where
  number : ∀ j : S, Fin ((D.wire j.1).length+1)
  positive : ∀ j, 0<(number j).val
  before_last : ∀ j, (number j).val<(D.wire j.1).length

def SplitSites.point {D : Subdivision H G} {S : Finset L} (I : SplitSites D S)
    (j : S) : V := (D.wire j.1).vertex (I.number j)

theorem SplitSites.point_interior {D : Subdivision H G} {S : Finset L} (I : SplitSites D S)
    (j : S) : (D.wire j.1).Interior (I.point j) := by
  refine ⟨I.number j,?_,?_,rfl⟩
  · intro h
    have hh := congrArg (fun x : Fin ((D.wire j.1).length+1) => x.val) h
    have hp := I.positive j
    change (I.number j).val=0 at hh
    omega
  · intro h
    have hh := congrArg (fun x : Fin ((D.wire j.1).length+1) => x.val) h
    have hp := I.before_last j
    change (I.number j).val=(D.wire j.1).length at hh
    omega

def SplitSites.branch {D : Subdivision H G} {S : Finset L} (I : SplitSites D S) :
    PrototypeVertex U S ↪ V where
  toFun v := match v with
    | .inl a => D.branch a
    | .inr j => I.point j
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (D.branch.injective h)
    · change D.branch a=I.point b at h
      exact False.elim (D.interior_avoids_branch _ a (h.symm ▸ I.point_interior b))
    · change I.point a=D.branch b at h
      exact False.elim (D.interior_avoids_branch _ b (h ▸ I.point_interior a))
    · change I.point a=I.point b at h
      by_contra hh
      have hab : a.1≠b.1 := fun h => hh (congrArg Sum.inr (Subtype.ext h))
      exact D.internal_disjoint _ _ hab _ (I.point_interior a) (h.symm ▸ I.point_interior b)

theorem split_site_used {D : Subdivision H G} {S : Finset L} (I : SplitSites D S)
    (a : PrototypeVertex U S) : subdividedUses D (I.branch a) := by
  cases a with
  | inl a => exact Or.inl ⟨a,rfl⟩
  | inr j => exact Or.inr ⟨j.1,I.point_interior j⟩

structure EarAttach {D : Subdivision H G} {S : Finset L} (I : SplitSites D S) (K : EarLink H S) where
  wire : G.Path (I.branch K.ends.1) (I.branch K.ends.2)
  fresh_interiors : ∀ v, wire.Interior v → ¬subdividedUses D v
  outside_edges : ∀ j, Disjoint wire.edges (D.wire j).edges

section
variable [DecidableEq L] {D : Subdivision H G} {S : Finset L}
variable (I : SplitSites D S) {K : EarLink H S} (A : EarAttach I K)

def earWire (e : PrototypeEdge S) :
    G.Path (I.branch ((prototype H S K).ends e).1) (I.branch ((prototype H S K).ends e).2) :=
  match e with
  | .inl e => D.wire e.1
  | .inr (.inl (e,false)) => leftHalf (D.wire e.1) (I.number e) (I.positive e)
  | .inr (.inl (e,true)) => rightHalf (D.wire e.1) (I.number e) (I.before_last e)
  | .inr (.inr _) => A.wire

private theorem half_subset (e : S) (b : Bool) :
    (earWire I A (Half e b)).edges⊆(D.wire e.1).edges := by
  intro f hf
  cases b
  · change f∈(leftHalf (D.wire e.1) (I.number e) (I.positive e)).edges at hf
    obtain ⟨j,_,_,hj⟩ := (leftHalf_edges_iff _ _ _ _).mp hf
    exact ((D.wire e.1).mem_edges _).mpr ⟨j,hj⟩
  · change f∈(rightHalf (D.wire e.1) (I.number e) (I.before_last e)).edges at hf
    obtain ⟨j,_,_,hj⟩ := (rightHalf_edges_iff _ _ _ _).mp hf
    exact ((D.wire e.1).mem_edges _).mpr ⟨j,hj⟩

private theorem half_interior (e : S) (b : Bool) (v : V)
    (h : (earWire I A (Half e b)).Interior v) :
    (D.wire e.1).Interior v ∧ v≠I.point e := by
  have enEq (j : Fin ((D.wire e.1).length+1)) (h : (D.wire e.1).vertex j=v)
      (hq : j≠I.number e) : v≠I.point e :=
    fun h' => hq ((D.wire e.1).vertex.injective (h.trans h'))
  cases b
  · obtain ⟨j,hj₀,hjk,hj⟩ := leftHalf_interior (D.wire e.1) (I.number e) (I.positive e) v h
    refine ⟨⟨j,?_,?_,hj⟩,enEq j hj ?_⟩
    · intro h
      rw [h] at hj₀
      change 0<0 at hj₀
      omega
    · intro h
      rw [h] at hjk
      have hp := I.before_last e
      change (D.wire e.1).length < (I.number e).val at hjk
      omega
    · exact fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h)
  · obtain ⟨j,hjk,hj₁,hj⟩ := rightHalf_interior (D.wire e.1) (I.number e) (I.before_last e) v h
    refine ⟨⟨j,?_,?_,hj⟩,enEq j hj ?_⟩
    · intro h
      rw [h] at hjk
      change (I.number e).val<0 at hjk
      omega
    · intro h
      rw [h] at hj₁
      change (D.wire e.1).length<(D.wire e.1).length at hj₁
      omega
    · exact fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h).symm

omit [DecidableEq L] in
private theorem ordinary_different_split (e : {e : L // e∉S}) (j : S) : e.1≠j.1 :=
  fun h => e.2 (h.symm ▸ j.2)

private theorem half_pair_interior (e : S) (v : V)
    (h₁ : (earWire I A (Half e false)).Interior v)
    (h₂ : (earWire I A (Half e true)).Interior v) : False := by
  obtain ⟨j,_,hl,hj⟩ := leftHalf_interior (D.wire e.1) (I.number e) (I.positive e) v h₁
  obtain ⟨k,hr,_,hk⟩ := rightHalf_interior (D.wire e.1) (I.number e) (I.before_last e) v h₂
  have hh := (D.wire e.1).vertex.injective (hj.trans hk.symm)
  rw [← hh] at hr
  omega

def earSubdivision : Subdivision (prototype H S K) G where
  branch := I.branch
  wire := earWire I A
  interior_avoids_branch := by
    intro e v h
    rcases e with e | ⟨e,b⟩ | ⟨⟩ <;> rcases v with v | j
    · exact D.interior_avoids_branch e.1 v h
    · exact D.internal_disjoint _ _ (ordinary_different_split e j) _ h (I.point_interior j)
    · exact D.interior_avoids_branch e.1 v (half_interior I A e b _ h).1
    · by_cases he : e=j
      · subst j
        exact (half_interior I A e b _ h).2 rfl
      · exact D.internal_disjoint _ _ (fun h => he (Subtype.ext h)) _
          (half_interior I A e b _ h).1 (I.point_interior j)
    · exact A.fresh_interiors _ h (split_site_used I (Sum.inl v))
    · exact A.fresh_interiors _ h (split_site_used I (Sum.inr j))
  internal_disjoint := by
    intro e f hef v he hf
    rcases e with e | ⟨e,b⟩ | ⟨⟩ <;> rcases f with f | ⟨f,c⟩ | ⟨⟩
    · exact D.internal_disjoint _ _ (fun h => hef (congrArg Sum.inl (Subtype.ext h))) _ he hf
    · exact D.internal_disjoint _ _ (ordinary_different_split e f) _ he
        (half_interior I A f c _ hf).1
    · exact A.fresh_interiors _ hf (Or.inr ⟨e.1,he⟩)
    · exact D.internal_disjoint _ _ (ordinary_different_split f e).symm _
        (half_interior I A e b _ he).1 hf
    · by_cases hh : e=f
      · subst f
        cases b <;> cases c
        · exact hef rfl
        · exact half_pair_interior I A e v he hf
        · exact half_pair_interior I A e v hf he
        · exact hef rfl
      · exact D.internal_disjoint _ _ (fun h => hh (Subtype.ext h)) _
          (half_interior I A e b _ he).1 (half_interior I A f c _ hf).1
    · exact A.fresh_interiors _ hf (Or.inr ⟨e.1,(half_interior I A e b _ he).1⟩)
    · exact A.fresh_interiors _ he (Or.inr ⟨f.1,hf⟩)
    · exact A.fresh_interiors _ he (Or.inr ⟨f.1,(half_interior I A f c _ hf).1⟩)
    · exact hef rfl
  edge_disjoint := by
    classical
    intro e f hef
    rcases e with e | ⟨e,b⟩ | ⟨⟩ <;> rcases f with f | ⟨f,c⟩ | ⟨⟩
    · exact D.edge_disjoint _ _ (fun h => hef (congrArg Sum.inl (Subtype.ext h)))
    · exact (D.edge_disjoint _ _ (ordinary_different_split e f)).mono_right (half_subset I A f c)
    · exact (A.outside_edges e.1).symm
    · exact (D.edge_disjoint _ _ (ordinary_different_split f e).symm).mono_left (half_subset I A e b)
    · by_cases hh : e=f
      · subst f
        cases b <;> cases c
        · exact False.elim (hef rfl)
        · exact halves_edge_disjoint (D.wire e.1) (I.number e) (I.positive e) (I.before_last e)
        · exact (halves_edge_disjoint (D.wire e.1) (I.number e) (I.positive e) (I.before_last e)).symm
        · exact False.elim (hef rfl)
      · exact (D.edge_disjoint _ _ (fun h => hh (Subtype.ext h))).mono
          (half_subset I A e b) (half_subset I A f c)
    · exact (A.outside_edges e.1).symm.mono_left (half_subset I A e b)
    · exact A.outside_edges f.1
    · exact (A.outside_edges f.1).mono_right (half_subset I A f c)
    · exact False.elim (hef rfl)

theorem ear_keep_branch (e : L) (he : e∉S) :
    ((earSubdivision I A).wire (OldEdge S e he)).edges=(D.wire e).edges := rfl

theorem ear_mem_edges [Fintype L] (e : E) :
    e∈(earSubdivision I A).edges ↔ e∈D.edges ∨ e∈A.wire.edges := by
  classical
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨j,hj⟩
    rcases j with j | ⟨j,b⟩ | ⟨⟩
    · exact Or.inl ⟨j.1,hj⟩
    · exact Or.inl ⟨j.1,half_subset I A j b hj⟩
    · exact Or.inr hj
  · rintro (⟨j,hj⟩ | hj)
    · by_cases h : j∈S
      · let k : S := ⟨j,h⟩
        have hcover := halves_cover_edges (D.wire j) (I.number k) (I.positive k) (I.before_last k)
        rw [← hcover,Finset.mem_union] at hj
        exact hj.elim (fun h => ⟨Half k false,h⟩) (fun h => ⟨Half k true,h⟩)
      · exact ⟨OldEdge S j h,hj⟩
    · exact ⟨NewLink S,hj⟩

theorem ear_strict [Fintype L] :
    D.edges ⊂ (earSubdivision I A).edges := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun e he => (ear_mem_edges I A e).mpr (Or.inl he),fun hh => ?_⟩
  obtain ⟨e,he,_⟩ := A.wire.initial_incident
  have he' := (ear_mem_edges I A e).mpr (Or.inr he)
  rw [← hh] at he'
  obtain ⟨j,hj⟩ := (Subdivision.mem_edges D e).mp he'
  exact (Finset.disjoint_left.mp (A.outside_edges j)) he hj

theorem ear_keep_old_node (v : U) : (earSubdivision I A).branch (.inl v) = D.branch v := rfl

#print axioms earSubdivision
#print axioms ear_mem_edges
#print axioms ear_strict

end
end Kuratowski.UnitRouting.Stage
