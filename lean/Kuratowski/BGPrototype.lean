import Kuratowski.BGMixedDeletions

namespace Kuratowski.UnitRouting.Stage

universe u v
open Split
variable {V : Type u} {E : Type v}

inductive EarLink (G : Graph V E) (S : Finset E) where
  | toOld (pivot : S) (y : V)
      (different : y≠(G.ends pivot.1).1 ∧ y≠(G.ends pivot.1).2)
      (only : ∀ e : S, e=pivot)
  | toNew (pivot other : S) (different : pivot≠other)
      (only : ∀ e : S, e=pivot ∨ e=other)

abbrev PrototypeVertex (V : Type u) (S : Finset E) := V ⊕ ↥S
abbrev PrototypeEdge [DecidableEq E] (S : Finset E) :=
  {e : E // e∉S} ⊕ ((↥S × Bool) ⊕ Unit)

def OldEdge [DecidableEq E] (S : Finset E) (e : E) (h : e∉S) : PrototypeEdge S :=
  .inl ⟨e,h⟩

def Half [DecidableEq E] {S : Finset E} (e : S) (b : Bool) : PrototypeEdge S :=
  .inr (.inl (e,b))

def NewLink [DecidableEq E] (S : Finset E) : PrototypeEdge S :=
  .inr (.inr ())

def EarLink.ends {G : Graph V E} {S : Finset E} :
    EarLink G S → PrototypeVertex V S × PrototypeVertex V S
  | .toOld p y _ _ => (.inr p, .inl y)
  | .toNew p q _ _ => (.inr p, .inr q)

def prototype [DecidableEq E] (G : Graph V E) (S : Finset E) (L : EarLink G S) :
    Graph (PrototypeVertex V S) (PrototypeEdge S) where
  ends e := match e with
    | .inl e => (.inl (G.ends e.1).1,.inl (G.ends e.1).2)
    | .inr (.inl (e,false)) => (.inl (G.ends e.1).1,.inr e)
    | .inr (.inl (e,true)) => (.inr e,.inl (G.ends e.1).2)
    | .inr (.inr _) => L.ends

section
variable [DecidableEq V] [DecidableEq E]
variable {S : Finset E}

def oldDeleted [Fintype V] (D : Finset (PrototypeVertex V S)) : Finset V :=
  Finset.univ.filter fun a => Sum.inl a∈D
def splitDeleted (D : Finset (PrototypeVertex V S)) : Finset ↥S :=
  Finset.univ.filter fun a => Sum.inr a∈D
def edgeDeleted (D : Finset (PrototypeVertex V S)) : Finset E :=
  (splitDeleted D).map ⟨Subtype.val,Subtype.val_injective⟩

@[simp] theorem mem_oldDeleted [Fintype V] (D : Finset (PrototypeVertex V S)) (x : V) :
    x∈oldDeleted D ↔ Sum.inl x∈D := by simp [oldDeleted]

@[simp] theorem mem_splitDeleted (D : Finset (PrototypeVertex V S)) (x : S) :
    x∈splitDeleted D ↔ Sum.inr x∈D := by simp [splitDeleted]

@[simp] theorem mem_edgeDeleted (D : Finset (PrototypeVertex V S)) (x : S) :
    x.1∈edgeDeleted D ↔ Sum.inr x∈D := by simp [edgeDeleted]

theorem total_deleted [Fintype V] (D : Finset (PrototypeVertex V S)) :
    (oldDeleted D).card+(edgeDeleted D).card=D.card := by
  let f : V ↪ PrototypeVertex V S := ⟨Sum.inl,Sum.inl_injective⟩
  let g : ↥S ↪ PrototypeVertex V S := ⟨Sum.inr,Sum.inr_injective⟩
  have hd : D=(oldDeleted D).map f ∪ (splitDeleted D).map g := by
    ext x
    cases x <;> simp [f,g]
  have hdis : Disjoint ((oldDeleted D).map f) ((splitDeleted D).map g) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_map.mp hy
    change Sum.inr b = Sum.inl a at h
    cases h
  calc
    _ = ((oldDeleted D).map f).card + ((splitDeleted D).map g).card := by simp [edgeDeleted]
    _ = ((oldDeleted D).map f ∪ (splitDeleted D).map g).card :=
      (Finset.card_union_of_disjoint hdis).symm
    _ = _ := congrArg Finset.card hd.symm

def AvoidRoute {T : Type _} {C : Type _} [DecidableEq T] (K : Graph T C)
    (D : Finset T) (a b : T) : Prop :=
  ∃ w : UWalk K a b, ∀ x∈w.vertices, x∉D

theorem avoidRoute_self {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} {a : T} (ha : a∉D) : AvoidRoute K D a a := by
  refine ⟨.nil _,?_⟩
  simp [Walk.vertices,ha]

theorem avoidRoute_trans {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} {a b c : T} (hab : AvoidRoute K D a b) (hbc : AvoidRoute K D b c) :
    AvoidRoute K D a c := by
  obtain ⟨p,hp⟩ := hab
  obtain ⟨q,hq⟩ := hbc
  refine ⟨p.append q,fun v hv => ?_⟩
  exact (p.append_mem q hv).elim (hp v) (hq v)

theorem avoidRoute_symm {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} {a b : T} (hab : AvoidRoute K D a b) : AvoidRoute K D b a := by
  obtain ⟨w,hw⟩ := hab
  exact ⟨reverseWalk K w,fun v hv => hw v (reverseWalk_subset K w v hv)⟩

theorem avoidRoute_edge {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} {a b : T} {e : C} (he : K.Joins e a b) (ha : a∉D) (hb : b∉D) :
    AvoidRoute K D a b := by
  refine ⟨edgeWalk K he,fun v hv => ?_⟩
  rw [edgeWalk_vertices] at hv
  rcases List.mem_cons.mp hv with h | h
  · exact h ▸ ha
  · exact (List.mem_singleton.mp h) ▸ hb

theorem avoidRoute_native {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} {a b : T} (h : AvoidRoute K D a b) : ConnectsWithout K D a b := by
  classical
  obtain ⟨p,hp⟩ := h
  by_cases hab : a=b
  · exact Or.inl ⟨hab,hp a p.start_mem⟩
  · obtain ⟨q,hsub,hq⟩ := p.simple_subwalk
    let P := toGraphPath q hq hab
    refine Or.inr ⟨P,fun i => ?_⟩
    exact hp _ (hsub.subset ((toGraphPath_vertex_mem q hq hab _).mp ⟨i,rfl⟩))

theorem avoidRoute_array {T : Type _} {C : Type _} [DecidableEq T] {K : Graph T C}
    {D : Finset T} (n : ℕ) (f : Fin (n+1) → T) (hf : ∀ i, f i∉D)
    (h : ∀ i : Fin n, AvoidRoute K D (f i.castSucc) (f i.succ)) :
    AvoidRoute K D (f 0) (f (Fin.last n)) := by
  induction n with
  | zero => exact avoidRoute_self (hf 0)
  | succ n ih =>
    have h₀ : AvoidRoute K D (f 0) (f (0 : Fin (n+1)).succ) := by
      simpa only [Fin.castSucc_zero] using h 0
    have hh := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i =>
      by simpa only [Fin.castSucc_succ] using h i.succ)
    exact avoidRoute_trans h₀ hh

variable {G : Graph V E} (L : EarLink G S)

theorem lift_old_step (D : Finset (PrototypeVertex V S)) {e : E} {a b : V}
    (he : G.Joins e a b) (ha : Sum.inl a∉D) (hb : Sum.inl b∉D)
    (hed : e∉edgeDeleted D) :
    AvoidRoute (prototype G S L) D (Sum.inl a) (Sum.inl b) := by
  have h₀ : AvoidRoute (prototype G S L) D
      (Sum.inl (G.ends e).1) (Sum.inl (G.ends e).2) := by
    have hh : Sum.inl (G.ends e).1 ∉ D ∧ Sum.inl (G.ends e).2∉D := by
      rcases he with h | h
      · simpa [h] using And.intro ha hb
      · simpa [h] using And.intro hb ha
    by_cases h : e∈S
    · let j : S := ⟨e,h⟩
      have hj : Sum.inr j∉D := fun hn => hed ((mem_edgeDeleted D j).mpr hn)
      have h₁ : (prototype G S L).Joins (Half j false) (Sum.inl (G.ends e).1) (Sum.inr j) :=
        Or.inl rfl
      have h₂ : (prototype G S L).Joins (Half j true) (Sum.inr j) (Sum.inl (G.ends e).2) :=
        Or.inl rfl
      exact avoidRoute_trans (avoidRoute_edge h₁ hh.1 hj) (avoidRoute_edge h₂ hj hh.2)
    · have h₁ : (prototype G S L).Joins (OldEdge S e h)
         (Sum.inl (G.ends e).1) (Sum.inl (G.ends e).2) := Or.inl rfl
      exact avoidRoute_edge h₁ hh.1 hh.2
  rcases he with h | h
  · simpa [h] using h₀
  · exact avoidRoute_symm (by simpa [h] using h₀)

theorem old_survivors_connected [Fintype V] (D : Finset (PrototypeVertex V S))
    (hD : D.card<3) (hloop : G.Loopless) (hsize : 4≤Fintype.card V)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b)
    (a b : V) (ha : Sum.inl a∉D) (hb : Sum.inl b∉D) :
    AvoidRoute (prototype G S L) D (Sum.inl a) (Sum.inl b) := by
  by_cases h : a=b
  · subst b
    exact avoidRoute_self ha
  · have hcard : (oldDeleted D).card+(edgeDeleted D).card≤2 := by rw [total_deleted]; omega
    obtain ⟨P,hP,hE⟩ := mixed_deletion_path G hloop hsize hc _ _ hcard a b
      (by simpa using ha) (by simpa using hb) h
    have hv (i : Fin (P.length+1)) : Sum.inl (P.vertex i)∉D := by simpa using hP i
    have he (i : Fin P.length) : P.edge i∉edgeDeleted D := fun he =>
      (Finset.disjoint_left.mp hE) ((P.mem_edges _).mpr ⟨i,rfl⟩) he
    have ho := avoidRoute_array P.length (fun i => Sum.inl (P.vertex i)) hv
      (fun i => lift_old_step L D (P.adjacent i) (hv i.castSucc) (hv i.succ) (he i))
    simpa only [P.first,P.last] using ho

#print axioms total_deleted
#print axioms old_survivors_connected

theorem new_to_endpoint (D : Finset (PrototypeVertex V S)) (e : S) (b : Bool)
    (hnew : Sum.inr e∉D)
    (hold : Sum.inl (if b then (G.ends e.1).2 else (G.ends e.1).1)∉D) :
    AvoidRoute (prototype G S L) D (Sum.inr e)
      (Sum.inl (if b then (G.ends e.1).2 else (G.ends e.1).1)) := by
  cases b
  · have h : (prototype G S L).Joins (Half e false) (Sum.inr e) (Sum.inl (G.ends e.1).1) :=
      Or.inr rfl
    exact avoidRoute_edge h hnew hold
  · have h : (prototype G S L).Joins (Half e true) (Sum.inr e) (Sum.inl (G.ends e.1).2) :=
      Or.inl rfl
    exact avoidRoute_edge h hnew hold

theorem new_reaches_old [Fintype V] (D : Finset (PrototypeVertex V S)) (hD : D.card<3)
    (hG : G.IsSimple) (j : S) (hj : Sum.inr j∉D) :
    ∃ a : V, Sum.inl a∉D ∧ AvoidRoute (prototype G S L) D (Sum.inr j) (Sum.inl a) := by
  classical
  by_cases h₁ : (G.ends j.1).1∉oldDeleted D
  · have he : Sum.inl (G.ends j.1).1∉D := by simpa using h₁
    exact ⟨_,he,new_to_endpoint L D j false hj he⟩
  by_cases h₂ : (G.ends j.1).2∉oldDeleted D
  · have he : Sum.inl (G.ends j.1).2∉D := by simpa using h₂
    exact ⟨_,he,new_to_endpoint L D j true hj he⟩
  have ha : (G.ends j.1).1∈oldDeleted D := Classical.not_not.mp h₁
  have hb : (G.ends j.1).2∈oldDeleted D := Classical.not_not.mp h₂
  have hcard := total_deleted D
  have hpair : ({(G.ends j.1).1,(G.ends j.1).2} : Finset V).card=2 := by simp [hG.1 j.1]
  have hsub : ({(G.ends j.1).1,(G.ends j.1).2} : Finset V)⊆oldDeleted D := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hh | hh
    · exact hh ▸ ha
    · exact (Finset.mem_singleton.mp hh) ▸ hb
  have hX : oldDeleted D = {(G.ends j.1).1,(G.ends j.1).2} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hY₀ : (edgeDeleted D).card=0 := by
    have hh := Finset.card_le_card hsub
    omega
  have all_new (e : S) : Sum.inr e∉D := by
    intro h'
    have hm := (mem_edgeDeleted D e).mpr h'
    rw [Finset.card_eq_zero.mp hY₀] at hm
    simp at hm
  have reach_other (f : S) (hf : f≠j) :
      ∃ a : V, Sum.inl a∉D ∧ AvoidRoute (prototype G S L) D (Sum.inr f) (Sum.inl a) := by
    by_cases h₁ : (G.ends f.1).1∉oldDeleted D
    · have he : Sum.inl (G.ends f.1).1∉D := by simpa using h₁
      exact ⟨_,he,new_to_endpoint L D f false (all_new f) he⟩
    by_cases h₂ : (G.ends f.1).2∉oldDeleted D
    · have he : Sum.inl (G.ends f.1).2∉D := by simpa using h₂
      exact ⟨_,he,new_to_endpoint L D f true (all_new f) he⟩
    have hfa : (G.ends f.1).1=(G.ends j.1).1 ∨ (G.ends f.1).1=(G.ends j.1).2 := by
      have hh := Classical.not_not.mp h₁
      simpa [hX] using hh
    have hfb : (G.ends f.1).2=(G.ends j.1).1 ∨ (G.ends f.1).2=(G.ends j.1).2 := by
      have hh := Classical.not_not.mp h₂
      simpa [hX] using hh
    exfalso
    rcases hfa with hh | hh <;> rcases hfb with hh' | hh'
    · exact hG.1 f.1 (hh.trans hh'.symm)
    · exact hf (Subtype.ext (hG.2 (Or.inl (Prod.ext hh hh'))))
    · exact hf (Subtype.ext (hG.2 (Or.inr (Prod.ext hh hh'))))
    · exact hG.1 f.1 (hh.trans hh'.symm)
  cases L with
  | toOld pivot y different only =>
    have hp : j=pivot := only j
    have hy : y∉oldDeleted D := by simp [hX,hp,different.1,different.2]
    have hyD : Sum.inl y∉D := by simpa using hy
    subst j
    have h : (prototype G S (.toOld pivot y different only)).Joins
        (NewLink S) (Sum.inr pivot) (Sum.inl y) := Or.inl rfl
    exact ⟨y,hyD,avoidRoute_edge h hj hyD⟩
  | toNew p q hne only =>
    rcases only j with h | h
    · subst j
      obtain ⟨a,ha,hr⟩ := reach_other q hne.symm
      have h : (prototype G S (.toNew p q hne only)).Joins
          (NewLink S) (Sum.inr p) (Sum.inr q) := Or.inl rfl
      exact ⟨a,ha,avoidRoute_trans (avoidRoute_edge h hj (all_new q)) hr⟩
    · subst j
      obtain ⟨a,ha,hr⟩ := reach_other p hne
      have h : (prototype G S (.toNew p q hne only)).Joins
          (NewLink S) (Sum.inr q) (Sum.inr p) := Or.inr rfl
      exact ⟨a,ha,avoidRoute_trans (avoidRoute_edge h hj (all_new p)) hr⟩

theorem prototype_deletion_connectivity [Fintype V] (hG : G.IsSimple)
    (hsize : 4≤Fintype.card V)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b)
    (D : Finset (PrototypeVertex V S)) (hD : D.card<3)
    (a b : PrototypeVertex V S) (ha : a∉D) (hb : b∉D) :
    ConnectsWithout (prototype G S L) D a b := by
  have move_old (v : PrototypeVertex V S) (hv : v∉D) :
      ∃ x : V, Sum.inl x∉D ∧ AvoidRoute (prototype G S L) D v (Sum.inl x) := by
    cases v with
    | inl v => exact ⟨v,hv,avoidRoute_self hv⟩
    | inr e => exact new_reaches_old L D hD hG e hv
  obtain ⟨x,hx,hax⟩ := move_old a ha
  obtain ⟨y,hy,hby⟩ := move_old b hb
  have hxy := old_survivors_connected L D hD hG.1 hsize hc x y hx hy
  exact avoidRoute_native (avoidRoute_trans (avoidRoute_trans hax hxy) (avoidRoute_symm hby))

#print axioms new_reaches_old
#print axioms prototype_deletion_connectivity

end
end Kuratowski.UnitRouting.Stage
