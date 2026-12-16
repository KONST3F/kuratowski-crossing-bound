import Kuratowski.MonotonePath
import Kuratowski.PathOps

/-! Ear deployment primitives: rank changes preserve physical directed paths, and an indexed
piece of a native path converts to a monotone walk (possibly empty). -/
namespace Kuratowski.Graph.Ramp
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {r r' : V → ℕ} {x y z : V}

def Within (S : Finset V) : {x y : V} → Ramp G r x y → Prop
  | _,_,.nil x => x ∈ S
  | _,_,.cons (x := x) _ _ _ p => x ∈ S ∧ p.Within S

theorem within_start {S : Finset V} (p : Ramp G r x y) (h : p.Within S) : x ∈ S := by
  cases p with
  | nil => exact h
  | cons => exact h.1

theorem within_iff_vertex {S : Finset V} (p : Ramp G r x y) :
    p.Within S ↔ ∀ i, p.vertex i ∈ S := by
  induction p with
  | nil => exact ⟨fun h _ => h,fun h => h 0⟩
  | cons e h up t ih =>
      constructor
      · intro hp i
        refine i.cases hp.1 (fun j => ?_)
        exact (ih.mp hp.2) j
      · intro hp
        exact ⟨hp 0,ih.mpr (fun j => hp j.succ)⟩

theorem within_append {S : Finset V} (p : Ramp G r x y) (q : Ramp G r y z)
    (hp : p.Within S) (hq : q.Within S) : (p.append q).Within S := by
  induction p with
  | nil => exact hq
  | cons e h up t ih => exact ⟨hp.1, ih q hp.2 hq⟩

theorem within_mono {S T : Finset V} (p : Ramp G r x y) (h : p.Within S) (hST : S ⊆ T) :
    p.Within T :=
  p.within_iff_vertex.mpr (fun i => hST (p.within_iff_vertex.mp h i))

def regrade {S : Finset V}
    (mono : ∀ a ∈ S, ∀ b ∈ S, r a < r b → r' a < r' b) :
    {x y : V} → (p : Ramp G r x y) → p.Within S → Ramp G r' x y
  | _,_,.nil x,_ => .nil x
  | _,_,.cons (x := x) (y := y) e h up p,hp =>
      .cons e h (mono x hp.1 y (p.within_start hp.2) up) (regrade mono p hp.2)

theorem regrade_within {S : Finset V}
    (mono : ∀ a ∈ S, ∀ b ∈ S, r a < r b → r' a < r' b)
    (p : Ramp G r x y) (hp : p.Within S) : (regrade mono p hp).Within S := by
  induction p with
  | nil => exact hp
  | cons e h up t ih => exact ⟨hp.1, ih hp.2⟩

theorem regrade_support [DecidableEq E] {S : Finset V}
    (mono : ∀ a ∈ S, ∀ b ∈ S, r a < r b → r' a < r' b)
    (p : Ramp G r x y) (hp : p.Within S) : (regrade mono p hp).support = p.support := by
  have he : (regrade mono p hp).edgesList = p.edgesList := by
    induction p with
    | nil => rfl
    | cons e h up t ih =>
        change e :: (regrade mono t hp.2).edgesList = e :: t.edgesList
        rw [ih hp.2]
  simp [support,he]

/-- Every weakly empty indexed increasing chain yields native ramps at its bounds. -/
def ofIndexed : {n : ℕ} → (v : Fin (n+1) → V) → (e : Fin n → E) →
    (∀ i, G.Joins (e i) (v i.castSucc) (v i.succ)) →
    (∀ i : Fin n, r (v i.castSucc) < r (v i.succ)) → Ramp G r (v 0) (v (Fin.last n))
  | 0,v,_,_,_ => .nil (v 0)
  | _n+1,v,e,j,h => .cons (e 0) (j 0) (h 0)
      (ofIndexed (fun i => v i.succ) (fun i => e i.succ) (fun i => j i.succ) (fun i => h i.succ))

theorem ofIndexed_within {S : Finset V} {n : ℕ} (v : Fin (n+1) → V) (e : Fin n → E)
    (j : ∀ i, G.Joins (e i) (v i.castSucc) (v i.succ))
    (h : ∀ i : Fin n, r (v i.castSucc) < r (v i.succ)) (hv : ∀ i, v i ∈ S) :
    (ofIndexed v e j h).Within S := by
  induction n with
  | zero => exact hv 0
  | succ n ih =>
      exact ⟨hv 0,ih (fun i => v i.succ) (fun i => e i.succ)
        (fun i => j i.succ) (fun i => h i.succ) (fun i => hv i.succ)⟩

theorem ofIndexed_avoids [DecidableEq E] {n : ℕ} (v : Fin (n+1) → V) (e : Fin n → E)
    (j : ∀ i, G.Joins (e i) (v i.castSucc) (v i.succ))
    (h : ∀ i : Fin n, r (v i.castSucc) < r (v i.succ)) (f : E) (hf : ∀ i, e i ≠ f) :
    f ∉ (ofIndexed v e j h).support := by
  induction n with
  | zero => simp [ofIndexed]
  | succ n ih =>
      intro hmem
      change f ∈ (e 0 :: (ofIndexed (fun i => v i.succ) (fun i => e i.succ)
          (fun i => j i.succ) (fun i => h i.succ)).edgesList).toFinset at hmem
      rcases List.mem_cons.mp (List.mem_toFinset.mp hmem) with he|ht
      · exact hf 0 he.symm
      · exact ih (fun i => v i.succ) (fun i => e i.succ)
          (fun i => j i.succ) (fun i => h i.succ) (fun i => hf i.succ) (List.mem_toFinset.mpr ht)

def retarget {a b c d : V} (p : Ramp G r a b) (h₁ : a = c) (h₂ : b = d) : Ramp G r c d :=
  h₁ ▸ h₂ ▸ p

@[simp] theorem retarget_within {a b c d : V} (p : Ramp G r a b)
    (h₁ : a=c) (h₂ : b=d) (S : Finset V) :
    (p.retarget h₁ h₂).Within S ↔ p.Within S := by subst c; subst d; rfl

@[simp] theorem retarget_support [DecidableEq E] {a b c d : V} (p : Ramp G r a b)
    (h₁ : a=c) (h₂ : b=d) : (p.retarget h₁ h₂).support = p.support := by
  subst c; subst d; rfl

section Seg
variable (P : G.Path x y) (a b : Fin (P.length+1))

abbrev segLength := b.val - a.val

def segV (i : Fin (segLength P a b + 1)) : Fin (P.length + 1) :=
  ⟨a.val+i.val, by
    have hh := i.isLt
    have hb := b.isLt
    have ha := a.isLt
    unfold segLength at hh
    omega⟩

def segE (i : Fin (segLength P a b)) : Fin P.length :=
  ⟨a.val+i.val, by
    have hh := i.isLt
    have hb := b.isLt
    unfold segLength at hh
    omega⟩

theorem segVE_castSucc (i : Fin (segLength P a b)) :
    segV P a b i.castSucc = (segE P a b i).castSucc := rfl

theorem segVE_succ (i : Fin (segLength P a b)) :
    segV P a b i.succ = (segE P a b i).succ := Fin.ext (by simp [segV,segE,Nat.add_assoc])

theorem segStep (i : Fin (segLength P a b)) :
    G.Joins (P.edge (segE P a b i)) (P.vertex (segV P a b i.castSucc))
      (P.vertex (segV P a b i.succ)) := by
  rw [segVE_castSucc,segVE_succ]
  exact P.adjacent _

theorem segUp (up : ∀ i : Fin P.length, r (P.vertex i.castSucc) < r (P.vertex i.succ))
    (i : Fin (segLength P a b)) :
    r (P.vertex (segV P a b i.castSucc)) < r (P.vertex (segV P a b i.succ)) := by
  rw [segVE_castSucc,segVE_succ]
  exact up _

theorem segFirst : segV P a b 0 = a := Fin.ext (by simp [segV])

theorem segLast (hab : a ≤ b) : segV P a b (Fin.last (segLength P a b)) = b :=
  Fin.ext (by
    change a.val + (b.val - a.val) = b.val
    change a.val ≤ b.val at hab
    omega)

def ofPathSegment (hab : a ≤ b)
    (up : ∀ i : Fin P.length, r (P.vertex i.castSucc) < r (P.vertex i.succ)) :
    Ramp G r (P.vertex a) (P.vertex b) :=
  (ofIndexed (fun i => P.vertex (segV P a b i)) (fun i => P.edge (segE P a b i))
    (segStep P a b) (segUp P a b up)).retarget
    (congrArg P.vertex (segFirst P a b)) (congrArg P.vertex (segLast P a b hab))

theorem ofPathSegment_within (hab : a ≤ b)
    (up : ∀ i : Fin P.length, r (P.vertex i.castSucc) < r (P.vertex i.succ))
    (S : Finset V) (hs : ∀ i, P.vertex i ∈ S) : (ofPathSegment P a b hab up).Within S := by
  rw [ofPathSegment,retarget_within]
  exact ofIndexed_within _ _ _ _ (fun i => hs _)

theorem ofPathSegment_avoids [DecidableEq E] (hab : a ≤ b)
    (up : ∀ i : Fin P.length, r (P.vertex i.castSucc) < r (P.vertex i.succ))
    (f : E) (hf : f ∉ P.edges) : f ∉ (ofPathSegment P a b hab up).support := by
  rw [ofPathSegment,retarget_support]
  exact ofIndexed_avoids _ _ _ _ f (fun i he => hf ((P.mem_edges _).mpr ⟨_,he⟩))

end Seg
end
end Kuratowski.Graph.Ramp

namespace Kuratowski.Graph.OpenEar
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} [DecidableEq V] {G : Graph V E} {u v : V}

def vertices (P : G.Path u v) : Finset V := Finset.univ.map P.vertex

omit [DecidableEq V] in
@[simp] theorem mem_vertices (P : G.Path u v) (x : V) :
    x ∈ vertices P ↔ ∃ i, P.vertex i = x := by simp [vertices]

def pos (P : G.Path u v) (w : V) : ℕ :=
  if h : ∃ i, P.vertex i = w then (Classical.choose h).val else 0

@[simp] theorem pos_vertex (P : G.Path u v) (i : Fin (P.length+1)) :
    pos P (P.vertex i) = i.val := by
  let h : ∃ j, P.vertex j = P.vertex i := ⟨i,rfl⟩
  rw [pos,dite_eq_left h]
  exact congrArg Fin.val (P.vertex.injective (Classical.choose_spec h))

def spaced (r : V → ℕ) (S : Finset V) (P : G.Path u v) (w : V) : ℕ :=
  if w ∈ S then (P.length+1)*r w else (P.length+1)*r u + pos P w

theorem spaced_old_mono (r : V → ℕ) (S : Finset V) (P : G.Path u v)
    (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (h : r a < r b) :
    spaced r S P a < spaced r S P b := by
  simp only [spaced, ite_eq_left ha,ite_eq_left hb]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ _)

theorem spaced_vertex (r : V → ℕ) (S : Finset V) (P : G.Path u v)
    (hu : u ∈ S) (hv : v ∈ S)
    (fresh : ∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S)
    (i : Fin (P.length+1)) :
    spaced r S P (P.vertex i) = if i = Fin.last P.length then (P.length+1)*r v
      else (P.length+1)*r u+i.val := by
  by_cases h : i = Fin.last P.length
  · subst i; simp [spaced,P.last,hv]
  · by_cases hi : i = 0
    · subst i; simp [spaced,P.first,hu,h]
    · simp [spaced,fresh i hi h,h]

theorem spaced_ear_order (r : V → ℕ) (S : Finset V) (P : G.Path u v)
    (hu : u ∈ S) (hv : v ∈ S)
    (fresh : ∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S)
    (up : r u < r v) : StrictMono (spaced r S P ∘ P.vertex) := by
  intro i j hij
  simp only [Function.comp_apply,spaced_vertex r S P hu hv fresh]
  have hi : i ≠ Fin.last P.length := fun h =>
    (not_lt_of_ge (h ▸ Fin.le_last j)) hij
  rw [ite_eq_right hi]
  by_cases h : j = Fin.last P.length
  · rw [ite_eq_left h]
    calc
      _ < (P.length+1)*r u+(P.length+1) := Nat.add_lt_add_left i.isLt _
      _ = (P.length+1)*(r u+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ up
  · rw [ite_eq_right h]
    exact Nat.add_lt_add_left hij _

theorem spaced_old_ne_new (r : V → ℕ) (S : Finset V) (P : G.Path u v)
    (hu : u ∈ S) (w : V) (hw : w ∈ S)
    (i : Fin (P.length+1)) (hnew : P.vertex i ∉ S) :
    spaced r S P w ≠ spaced r S P (P.vertex i) := by
  simp only [spaced,ite_eq_left hw,ite_eq_right hnew,pos_vertex]
  have hi : 0 < i.val := by
    by_contra! h
    have hz : i = 0 := Fin.ext (by change i.val = 0; omega)
    rw [hz,P.first] at hnew
    exact hnew hu
  by_cases h : r w ≤ r u
  · exact ne_of_lt ((Nat.mul_le_mul_left _ h).trans_lt (by omega))
  · have hh : r u+1 ≤ r w := by omega
    apply ne_of_gt
    calc
      _ < (P.length+1)*r u+(P.length+1) := Nat.add_lt_add_left i.isLt _
      _ = (P.length+1)*(r u+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem spaced_inj (r : V → ℕ) (S : Finset V) (P : G.Path u v)
    (hu : u ∈ S) (hinj : Set.InjOn r (↑S : Set V)) :
    Set.InjOn (spaced r S P) (↑(S ∪ vertices P) : Set V) := by
  intro a ha b hb he
  have ha' := Finset.mem_union.mp ha
  have hb' := Finset.mem_union.mp hb
  by_cases hA : a ∈ S <;> by_cases hB : b ∈ S
  · apply hinj hA hB
    simp only [spaced,ite_eq_left hA,ite_eq_left hB] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) he
  · obtain ⟨j,rfl⟩ := (mem_vertices P _).mp (hb'.resolve_left hB)
    exact False.elim (spaced_old_ne_new r S P hu a hA j hB he)
  · obtain ⟨i,rfl⟩ := (mem_vertices P _).mp (ha'.resolve_left hA)
    exact False.elim (spaced_old_ne_new r S P hu b hB i hA he.symm)
  · obtain ⟨i,rfl⟩ := (mem_vertices P _).mp (ha'.resolve_left hA)
    obtain ⟨j,rfl⟩ := (mem_vertices P _).mp (hb'.resolve_left hB)
    simp only [spaced,ite_eq_right hA,ite_eq_right hB,pos_vertex] at he
    exact congrArg P.vertex (Fin.ext (Nat.add_left_cancel he))

structure Routes [DecidableEq E] (S : Finset V) (r : V → ℕ)
    (s t : V) (f : E) (w : V) where
  pre : Ramp G r s w
  post : Ramp G r w t
  preWithin : pre.Within S
  postWithin : post.Within S
  preAvoid : f ∉ pre.support
  postAvoid : f ∉ post.support

structure State [DecidableEq E] (S : Finset V) (s t : V) (f : E) where
  rank : V → ℕ
  rankInj : Set.InjOn rank (↑S : Set V)
  routes : ∀ w ∈ S, Routes (G := G) S rank s t f w

namespace State
variable [DecidableEq E] {S : Finset V} {s t : V} {f : E}

def atVertex (P : G.Path s t) (hf : f ∉ P.edges) : State (G := G) (vertices P) s t f where
  rank := pos P
  rankInj := by
    intro a ha b hb he
    obtain ⟨i,rfl⟩ := (mem_vertices P a).mp ha
    obtain ⟨j,rfl⟩ := (mem_vertices P b).mp hb
    simp only [pos_vertex] at he
    exact congrArg P.vertex (Fin.ext he)
  routes := fun a ha => by
    let hx := (mem_vertices P a).mp ha
    let i := Classical.choose hx
    have hi : P.vertex i = a := Classical.choose_spec hx
    rw [← hi]
    have hu : ∀ j : Fin P.length, pos P (P.vertex j.castSucc) < pos P (P.vertex j.succ) := by
      intro j
      simp only [pos_vertex]
      exact Nat.lt_succ_self _
    let p : Ramp G (pos P) (P.vertex 0) (P.vertex i) :=
      Ramp.ofPathSegment P 0 i (Fin.zero_le _) hu
    let q : Ramp G (pos P) (P.vertex i) (P.vertex (Fin.last P.length)) :=
      Ramp.ofPathSegment P i (Fin.last P.length) (Fin.le_last _) hu
    have hv (j) : P.vertex j ∈ vertices P := (mem_vertices P _).mpr ⟨j,rfl⟩
    exact {
      pre := p.retarget P.first rfl
      post := q.retarget rfl P.last
      preWithin := (Ramp.retarget_within p P.first rfl _).mpr
          (Ramp.ofPathSegment_within P 0 i (Fin.zero_le _) hu _ hv)
      postWithin := (Ramp.retarget_within q rfl P.last _).mpr
          (Ramp.ofPathSegment_within P i (Fin.last P.length) (Fin.le_last _) hu _ hv)
      preAvoid := by
        rw [Ramp.retarget_support]
        exact Ramp.ofPathSegment_avoids P 0 i (Fin.zero_le _) hu f hf
      postAvoid := by
        rw [Ramp.retarget_support]
        exact Ramp.ofPathSegment_avoids P i (Fin.last P.length) (Fin.le_last _) hu f hf }

def addAscending (d : State (G := G) S s t f) (P : G.Path u v)
    (hu : u ∈ S) (hv : v ∈ S)
    (fresh : ∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S)
    (hAvoid : f ∉ P.edges) (up : d.rank u < d.rank v) :
    State (G := G) (S ∪ vertices P) s t f where
  rank := spaced d.rank S P
  rankInj := spaced_inj d.rank S P hu d.rankInj
  routes := fun a ha => by
    let r' := spaced d.rank S P
    let S' := S ∪ vertices P
    have hS : S ⊆ S' := Finset.subset_union_left
    let old (b : V) (hb : b ∈ S) : Routes (G := G) S' r' s t f b := by
      let F := d.routes b hb
      let mono := spaced_old_mono d.rank S P
      exact {
        pre := Ramp.regrade mono F.pre F.preWithin
        post := Ramp.regrade mono F.post F.postWithin
        preWithin := (Ramp.regrade mono F.pre F.preWithin).within_mono
          (Ramp.regrade_within mono F.pre F.preWithin) hS
        postWithin := (Ramp.regrade mono F.post F.postWithin).within_mono
          (Ramp.regrade_within mono F.post F.postWithin) hS
        preAvoid := by
          rw [Ramp.regrade_support]
          exact F.preAvoid
        postAvoid := by
          rw [Ramp.regrade_support]
          exact F.postAvoid }
    by_cases h : a ∈ S
    · exact old a h
    · let hx := (mem_vertices P a).mp ((Finset.mem_union.mp ha).resolve_left h)
      let i := Classical.choose hx
      have hi : P.vertex i = a := Classical.choose_spec hx
      rw [← hi]
      have hUp (j : Fin P.length) : r' (P.vertex j.castSucc) < r' (P.vertex j.succ) :=
        spaced_ear_order d.rank S P hu hv fresh up Fin.castSucc_lt_succ
      have hMem (j : Fin (P.length+1)) : P.vertex j ∈ S' :=
        Finset.mem_union_right _ ((mem_vertices P _).mpr ⟨j,rfl⟩)
      let p : Ramp G r' (P.vertex 0) (P.vertex i) :=
        Ramp.ofPathSegment P 0 i (Fin.zero_le _) hUp
      let q : Ramp G r' (P.vertex i) (P.vertex (Fin.last P.length)) :=
        Ramp.ofPathSegment P i (Fin.last P.length) (Fin.le_last _) hUp
      exact {
        pre := (old u hu).pre.append (p.retarget P.first rfl)
        post := (q.retarget rfl P.last).append (old v hv).post
        preWithin := Ramp.within_append _ _ (old u hu).preWithin
          ((Ramp.retarget_within p P.first rfl _).mpr
            (Ramp.ofPathSegment_within P 0 i (Fin.zero_le _) hUp _ hMem))
        postWithin := Ramp.within_append _ _
          ((Ramp.retarget_within q rfl P.last _).mpr
            (Ramp.ofPathSegment_within P i (Fin.last P.length) (Fin.le_last _) hUp _ hMem))
          (old v hv).postWithin
        preAvoid := by
          rw [Ramp.append_support,Ramp.retarget_support]
          exact fun h => (Finset.mem_union.mp h).elim (old u hu).preAvoid
            (Ramp.ofPathSegment_avoids P 0 i (Fin.zero_le _) hUp f hAvoid)
        postAvoid := by
          rw [Ramp.append_support,Ramp.retarget_support]
          exact fun h => (Finset.mem_union.mp h).elim
            (Ramp.ofPathSegment_avoids P i (Fin.last P.length) (Fin.le_last _) hUp f hAvoid)
            (old v hv).postAvoid }

omit [DecidableEq V] [DecidableEq E] in
private theorem reverse_vertices (P : G.Path u v) : vertices P.reverse = vertices P := by
  ext x
  simp only [mem_vertices]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.rev,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i.rev,?_⟩
    change P.vertex i.rev.rev = x
    simpa using hi

def add (d : State (G := G) S s t f) (P : G.Path u v)
    (hu : u ∈ S) (hv : v ∈ S)
    (fresh : ∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S)
    (hAvoid : f ∉ P.edges) :
    State (G := G) (S ∪ vertices P) s t f := by
  have hn : d.rank u ≠ d.rank v := fun h => P.endpoints_ne (d.rankInj hu hv h)
  by_cases h : d.rank u < d.rank v
  · exact addAscending d P hu hv fresh hAvoid h
  · have h' : d.rank v < d.rank u := lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm hn)
    rw [← reverse_vertices P]
    apply addAscending d P.reverse hv hu _ _ h'
    · intro i hi hl hmem
      obtain ⟨j,hj,hjl,he⟩ := (P.reverse_interior (P.reverse.vertex i)).mp ⟨i,hi,hl,rfl⟩
      exact fresh j hj hjl (he ▸ hmem)
    · simpa using hAvoid

end State

/-- A genuinely native open-ear deployment of a fixed-root alternate path.
Only vertices need to be covered in this construction, not every edge. -/
inductive Cover [DecidableEq E] (s t : V) (f : E) : Finset V → Type (max u v)
  | initial (P : G.Path s t) (avoid : f ∉ P.edges) : Cover s t f (vertices P)
  | add {S : Finset V} (old : Cover s t f S) {a b : V} (P : G.Path a b)
      (ha : a ∈ S) (hb : b ∈ S)
      (fresh : ∀ i, i ≠ 0 → i ≠ Fin.last P.length → P.vertex i ∉ S)
      (avoid : f ∉ P.edges) : Cover s t f (S ∪ vertices P)

def Cover.deploy [DecidableEq E] {s t : V} {f : E} :
    {S : Finset V} → Cover (G := G) s t f S → State (G := G) S s t f
  | _, .initial P h => State.atVertex P h
  | _, .add prior P ha hb fresh avoid => (Cover.deploy prior).add P ha hb fresh avoid

/-- C3.2's cycle-space conclusion from a fully spelled-out finite native ear cover. -/
theorem cycles_of_cover [DecidableEq E] [Fintype V] [Fintype E]
    (f : E) (hG : G.Loopless)
    (h : Cover (G := G) (G.ends f).1 (G.ends f).2 f Finset.univ) :
    BinaryCycles.fixedEdgeCycles G f = BinaryCycles.cycle G := by
  let d := h.deploy
  exact BinaryCycles.fixedEdgeCycles_eq_cycle_of_ramps d.rank f (hG f)
    (fun e h => hG e (d.rankInj (Finset.mem_univ _) (Finset.mem_univ _) h))
    (fun w => (d.routes w (Finset.mem_univ _)).pre)
    (fun w => (d.routes w (Finset.mem_univ _)).post)
    (fun w => (d.routes w (Finset.mem_univ _)).preAvoid)
    (fun w => (d.routes w (Finset.mem_univ _)).postAvoid)

end
end Kuratowski.Graph.OpenEar
