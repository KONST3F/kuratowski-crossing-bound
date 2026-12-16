import Kuratowski.BinaryCycles

/-! Strictly increasing ranked walks have a native simple-path realization, with
the same physical edge IDs. Empty walks are allowed while joining prefixes. -/
namespace Kuratowski.Graph
universe u v
variable {V : Type u} {E : Type v}

inductive Ramp (G : Graph V E) (r : V → ℕ) : V → V → Type (max u v)
  | nil (x : V) : Ramp G r x x
  | cons {x y z : V} (e : E) (h : G.Joins e x y) (up : r x < r y)
      (tail : Ramp G r y z) : Ramp G r x z

namespace Ramp
variable {G : Graph V E} {r : V → ℕ} {x y z : V}

def length : {x y : V} → Ramp G r x y → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ _ _ p => p.length + 1

def vertex : {x y : V} → (p : Ramp G r x y) → Fin (p.length+1) → V
  | _,_,.nil x => fun _ => x
  | _,_,.cons (x := x) _ _ _ p => Fin.cases x p.vertex

def edge : {x y : V} → (p : Ramp G r x y) → Fin p.length → E
  | _,_,.nil _ => Fin.elim0
  | _,_,.cons e _ _ p => Fin.cases e p.edge

def append : {x y z : V} → Ramp G r x y → Ramp G r y z → Ramp G r x z
  | _,_,_,.nil _,q => q
  | _,_,_,.cons e h up t,q => .cons e h up (t.append q)

def edgesList : {x y : V} → Ramp G r x y → List E
  | _,_,.nil _ => []
  | _,_,.cons e _ _ p => e :: p.edgesList

def support [DecidableEq E] (p : Ramp G r x y) : Finset E := p.edgesList.toFinset

@[simp] theorem append_list (p : Ramp G r x y) (q : Ramp G r y z) :
    (p.append q).edgesList = p.edgesList ++ q.edgesList := by
  induction p with
  | nil => rfl
  | cons e h up t ih => simp only [append,edgesList,List.cons_append,ih]

@[simp] theorem append_support [DecidableEq E] (p : Ramp G r x y) (q : Ramp G r y z) :
    (p.append q).support = p.support ∪ q.support := by simp [support]

@[simp] theorem nil_support [DecidableEq E] (x : V) : (Ramp.nil (G := G) (r := r) x).support = ∅ := rfl
@[simp] theorem one_support [DecidableEq E] (e : E) (h : G.Joins e x y) (up : r x < r y) :
    (Ramp.cons e h up (.nil y)).support = {e} := by simp [support,edgesList]

@[simp] theorem first (p : Ramp G r x y) : p.vertex 0 = x := by cases p <;> rfl

@[simp] theorem last (p : Ramp G r x y) : p.vertex (Fin.last p.length) = y := by
  induction p with
  | nil => rfl
  | cons e h up t ih => exact ih

theorem length_pos (p : Ramp G r x y) (h : x ≠ y) : 0 < p.length := by
  cases p with
  | nil => exact False.elim (h rfl)
  | cons => exact Nat.zero_lt_succ _

theorem starts_le (p : Ramp G r x y) (i : Fin (p.length+1)) : r x ≤ r (p.vertex i) := by
  induction p with
  | nil => exact le_rfl
  | cons e h up t ih =>
      refine i.cases ?_ (fun j => ?_)
      · exact le_rfl
      · exact up.le.trans (ih j)

theorem vertex_ordered (p : Ramp G r x y) : StrictMono (r ∘ p.vertex) := by
  induction p with
  | nil =>
      intro i j h
      have hi := i.isLt
      have hj := j.isLt
      change i.val < 1 at hi
      change j.val < 1 at hj
      have he : i = j := Fin.ext (by omega)
      subst j
      exact False.elim ((lt_irrefl _) h)
  | cons e he up t ih =>
      intro i j hij
      revert hij
      refine i.cases ?_ (fun i' => ?_)
      · refine j.cases ?_ (fun j' _ => ?_)
        · intro h
          exact False.elim ((lt_irrefl _) h)
        · exact up.trans_le (t.starts_le j')
      · refine j.cases ?_ (fun j' h => ?_)
        · intro h
          exact False.elim (Fin.not_lt_zero _ h)
        · exact ih (Fin.succ_lt_succ_iff.mp h)

theorem joins (p : Ramp G r x y) (i : Fin p.length) :
    G.Joins (p.edge i) (p.vertex i.castSucc) (p.vertex i.succ) := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons a b c e h up t ih =>
      refine i.cases ?_ (fun j => ?_)
      · change G.Joins e a (t.vertex 0)
        rw [t.first]
        exact h
      · exact ih j

theorem vertex_inj (p : Ramp G r x y) : Function.Injective p.vertex :=
  fun _ _ he => p.vertex_ordered.injective (congrArg r he)

theorem edge_inj (p : Ramp G r x y) : Function.Injective p.edge := by
  intro i j h
  have ha := p.joins i
  have hb := p.joins j
  rw [h] at ha
  have hia : r (p.vertex i.castSucc) < r (p.vertex i.succ) :=
    p.vertex_ordered Fin.castSucc_lt_succ
  have hjb : r (p.vertex j.castSucc) < r (p.vertex j.succ) :=
    p.vertex_ordered Fin.castSucc_lt_succ
  have hsame (hs : p.vertex i.castSucc = p.vertex j.castSucc) : i = j :=
    Fin.ext (congrArg (fun t : Fin (p.length+1) => t.val) (p.vertex_inj hs))
  have hswap (hs : p.vertex i.castSucc = p.vertex j.succ)
      (ht : p.vertex i.succ = p.vertex j.castSucc) : i = j := by
    rw [hs,ht] at hia
    exact False.elim ((not_lt_of_ge hjb.le) hia)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hsame (congrArg Prod.fst (ha.symm.trans hb))
  · exact hswap (congrArg Prod.fst (ha.symm.trans hb)) (congrArg Prod.snd (ha.symm.trans hb))
  · exact hswap (congrArg Prod.snd (ha.symm.trans hb)) (congrArg Prod.fst (ha.symm.trans hb))
  · exact hsame (congrArg Prod.snd (ha.symm.trans hb))

/-- The nonempty case produces the usual, explicitly injective native path. -/
def toPath (p : Ramp G r x y) (hne : x ≠ y) : G.Path x y where
  length := p.length
  positive := p.length_pos hne
  vertex := ⟨p.vertex,p.vertex_inj⟩
  edge := ⟨p.edge,p.edge_inj⟩
  first := p.first
  last := p.last
  adjacent := p.joins

theorem mem_list_iff (p : Ramp G r x y) (e : E) :
    e ∈ p.edgesList ↔ ∃ i : Fin p.length, p.edge i = e := by
  induction p with
  | nil => simp [edgesList,length]
  | cons a he up t ih =>
      constructor
      · intro h
        rcases List.mem_cons.mp h with h | h
        · refine ⟨(0 : Fin (t.length+1)),?_⟩
          exact h.symm
        · obtain ⟨j,hj⟩ := ih.mp h
          exact ⟨j.succ,hj⟩
      · rintro ⟨i,hi⟩
        refine i.cases ?_ (fun j => ?_) hi
        · intro h
          exact List.mem_cons.mpr (Or.inl h.symm)
        · intro h
          exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨j,h⟩))

@[simp] theorem path_edges [DecidableEq E] (p : Ramp G r x y) (hne : x ≠ y) :
    (p.toPath hne).edges = p.support := by
  ext e
  rw [(p.toPath hne).mem_edges, support, List.mem_toFinset,mem_list_iff]
  rfl

theorem ends_ge (p : Ramp G r x y) (i : Fin (p.length+1)) : r (p.vertex i) ≤ r y := by
  simpa [Function.comp_def] using p.vertex_ordered.monotone (Fin.le_last i)

theorem support_same [DecidableEq E] (p : Ramp G r x x) : p.support = ∅ := by
  cases p with
  | nil => exact rfl
  | cons e h up t =>
      have he := t.starts_le (Fin.last t.length)
      rw [t.last] at he
      exact False.elim ((not_lt_of_ge he) up)

theorem edges_bounds [DecidableEq E] (p : Ramp G r x y) (e : E) (he : e ∈ p.support) :
    (r x ≤ r (G.ends e).1 ∧ r (G.ends e).1 ≤ r y) ∧
    (r x ≤ r (G.ends e).2 ∧ r (G.ends e).2 ≤ r y) ∧
    r (G.ends e).1 ≠ r (G.ends e).2 := by
  obtain ⟨i,hi⟩ := (p.mem_list_iff e).mp (List.mem_toFinset.mp he)
  subst e
  have ha := p.joins i
  have hs : r (p.vertex i.castSucc) < r (p.vertex i.succ) :=
    p.vertex_ordered Fin.castSucc_lt_succ
  rcases ha with ha | ha <;> rw [ha]
  · exact ⟨⟨p.starts_le _,p.ends_ge _⟩,⟨p.starts_le _,p.ends_ge _⟩,ne_of_lt hs⟩
  · exact ⟨⟨p.starts_le _,p.ends_ge _⟩,⟨p.starts_le _,p.ends_ge _⟩,ne_of_gt hs⟩

theorem append_support_disjoint [DecidableEq E] (p : Ramp G r x y) (q : Ramp G r y z) :
    Disjoint p.support q.support := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨⟨_,h₂⟩,⟨_,h₄⟩,hne⟩ := p.edges_bounds e he
  obtain ⟨⟨h₁,_⟩,⟨h₃,_⟩,_⟩ := q.edges_bounds e hf
  exact hne ((le_antisymm h₂ h₁).trans (le_antisymm h₄ h₃).symm)

theorem indicator_append [DecidableEq E] (p : Ramp G r x y) (q : Ramp G r y z) :
    BinaryCycles.indicator (p.append q).support =
      BinaryCycles.indicator p.support + BinaryCycles.indicator q.support := by
  rw [append_support, BinaryCycles.indicator_union_disjoint (p.append_support_disjoint q)]

theorem indicator_cons [DecidableEq E] (e : E) (h : G.Joins e x y) (up : r x < r y)
    (q : Ramp G r y z) :
    BinaryCycles.indicator (Ramp.cons e h up q).support =
       Pi.single e 1 + BinaryCycles.indicator q.support := by
  have h₀ : (Ramp.cons e h up q) = (Ramp.cons e h up (.nil y)).append q := rfl
  rw [h₀, indicator_append, one_support]
  congr 1
  funext j
  by_cases hj : j = e <;> simp [BinaryCycles.indicator,hj]

end Ramp
end Kuratowski.Graph

namespace Kuratowski.BinaryCycles
open Graph
noncomputable section
universe u v
variable {V : Type u} {E : Type v} [DecidableEq E]
variable {G : Graph V E} (r : V → ℕ) (f : E)


/-- Two directed path constructions cancel the post and the edge f. -/
theorem directed_edge_charge (hf : (G.ends f).1 ≠ (G.ends f).2)
    (pre : ∀ v, Ramp G r (G.ends f).1 v) (post : ∀ v, Ramp G r v (G.ends f).2)
    (hp : ∀ v, f ∉ (pre v).support) (hq : ∀ v, f ∉ (post v).support)
    {u v : V} {e : E} (he : G.Joins e u v) (hu : r u < r v) (hfe : f ≠ e) :
    Pi.single e 1 + indicator (pre u).support + indicator (pre v).support ∈
      fixedEdgeCycles G f := by
  let P := (pre u).append (.cons e he hu (post v))
  let Q := (pre v).append (post v)
  have hP : f ∉ (P.toPath hf).edges := by
    rw [Ramp.path_edges]
    simp only [P,Ramp.append_support,Finset.mem_union,not_or]
    refine ⟨hp u,?_⟩
    change f ∉ ((Ramp.cons e he hu (.nil v)).append (post v)).support
    simp [Ramp.append_support, Ramp.one_support, hfe, hq v]
  have hQ : f ∉ (Q.toPath hf).edges := by simp [Q, hp v, hq v]
  have hm := two_alternate_paths_mem f (P.toPath hf) (Q.toPath hf) hP hQ
  rw [Ramp.path_edges,Ramp.path_edges] at hm
  have heq : indicator P.support + indicator Q.support =
      Pi.single e 1 + indicator (pre u).support + indicator (pre v).support := by
    simp only [P,Q,Ramp.indicator_append,Ramp.indicator_cons]
    have hz := TripodRank.add_self_char_two (indicator (post v).support)
    rw [show indicator (pre u).support + (Pi.single e 1 + indicator (post v).support) +
          (indicator (pre v).support + indicator (post v).support) =
          (Pi.single e 1 + indicator (pre u).support + indicator (pre v).support) +
          (indicator (post v).support + indicator (post v).support) by abel,
      hz,add_zero]
  rwa [heq] at hm

/-- A useful intermediate form of C3.2 with native paths. The only remaining structural
graph input is the st orientation/reachability, obtainable by an open-ear construction
in the fixed-edge graph. No externally supplied path-span hypothesis is used. -/
theorem fixedEdgeCycles_eq_cycle_of_ramps [DecidableEq V] [Fintype V] [Fintype E] (hf : (G.ends f).1 ≠ (G.ends f).2)
    (hr : ∀ e, r (G.ends e).1 ≠ r (G.ends e).2)
    (pre : ∀ v, Ramp G r (G.ends f).1 v) (post : ∀ v, Ramp G r v (G.ends f).2)
    (hp : ∀ v, f ∉ (pre v).support) (hq : ∀ v, f ∉ (post v).support) :
    fixedEdgeCycles G f = cycle G := by
  apply le_antisymm (fixedEdgeCycles_le G f)
  apply cycle_span_of_potential G (fun v => indicator (pre v).support)
  intro e
  by_cases h : e = f
  · subst e
    have hm := fixedEdgeCycles_mem f ((pre (G.ends f).2).toPath hf) (by rw [Ramp.path_edges]; exact hp _)
    rw [Ramp.path_edges,indicator_insert (hp (G.ends f).2)] at hm
    change Pi.single f 1 + indicator (pre (G.ends f).1).support + indicator (pre (G.ends f).2).support ∈ _
    rw [Ramp.support_same]
    have hz : indicator (∅ : Finset E) = (0 : E → F₂) := by funext j; simp [indicator]
    rw [hz,add_zero]
    exact hm
  · rcases lt_or_gt_of_ne (hr e) with hup|hdown
    · exact directed_edge_charge r f hf pre post hp hq (Or.inl rfl) hup (Ne.symm h)
    · have hcharge := directed_edge_charge r f hf pre post hp hq (Or.inr rfl) hdown (Ne.symm h)
      simpa only [add_assoc,add_comm (indicator (pre (G.ends e).1).support)
                                    (indicator (pre (G.ends e).2).support)] using hcharge

end
end Kuratowski.BinaryCycles
