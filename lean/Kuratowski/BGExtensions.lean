import Kuratowski.BGPrototype

namespace Kuratowski.UnitRouting.Stage

universe u v
open Split
variable {V : Type u} {E : Type v}

section
variable [DecidableEq E] {G : Graph V E} {S : Finset E}

theorem prototype_isSimple (L : EarLink G S) (hG : G.IsSimple) :
    (prototype G S L).IsSimple := by
  constructor
  · intro e
    rcases e with e | ⟨e,b⟩ | ⟨⟩
    · simpa [prototype] using hG.1 e.1
    · cases b <;> simp [prototype]
    · cases L with
      | toOld p y h h' => simp [prototype,EarLink.ends]
      | toNew p q h h' => simpa [prototype,EarLink.ends] using h
  · intro ef ff h
    rcases ef with e | ⟨e,b⟩ | ⟨⟩ <;> rcases ff with f | ⟨f,c⟩ | ⟨⟩
    · have h' : G.Joins e.1 (G.ends f.1).1 (G.ends f.1).2 := by
        simp [Graph.Joins,prototype,Prod.mk.injEq] at h
        exact h.elim (fun h => Or.inl (Prod.ext h.1 h.2))
          (fun h => Or.inr (Prod.ext h.1 h.2))
      exact congrArg Sum.inl (Subtype.ext (hG.2 h'))
    · cases c <;> simp [Graph.Joins,prototype,Prod.mk.injEq] at h
    · cases L <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
    · cases b <;> simp [Graph.Joins,prototype,Prod.mk.injEq] at h
    · cases b <;> cases c
      · simp [Graph.Joins,prototype,Prod.mk.injEq] at h
        cases h.2
        rfl
      · simp [Graph.Joins,prototype,Prod.mk.injEq] at h
        cases h.2
        exact False.elim (hG.1 e.1 h.1)
      · simp [Graph.Joins,prototype,Prod.mk.injEq] at h
        cases h.1
        exact False.elim (hG.1 e.1 h.2.symm)
      · simp [Graph.Joins,prototype,Prod.mk.injEq] at h
        cases h.1
        rfl
    · cases L with
      | toOld p y hy only =>
        cases b <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
        · cases h.2
          exact False.elim (hy.1 h.1.symm)
        · cases h.1
          exact False.elim (hy.2 h.2.symm)
      | toNew p q hp only =>
        cases b <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
    · cases L <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
    · cases L with
      | toOld p y hy only =>
        cases c <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
        · cases h.1
          exact False.elim (hy.1 h.2)
        · cases h.1
          exact False.elim (hy.2 h.2)
      | toNew p q hp only =>
        cases c <;> simp [Graph.Joins,prototype,EarLink.ends,Prod.mk.injEq] at h
    · rfl

end

def tripodPrototype (G : Graph V E) (nb : Fin 3 ↪ V) :
    Graph (V ⊕ Unit) (E ⊕ Fin 3) where
  ends e := match e with
    | .inl e => (.inl (G.ends e).1,.inl (G.ends e).2)
    | .inr i => (.inr (),.inl (nb i))

@[simp] theorem tripod_old_edges (G : Graph V E) (nb : Fin 3 ↪ V) (e : E) :
    (tripodPrototype G nb).ends (.inl e) = (.inl (G.ends e).1,.inl (G.ends e).2) := rfl

@[simp] theorem tripod_spokes (G : Graph V E) (nb : Fin 3 ↪ V) (i : Fin 3) :
    (tripodPrototype G nb).ends (.inr i) = (.inr (),.inl (nb i)) := rfl

theorem tripodPrototype_isSimple (G : Graph V E) (nb : Fin 3 ↪ V) (hG : G.IsSimple) :
    (tripodPrototype G nb).IsSimple := by
  constructor
  · intro e
    rcases e with e | i
    · simpa [tripodPrototype] using hG.1 e
    · simp [tripodPrototype]
  · intro e f h
    rcases e with e | i <;> rcases f with f | j
    · have h' : G.Joins e (G.ends f).1 (G.ends f).2 := by
        simp [Graph.Joins,tripodPrototype,Prod.mk.injEq] at h
        exact h.elim (fun h => Or.inl (Prod.ext h.1 h.2))
          (fun h => Or.inr (Prod.ext h.1 h.2))
      exact congrArg Sum.inl (hG.2 h')
    · simp [Graph.Joins,tripodPrototype,Prod.mk.injEq] at h
    · simp [Graph.Joins,tripodPrototype,Prod.mk.injEq] at h
    · simp [Graph.Joins,tripodPrototype,Prod.mk.injEq] at h
      exact congrArg Sum.inr h

section
variable [DecidableEq V] [Fintype V]

theorem tripodPrototype_deletion_connectivity (G : Graph V E) (nb : Fin 3 ↪ V)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b)
    (D : Finset (V ⊕ Unit)) (hD : D.card<3) (a b : V ⊕ Unit) (ha : a∉D) (hb : b∉D) :
    ConnectsWithout (tripodPrototype G nb) D a b := by
  classical
  let X := (Finset.univ : Finset V).filter fun a => Sum.inl a∈D
  have hx (x : V) : x∈X ↔ Sum.inl x∈D := by simp [X]
  let f : V ↪ V ⊕ Unit := ⟨Sum.inl,Sum.inl_injective⟩
  have hsub : X.map f ⊆ D := by
    intro a ha'
    obtain ⟨x,hx',rfl⟩ := Finset.mem_map.mp ha'
    exact (hx x).mp hx'
  have hX : X.card<3 := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_map] at hh
    exact hh.trans_lt hD
  have old_conn (s t : V) (hs : Sum.inl s ∉D) (ht : Sum.inl t∉D) :
      AvoidRoute (tripodPrototype G nb) D (Sum.inl s) (Sum.inl t) := by
    rcases hc X hX s t (fun h => hs ((hx s).mp h)) (fun h => ht ((hx t).mp h)) with
        h | ⟨p,hp⟩
    · rw [h.1]
      exact avoidRoute_self ht
    · have hv (i : Fin (p.length+1)) : (Sum.inl (p.vertex i) : V ⊕ Unit)∉D :=
        fun h => hp i ((hx (p.vertex i)).mpr h)
      have hr := avoidRoute_array p.length (fun i => Sum.inl (p.vertex i)) hv
        (fun i => by
          have h : (tripodPrototype G nb).Joins (.inl (p.edge i))
            (Sum.inl (p.vertex i.castSucc)) (Sum.inl (p.vertex i.succ)) := by
            rcases p.adjacent i with h | h <;> simp [Graph.Joins,tripodPrototype,h]
          exact avoidRoute_edge h (hv i.castSucc) (hv i.succ))
      simpa only [p.first,p.last] using hr
  have hs : ∃ i : Fin 3, (Sum.inl (nb i) : V ⊕ Unit)∉D := by
    by_contra hn
    have hsub : (Finset.univ : Finset (Fin 3)).map (nb.trans f) ⊆ D := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      by_contra hh
      exact hn ⟨i,hh⟩
    have hh := Finset.card_le_card hsub
    simp at hh
    omega
  have to_old (a : V ⊕ Unit) (ha : a∉D) :
      ∃ s : V, Sum.inl s∉D ∧ AvoidRoute (tripodPrototype G nb) D a (Sum.inl s) := by
    rcases a with x | ⟨⟩
    · exact ⟨x,ha,avoidRoute_self ha⟩
    · obtain ⟨i,hi⟩ := hs
      have h : (tripodPrototype G nb).Joins (.inr i) (.inr ()) (.inl (nb i)) := Or.inl rfl
      exact ⟨_,hi,avoidRoute_edge h ha hi⟩
  obtain ⟨s,hs,hr⟩ := to_old a ha
  obtain ⟨t,ht,hq⟩ := to_old b hb
  exact avoidRoute_native (avoidRoute_trans (avoidRoute_trans hr (old_conn s t hs ht))
     (avoidRoute_symm hq))

omit [DecidableEq V] [Fintype V] in
theorem tripodPrototype_old_interior_arm (G : Graph V E) (nb : Fin 3 ↪ V) (U : Finset V)
    (h : ∃ i, nb i∈U) :
    ∃ (i : Fin 3), nb i∈U ∧
      (tripodPrototype G nb).Joins (.inr i) (.inr ()) (.inl (nb i)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi,Or.inl rfl⟩

end
#print axioms prototype_isSimple
#print axioms tripodPrototype_isSimple
#print axioms tripodPrototype_deletion_connectivity
#print axioms tripodPrototype_old_interior_arm

end Kuratowski.UnitRouting.Stage
