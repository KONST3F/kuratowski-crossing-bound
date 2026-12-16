import Kuratowski.FixedTwoConnected

namespace Kuratowski.Graph
open scoped Classical BigOperators
open UnitRouting UnitRouting.Split
noncomputable section
universe u v
variable {V : Type u} {E : Type v} (G : Graph V E)

/-- Remove all edge identities outside S, leaving all ambient vertices. -/
def restrictEdges (S : Set E) : Graph V S := ⟨fun e => G.ends e.val⟩

namespace Path
variable {G} {s t : V} {S : Set E}

def forgetEdges (P : (G.restrictEdges S).Path s t) : G.Path s t where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := P.edge.trans (Function.Embedding.subtype _)
  first := P.first
  last := P.last
  adjacent := fun i => P.adjacent i

theorem forgetEdges_support (P : (G.restrictEdges S).Path s t) :
    ∀ e∈P.forgetEdges.edges, e∈S := by
  intro e he
  obtain ⟨i,hi⟩ := (P.forgetEdges.mem_edges e).mp he
  exact hi ▸ (P.edge i).property

def restrictNative (P : G.Path s t) (hP : ∀ e∈P.edges,e∈S) :
    (G.restrictEdges S).Path s t where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := ⟨fun i => ⟨P.edge i,hP _ ((P.mem_edges _).mpr ⟨i,rfl⟩)⟩,
    fun _i _j h => P.edge.injective (congrArg Subtype.val h)⟩
  first := P.first
  last := P.last
  adjacent := fun i => P.adjacent i

end Path

def edgeStep {a b : V} {e : E} (h : G.Joins e a b) : UWalk G a b :=
  let d := direction G e a
  let hk := direction_endpoints h
  (Walk.one d).reindex hk.1 hk.2

def Reached (a b : V) : Prop := Nonempty (UWalk G a b)

theorem reached_refl (a : V) : G.Reached a a := ⟨.nil _⟩

theorem reached_trans {a b c : V} (h : G.Reached a b) (h' : G.Reached b c) :
    G.Reached a c := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := h'
  exact ⟨p.append q⟩

theorem reached_step {a b : V} {e : E} (h : G.Joins e a b) : G.Reached a b :=
  ⟨G.edgeStep h⟩

theorem reached_of_path {a b : V} (P : G.Path a b) : G.Reached a b :=
  ⟨ofGraphPath P⟩

theorem reached_path {a b : V} (h : G.Reached a b) (hn : a≠b) : Nonempty (G.Path a b) := by
  obtain ⟨p⟩ := h
  obtain ⟨q,hq⟩ := p.exists_simple
  exact ⟨toGraphPath q hq hn⟩

theorem reached_endpoints_equiv (s : V) (e : E) :
    G.Reached s (G.ends e).1 ↔ G.Reached s (G.ends e).2 := by
  constructor
  · intro h
    exact G.reached_trans h (G.reached_step (e:=e) (Or.inl rfl))
  · intro h
    exact G.reached_trans h (G.reached_step (e:=e) (Or.inr rfl))

end
end Kuratowski.Graph

namespace Kuratowski.BinaryCycles
open scoped Classical BigOperators
noncomputable section
universe u v
variable {V : Type u} {E : Type v} (G : Graph V E)
variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

omit [DecidableEq E] [Fintype V] in
private theorem boundary_sum_cut (z : E → F₂) (A : Finset V) :
    (∑ u∈A,boundary G z u) =
      ∑ e, z e * ((if (G.ends e).1∈A then 1 else 0) + (if (G.ends e).2∈A then 1 else 0)) := by
  change (∑ u∈A, (∑ e, z e • edgeDir G e) u) = _
  rw [show (∑ u∈A, (∑ e, z e • edgeDir G e) u) =
      ∑ u∈A,∑ e, z e • edgeDir G e u by
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_apply]
    rfl,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  unfold edgeDir
  simp only [Pi.add_apply, Finset.sum_add_distrib, atom]
  have h (x : V) : (∑ u∈A, Pi.single x (1:F₂) u) = if x∈A then 1 else 0 := by
    simp [Pi.single_apply,Finset.sum_ite_eq']
  rw [h,h]

omit [DecidableEq E] in
/-- Every nonzero coordinate of a binary cycle is contained in an actual simple
cycle whose edges are all nonzero coordinates of the original cycle. -/
theorem supported_alternate (hG : G.Loopless) (z : E → F₂) (hz : z∈cycle G)
    (f : E) (hf : z f≠0) :
    ∃ P : G.Path (G.ends f).1 (G.ends f).2,
      f∉P.edges ∧ ∀ e∈P.edges,z e≠0 := by
  let S : Set E := {e | e≠f ∧ z e≠0}
  let H := G.restrictEdges S
  let s := (G.ends f).1
  let t := (G.ends f).2
  by_cases h : H.Reached s t
  · obtain ⟨Q⟩ := H.reached_path h (hG f)
    have hc := Q.forgetEdges_support
    exact ⟨Q.forgetEdges,fun h => (hc f h).1 rfl,fun e he => (hc e he).2⟩
  let A : Finset V := Finset.univ.filter (fun u => H.Reached s u)
  have hs : s∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.reached_refl s⟩
  have ht : t∉A := fun hh => h (Finset.mem_filter.mp hh).2
  have Hterm (e : E) (he : e≠f) :
      z e * ((if (G.ends e).1∈A then 1 else 0) + (if (G.ends e).2∈A then 1 else 0)) = 0 := by
    by_cases hz : z e=0
    · simp [hz]
    have hS : e∈S := ⟨he,hz⟩
    have hh := H.reached_endpoints_equiv s ⟨e,hS⟩
    have hm : (G.ends e).1∈A ↔ (G.ends e).2∈A := by simpa [A,H,Graph.restrictEdges] using hh
    by_cases hm' : (G.ends e).1∈A
    · simp [hm',hm.mp hm',TripodRank.add_self_char_two]
    · have hnot : (G.ends e).2∉A := fun hh => hm' (hm.mpr hh)
      simp [hm',hnot]
  have hcut := boundary_sum_cut G z A
  have hzb : boundary G z=0 := hz
  rw [hzb] at hcut
  simp only [Pi.zero_apply,Finset.sum_const_zero] at hcut
  rw [Finset.sum_eq_single f] at hcut
  · change (0:F₂) = z f * ((if s∈A then 1 else 0) + (if t∈A then 1 else 0)) at hcut
    exact (hf (by simpa [hs,ht] using hcut.symm)).elim
  · intro e _ he
    exact Hterm e he
  · simp

def simpleCycleRows : Set (E → F₂) :=
  {z | ∃ (f : E) (P : G.Path (G.ends f).1 (G.ends f).2), f∉P.edges ∧
    z=indicator (insert f P.edges)}

theorem f2_ne_zero_is_one (x : F₂) (h : x≠0) : x=1 := by
  have ht := ZMod.val_lt x
  have h₀ : x.val≠0 := fun hh => h (ZMod.val_injective 2 (hh.trans ZMod.val_zero.symm))
  exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)

private theorem cycle_span_support (hG : G.Loopless) (z : E → F₂) (hz : z∈cycle G)
    (n : ℕ) (hn : (Finset.univ.filter (fun e => z e≠0)).card ≤ n) :
    z∈Submodule.span F₂ (simpleCycleRows G) := by
  induction n generalizing z with
  | zero =>
    have he : z=0 := by
      funext e
      by_contra hf
      have hh : e∈Finset.univ.filter (fun e => z e≠0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
      exact (Nat.not_lt_zero 0) (lt_of_lt_of_le (Finset.card_pos.mpr ⟨e,hh⟩) hn)
    rw [he]
    exact Submodule.zero_mem _
  | succ n ih =>
    by_cases hz0 : z=0
    · rw [hz0]
      exact Submodule.zero_mem _
    obtain ⟨f,hf⟩ : ∃ f, z f≠0 := by
      by_contra hn
      apply hz0
      funext e
      exact not_not.mp (fun h => hn ⟨e,h⟩)
    obtain ⟨P,hP,hValid⟩ := supported_alternate G hG z hz f hf
    let y := indicator (insert f P.edges)
    have hy : y∈cycle G := cycle_close P hP
    have hym : y∈Submodule.span F₂ (simpleCycleRows G) :=
      Submodule.subset_span ⟨f,P,hP,rfl⟩
    have hn' : (Finset.univ.filter (fun e => (z+y) e≠0)).card ≤ n := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro e he
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro he0
        have hno : e∉insert f P.edges := by
          intro h
          rcases Finset.mem_insert.mp h with rfl|h
          · exact hf he0
          · exact hValid _ h he0
        have hey : y e=0 := by simp [y,indicator,hno]
        exact ((Finset.mem_filter.mp he).2) (by simp [he0,hey])
      · intro he
        have hyes : f∈Finset.univ.filter (fun e => z e≠0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
        have hno : (z+y) f=0 := by
          have hey : y f=1 := by simp [y,indicator]
          change z f+y f=0
          rw [f2_ne_zero_is_one (z f) hf,hey,TripodRank.add_self_char_two]
        have hh : f∈Finset.univ.filter (fun e => (z+y) e≠0) := he.symm ▸ hyes
        exact (Finset.mem_filter.mp hh).2 hno
    have hs := ih (z+y) ((cycle G).add_mem hz hy) hn'
    have hsz := (Submodule.span F₂ (simpleCycleRows G)).add_mem hs hym
    rwa [add_assoc,TripodRank.add_self_char_two,add_zero] at hsz

theorem all_simple_cycles_span (hG : G.Loopless) :
    Submodule.span F₂ (simpleCycleRows G) = cycle G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨e,P,hP,rfl⟩
    exact cycle_close P hP
  · intro z hz
    exact cycle_span_support G hG z hz _ le_rfl

end
end Kuratowski.BinaryCycles

#print axioms Kuratowski.BinaryCycles.supported_alternate
#print axioms Kuratowski.BinaryCycles.all_simple_cycles_span

