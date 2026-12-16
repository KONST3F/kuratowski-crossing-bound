import Kuratowski.SequentialRetention
import Kuratowski.CoreBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A selected support-leg path and the other standard path on a
common old carrier. The case t<x≤v<u splits into alternating endpoints
when x<v and a genuinely concatenated old-mark join when x=v.
The charged edges are actual one-edge target legs, not abstract prices. -/
namespace Kuratowski.K33CommonCarrierSupport

open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}
open TwoPartWitness (OldVertex)

section ChosenLeg
variable {x u : V}

/-- Path data from a particular chosen support leg onward. The stem
may be the complete actual path from the support mark to the
interior endpoint of the charged visible leg. -/
structure Thread (G : Graph V E) (x u : V) where
  hinge : V
  stem : G.Path x hinge
  charged : E
  ends : G.Joins charged hinge u
  hingeNe : hinge≠u
  notInStem : charged∉stem.edges
  avoidTarget : ¬ stem.Interior u
  endpointNe : x≠u

namespace Thread
variable (T : Thread G x u)

theorem nonloop : (G.ends T.charged).1≠(G.ends T.charged).2 := by
  rcases T.ends with he|he
  · rw [he]; exact T.hingeNe
  · rw [he]; exact T.hingeNe.symm

def targetLeg : G.Path T.hinge u :=
  if he : G.ends T.charged=(T.hinge,u) then
    (G.oneEdge T.charged T.nonloop).relabelEnds (congrArg Prod.fst he) (congrArg Prod.snd he)
  else
    let hh := T.ends.resolve_left he
    (G.oneEdge T.charged T.nonloop).reverse.relabelEnds (congrArg Prod.snd hh) (congrArg Prod.fst hh)

theorem leg_edges : T.targetLeg.edges={T.charged} := by
  unfold targetLeg
  split
  · exact (G.oneEdge_edges T.charged T.nonloop)
  · exact ((G.oneEdge T.charged T.nonloop).reverse_edges).trans (G.oneEdge_edges T.charged T.nonloop)

theorem leg_noInterior (z : V) : ¬ T.targetLeg.Interior z := by
  unfold targetLeg
  split
  · exact G.oneEdge_noInterior T.charged T.nonloop z
  · exact fun h => G.oneEdge_noInterior T.charged T.nonloop z
      (((G.oneEdge T.charged T.nonloop).reverse_interior z).mp h)

theorem stem_meets_leg : T.stem.OnlyJoin T.targetLeg :=
  TwoPartWitness.onlyJoin_of_separate T.stem T.targetLeg T.endpointNe T.avoidTarget
    (T.leg_noInterior x) (fun z _ => T.leg_noInterior z)

theorem stem_leg_apart : Disjoint T.stem.edges T.targetLeg.edges := by
  rw [T.leg_edges]
  simp [T.notInStem]

def path : G.Path x u :=
  T.stem.appendDisjoint T.targetLeg T.stem_meets_leg T.stem_leg_apart

theorem path_edges : T.path.edges=T.stem.edges∪{T.charged} :=
  (T.stem.appendDisjoint_edges T.targetLeg T.stem_meets_leg T.stem_leg_apart).trans
    (congrArg (fun A : Finset E => T.stem.edges∪A) T.leg_edges)

theorem has_charged : T.charged∈T.path.edges := by
  rw [T.path_edges]
  exact Finset.mem_union.mpr (.inr (Finset.mem_singleton_self _))

theorem charged_at_target : G.Incident T.charged u := T.ends.incident_right

/-- The selected literal leg is recovered as the unique edge incident
with the target in the completed support (or standard) path. -/
theorem incident_at_target (e : E) (he : e∈T.path.edges) (hu : G.Incident e u) : e=T.charged := by
  rw [T.path_edges] at he
  rcases Finset.mem_union.mp he with hi|hr
  · obtain ⟨i,hi⟩ := T.stem.incident_vertex hi hu
    rcases T.stem.ends_or_interior i with h|h|h
    · rw [h,T.stem.first] at hi
      exact (T.endpointNe hi).elim
    · rw [h,T.stem.last] at hi
      exact (T.hingeNe hi).elim
    · exact (T.avoidTarget (Eq.mp (congrArg T.stem.Interior hi) h)).elim
  · exact Finset.mem_singleton.mp hr

end Thread
end ChosenLeg

section JoinedOldMark
variable {K : Kind} (D : Subdivision K.graph G) (j : K.Edge)
variable {l m r : Fin ((D.wire j).length+1)}

/-- The equality x=v retains a former old mark as a joining point of
the new route. It is allowed inside the removed interval, but cannot
appear elsewhere in an actual old subdivision. -/
theorem joined_at_old_mark (hl : l<m) (hr : m<r)
    (Q : G.Path ((D.wire j).vertex l) ((D.wire j).vertex m))
    (P : G.Path ((D.wire j).vertex m) ((D.wire j).vertex r))
    (qExt : ∀ x, Q.Interior x → ¬ OldVertex D x)
    (pExt : ∀ x, P.Interior x → ¬ OldVertex D x)
    (qOld : Disjoint D.edges Q.edges) (pOld : Disjoint D.edges P.edges)
    (qpE : Disjoint Q.edges P.edges) (qpI : ∀ x, Q.Interior x → ¬ P.Interior x) :
    ∃ B : Subdivision K.graph G, B.branch=D.branch ∧
      B.edges\D.edges=P.edges∪Q.edges := by
  let W := D.wire j
  have hj : Q.OnlyJoin P := TwoPartWitness.onlyJoin_of_separate Q P
    (fun h => (ne_of_lt (lt_trans hl hr)) (W.vertex.injective h))
    (fun h => qExt _ h ⟨j,r,rfl⟩) (fun h => pExt _ h ⟨j,l,rfl⟩) qpI
  let T := Q.appendDisjoint P hj qpE
  have hT : T.edges=P.edges∪Q.edges :=
    (Q.appendDisjoint_edges P hj qpE).trans (Finset.union_comm _ _)
  let cut := (W.slice l r (lt_trans hl hr)).edges
  have oldApart : Disjoint D.edges T.edges := by
    rw [hT]
    apply Finset.disjoint_left.mpr
    intro e he hf
    rcases Finset.mem_union.mp hf with h|h
    · exact Finset.disjoint_left.mp pOld he h
    · exact Finset.disjoint_left.mp qOld he h
  have lim : Disjoint (W.edges\cut) T.edges :=
    oldApart.mono (fun e he => (D.mem_edges e).mpr ⟨j,(Finset.mem_sdiff.mp he).1⟩)
      (fun _ h => h)
  have oldIndex : ∀ x, T.Interior x → ∀ i : Fin (W.length+1), W.vertex i=x →
      l.val < i.val ∧ i.val < r.val := by
    intro x h i he
    rcases (Q.appendDisjoint_interior P hj qpE x).mp h with hq|hM|hp
    · exact (qExt x hq ⟨j,i,he⟩).elim
    · have eq := W.vertex.injective (he.trans hM)
      subst i
      exact ⟨hl,hr⟩
    · exact (pExt x hp ⟨j,i,he⟩).elim
  obtain ⟨U,hUE,hUI⟩ := TwoPartWitness.splice_interval W (lt_trans hl hr) T lim oldIndex
  have mark_inside : W.Interior (W.vertex m) := by
    refine ⟨m,fun eq => ?_,fun eq => ?_,rfl⟩
    · have h : m.val=0 := congrArg Fin.val eq
      have hh : l.val < m.val := hl
      omega
    · have h : m.val=W.length := congrArg Fin.val eq
      have hh : m.val < r.val := hr
      have hR : r.val < W.length+1 := r.isLt
      omega
  let R (k : K.Edge) : G.Path (D.branch (K.graph.ends k).1) (D.branch (K.graph.ends k).2) :=
    if hk : k=j then hk.symm ▸ U else D.wire k
  let removed (k : K.Edge) : Finset E := if k=j then cut else ∅
  let added (k : K.Edge) : Finset E := if k=j then T.edges else ∅
  let extra (k : K.Edge) (x : V) : Prop :=
    k=j ∧ (Q.Interior x ∨ P.Interior x)
  have he (k : K.Edge) : (R k).edges=((D.wire k).edges\removed k)∪added k := by
    by_cases hk : k=j
    · subst k; simpa only [R,dite_eq_left rfl,removed,added,ite_true] using hUE
    · simp [R,hk,removed,added]
  have hi (k : K.Edge) (x : V) : (R k).Interior x → (D.wire k).Interior x ∨ extra k x := by
    by_cases hk : k=j
    · subst k
      intro hx
      rcases hUI x (by simpa only [R,dite_eq_left rfl] using hx) with ha|hb
      · exact .inl ha
      · rcases (Q.appendDisjoint_interior P hj qpE x).mp hb with hq|hM|hp
        · exact .inr ⟨rfl,.inl hq⟩
        · exact .inl (Eq.mp (congrArg W.Interior hM.symm) mark_inside)
        · exact .inr ⟨rfl,.inr hp⟩
    · intro hx
      exact .inl (by simpa only [R,dite_eq_right hk] using hx)
  obtain ⟨B,hbr,heB⟩ := TwoPartWitness.rebuild D R removed added extra he hi
    (fun _ x h => h.2.elim (qExt x) (pExt x))
    (fun _ _ h x h₁ h₂ => h (h₁.1.trans h₂.1.symm))
    (by intro k; by_cases h : k=j <;> simp [added,h,oldApart])
    (by intro k n h; by_cases hk : k=j <;> by_cases hn : n=j <;> simp_all [added])
  have allAdded : Finset.univ.biUnion added=T.edges := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k,_,he⟩
      by_cases hk : k=j
      · simpa only [added,ite_eq_left hk] using he
      · simp [added,hk] at he
    · exact fun h => ⟨j,Finset.mem_univ _,by simpa [added] using h⟩
  exact ⟨B,hbr,heB.trans (allAdded.trans hT)⟩

end JoinedOldMark

section PhysicalCharge
variable {K : Kind} {D C : Subdivision K.graph G}
variable {a b c d : V} {P : Thread G a b} {Q : Thread G c d}
variable {partP partQ : Finset E}

structure Ticket (D C : Subdivision K.graph G) (P : Thread G a b) (Q : Thread G c d)
    (partP partQ : Finset E) : Prop where
  branch : C.branch=D.branch
  exterior : C.edges\D.edges=P.path.edges∪Q.path.edges
  partFirst : (C.edges\D.edges)∩partP=P.path.edges
  partSecond : (C.edges\D.edges)∩partQ=Q.path.edges
  firstEdge : P.charged∈C.edges
  secondEdge : Q.charged∈C.edges
  distinct : P.charged≠Q.charged


theorem Ticket.decode_first (T : Ticket D C P Q partP partQ) (e : E) :
    e∈(C.edges\D.edges)∩partP ∧ G.Incident e b ↔ e=P.charged := by
  rw [T.partFirst]
  exact ⟨fun h => P.incident_at_target e h.1 h.2,fun h => h.symm ▸
    ⟨P.has_charged,P.charged_at_target⟩⟩

theorem Ticket.decode_second (T : Ticket D C P Q partP partQ) (e : E) :
    e∈(C.edges\D.edges)∩partQ ∧ G.Incident e d ↔ e=Q.charged := by
  rw [T.partSecond]
  exact ⟨fun h => Q.incident_at_target e h.1 h.2,fun h => h.symm ▸
    ⟨Q.has_charged,Q.charged_at_target⟩⟩

theorem Ticket.pays (T : Ticket D C P Q partP partQ) (w : E→ℕ) (positive : ∀ e∈C.edges, 1≤w e) :
    w P.charged*w Q.charged ≤ ∏ e ∈ C.edges, w e := by
  have hsub : ({P.charged,Q.charged} : Finset E) ⊆ C.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact T.firstEdge
    · rw [Finset.mem_singleton.mp h]
      exact T.secondEdge
  calc
    w P.charged*w Q.charged = ∏ e ∈ ({P.charged,Q.charged} : Finset E), w e := by
      simp [T.distinct]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub (fun e he _ => positive e he)

/-- A support choice can change the stem, but preserves the actual charged
target edge of a previous choice whenever their literal leg IDs agree. -/
theorem Ticket.same_charged_target (T : Ticket D C P Q partP partQ) {a' : V} (old : Thread G a' b)
    (h : old.charged=P.charged) : old.charged∈C.edges :=
  Eq.mp (congrArg (fun e : E => e∈C.edges) h.symm) T.firstEdge

end PhysicalCharge

section Main
variable (D : Subdivision Kind.K33.graph G) (j : Kind.K33.Edge)
variable {l m n r : Fin ((D.wire j).length+1)}

/-- Native §9.2 support case on one carrier. The order t<x≤v<u is
input from the contour argument; the result also covers u at an old
node. Q:t→v is the ordinary path and P:x→u the selected support path.
No crossing or order-calibration theorem is assumed here. -/
theorem common_mark_support
    (hl : l<m) (hm : m≤n) (hr : n<r)
    (P : Thread G ((D.wire j).vertex m) ((D.wire j).vertex r))
    (Q : Thread G ((D.wire j).vertex l) ((D.wire j).vertex n))
    (partP partQ : Finset E) (apart : Disjoint partP partQ)
    (pPart : P.path.edges⊆partP) (qPart : Q.path.edges⊆partQ)
    (pOld : Disjoint D.edges P.path.edges) (qOld : Disjoint D.edges Q.path.edges)
    (pExt : ∀ x, P.path.Interior x → ¬ OldVertex D x)
    (qExt : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (pqI : ∀ x, P.path.Interior x → ¬ Q.path.Interior x) :
    ∃ B : Subdivision Kind.K33.graph G, Ticket D B P Q partP partQ := by
  have pqE : Disjoint P.path.edges Q.path.edges := apart.mono pPart qPart
  have hw : ∃ C : Subdivision Kind.K33.graph G, C.branch=D.branch ∧
      C.edges\D.edges=P.path.edges∪Q.path.edges := by
    by_cases h : m=n
    · subst m
      exact joined_at_old_mark D j hl hr Q.path P.path qExt pExt qOld pOld pqE.symm
        (fun x hq hp => pqI x hp hq)
    · obtain ⟨C,hb,hf⟩ := TwoPartWitness.same_carrier_local_alternating D j hl
        (lt_of_le_of_ne hm h) hr Q.path P.path qOld pOld pqE.symm qExt pExt
        (fun x hq hp => pqI x hp hq)
      exact ⟨C,hb,hf.trans (Finset.union_comm _ _)⟩
  obtain ⟨B,hbr,he⟩ := hw
  let I : SequentialRetention.Interval D := ⟨j,l,n,lt_of_lt_of_le hl hm⟩
  obtain ⟨hp,hq⟩ := SequentialRetention.decode_two_parts (D:=D) (P:=P.path)
    I Q.path he partP partQ apart pPart qPart
  refine ⟨B,⟨hbr,he,hp,hq,?_,?_,?_⟩⟩
  · have hh : P.charged∈B.edges\D.edges :=
      Eq.mp (congrArg (fun A : Finset E => P.charged∈A) he.symm)
        (Finset.mem_union.mpr (.inl P.has_charged))
    exact (Finset.mem_sdiff.mp hh).1
  · have hh : Q.charged∈B.edges\D.edges :=
      Eq.mp (congrArg (fun A : Finset E => Q.charged∈A) he.symm)
        (Finset.mem_union.mpr (.inr Q.has_charged))
    exact (Finset.mem_sdiff.mp hh).1
  · intro h
    exact Finset.disjoint_left.mp apart (pPart P.has_charged)
      (Eq.mp (congrArg (fun e : E => e∈partQ) h.symm) (qPart Q.has_charged))

end Main

#print axioms Thread.path_edges
#print axioms Thread.incident_at_target
#print axioms joined_at_old_mark
#print axioms Ticket.decode_first
#print axioms Ticket.decode_second
#print axioms Ticket.pays
#print axioms Ticket.same_charged_target
#print axioms common_mark_support

end
end Kuratowski.K33CommonCarrierSupport
