import K33NativeCut
import K33TripodLedger
import Kuratowski.K33CommonCarrierSupport

/-! A nonlocal common-mark tripod continuation for K₃,₃.
The first mixed part uses a tripod at a,c,t with t strictly on cb.
Its center replaces b. The second physical path t→s, with s on ad,
is inserted between disjoint carriers after relabeling the first witness.
The chosen compressed variant deletes only rd, not any tripod arm. -/
namespace Kuratowski.K33CommonMarkTripod

open K33Tripod (Core)
open TwoPartWitness (OldVertex)
open K33Attachments
open K33NativeCut
open K33Attachments.AddExternal (OldE)
open K33CommonCarrierSupport (Thread)
set_option backward.isDefEq.respectTransparency false

local instance : DecidableEq Kind.K33.Edge := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))

private theorem zero_retains_exact : ∀ e : OldE .disjoint,
    used .disjoint (zeroChoice .disjoint) e.val.val ↔ owner e≠(0,1) := by
  decide +kernel

open Classical
open scoped BigOperators
noncomputable section
universe u v
variable {V₀ : Type u} {F₀ : Type v} {G : Graph V₀ F₀}

section NativeSecond
variable {B : Core (G:=G)} (M : Marks B .disjoint)
variable (P : G.Path M.start M.finish) (h : M.ExteriorOf P)

def secondWitness : Core (G:=G) := Expanded.witness (M.attachment P h) (zeroChoice .disjoint)

theorem second_support :
    (secondWitness M P h).edges=(B.edges\(B.wire (0,1)).edges)∪P.edges := by
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,hje⟩ := (Expanded.support_exact (M.attachment P h) (zeroChoice .disjoint) e).mp he
    by_cases hjold : old .disjoint j.val.1 j.val.2=true
    · have hJ : e∈(M.wire ⟨j,hjold⟩).edges := by
        change e∈(K33Attachments.AddExternal.withExternalWire M.cutCore P j).edges at hje
        rwa [K33Attachments.AddExternal.wire_old M.cutCore P j hjold] at hje
      have hje' := M.wire_orig_mem ⟨j,hjold⟩ hJ
      have keep : owner (⟨j,hjold⟩ : OldE .disjoint) ≠ (0,1) :=
        (zero_retains_exact ⟨j,hjold⟩).mp hj
      exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
        ⟨(B.mem_edges e).mpr ⟨owner ⟨j,hjold⟩,hje'⟩,
          fun hf => Finset.disjoint_left.mp (B.edge_disjoint _ _ keep) hje' hf⟩))
    · have hjpath : j=exactPath .disjoint :=
        (external_eq_path .disjoint j).mp (Bool.eq_false_iff.mpr hjold)
      subst j
      rw [M.attachment_path_edges P h] at hje
      exact Finset.mem_union.mpr (.inr hje)
  · intro he
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨he,hno⟩ := Finset.mem_sdiff.mp he
      obtain ⟨k,hk⟩ := (B.mem_edges e).mp he
      have hk' : k≠(0,1) := fun eq => hno (eq ▸ hk)
      obtain ⟨j,howner,hactual⟩ := M.native_piece_for_edge hk
      have keep : owner j≠(0,1) := howner.symm ▸ hk'
      exact Expanded.retains (M.attachment P h) (zeroChoice .disjoint)
        ((zero_retains_exact j).mpr keep) (M.attachment_piece_mem P h hactual)
    · exact ((M.native_witness_exterior P h (zeroChoice .disjoint) e).mpr he).1

end NativeSecond

/-- B's new left labels (0,1,2) denote the old left labels (2,0,1). -/
def cycleLeft (i : Fin 3) : Fin 3 := (i+2)
private theorem cycleLeft_inj : Function.Injective cycleLeft := by
  change ∀ x y, cycleLeft x=cycleLeft y → x=y
  decide +kernel
private theorem cycleLeft_surj : ∀ x, ∃ y, cycleLeft y=x := by decide +kernel

def leftRotate (n : Kind.K33.Vertex) : Kind.K33.Vertex :=
  Sum.elim (fun i => Sum.inl (cycleLeft i)) Sum.inr n

theorem leftRotate_inj : Function.Injective leftRotate := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (cycleLeft_inj (Sum.inl.inj h))
  · cases h
  · cases h
  · exact h

def edgeRotate (e : Kind.K33.Edge) : Kind.K33.Edge := (cycleLeft e.1,e.2)

theorem edgeRotate_inj : Function.Injective edgeRotate := by
  intro i j h
  have hh := congrArg (fun j : Kind.K33.Edge => j.2) h
  exact Prod.ext (cycleLeft_inj (congrArg Prod.fst h)) hh

def rotate (B : Core (G:=G)) : Core (G:=G) where
  branch := ⟨fun n => B.branch (leftRotate n),B.branch.injective.comp leftRotate_inj⟩
  wire := fun e => B.wire (edgeRotate e)
  interior_avoids_branch := fun e n => B.interior_avoids_branch (edgeRotate e) (leftRotate n)
  internal_disjoint := fun e f h => B.internal_disjoint (edgeRotate e) (edgeRotate f) (fun h' => h (edgeRotate_inj h'))
  edge_disjoint := fun e f h => B.edge_disjoint (edgeRotate e) (edgeRotate f) (fun h' => h (edgeRotate_inj h'))

theorem rotate_edges (B : Core (G:=G)) : (rotate B).edges=B.edges := by
  ext e
  rw [Subdivision.mem_edges,Subdivision.mem_edges]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨edgeRotate j,hj⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := cycleLeft_surj j.1
    have eq : edgeRotate (i,j.2)=j := Prod.ext hi rfl
    exact ⟨(i,j.2),eq.symm ▸ hj⟩

structure MarksOnOld (D : Core (G:=G)) where
  t : Fin ((D.wire (1,0)).length+1)
  s : Fin ((D.wire (0,1)).length+1)
  tPos : 0<t.val
  tLast : t.val<(D.wire (1,0)).length
  sPos : 0<s.val
  sLast : s.val<(D.wire (0,1)).length

namespace MarksOnOld
variable {D : Core (G:=G)} (L : MarksOnOld D)

def tVertex : V₀ := (D.wire (1,0)).vertex L.t
def sVertex : V₀ := (D.wire (0,1)).vertex L.s

/-- Leaves 0 and 1 are the same-class node targets a,c; 2 is the anchor mark t. -/
def leaf (i : Fin 3) : V₀ := if i=2 then L.tVertex else D.branch (.inl i)

theorem leaf_plain (i : Fin 3) (hne : i≠2) : L.leaf i=D.branch (.inl i) := by
  unfold leaf
  rw [ite_eq_right hne]

theorem leaf_mark : L.leaf 2=L.tVertex := by
  unfold leaf
  rw [ite_eq_left rfl]

def tail : K33Tripod.Tail.OldTail D 0 2 (L.leaf 2) :=
  L.leaf_mark.symm ▸ K33Tripod.Mixed.markedTail D 0 2 1 L.t L.tPos L.tLast

variable {middle : V₀} (T : Tripod G L.leaf middle) (h : K33Tripod.Exterior.BetweenCore D T)

def first : Core (G:=G) := K33Tripod.Tail.witness T L.tail h L.leaf_plain
def firstRotated : Core (G:=G) := rotate (L.first T h)

theorem first_trace : (L.firstRotated T h).edges\D.edges=T.trace := by
  ext e
  change e∈(rotate (L.first T h)).edges\D.edges ↔ _
  rw [rotate_edges,Finset.mem_sdiff]
  exact K33Tripod.Tail.exterior_exact T L.tail h L.leaf_plain e

theorem dropped_is_old :
    ((L.firstRotated T h).wire (0,1)).edges=(D.wire (2,1)).edges := by
  change ((K33Tripod.Tail.column T L.tail h L.leaf_plain).wire (2,1)).edges=_
  exact (K33Tripod.Tail.column T L.tail h L.leaf_plain).wire_kept_edges
    (by intro eq; have e := congrArg Fin.val eq; change 1=0 at e; omega)

theorem mark_t : ((L.firstRotated T h).wire (0,0)).Interior L.tVertex := by
  change ((K33Tripod.Tail.column T L.tail h L.leaf_plain).wire (2,0)).Interior L.tVertex
  apply ((K33Tripod.Tail.column T L.tail h L.leaf_plain).wire_spoke_interior
    (k:=(2,0)) rfl _).mpr
  exact (K33Tripod.Tail.spoke_interior_exact T L.tail h L.leaf_plain 2 _).mpr
    (.inr ⟨rfl,.inr L.leaf_mark.symm⟩)

theorem mark_s : ((L.firstRotated T h).wire (1,1)).Interior L.sVertex := by
  change ((K33Tripod.Tail.column T L.tail h L.leaf_plain).wire (0,1)).Interior L.sVertex
  apply ((K33Tripod.Tail.column T L.tail h L.leaf_plain).wire_kept_interior
    (k:=(0,1)) (by intro eq; have e := congrArg Fin.val eq; change 1=0 at e; omega) _).mpr
  exact K33Tripod.Mixed.mark_interior D 1 0 L.s L.sPos L.sLast

/-- The selected two marks are actual strict interior positions on the
relabelled new first witness. No synthetic marks encode the old geometry. -/
theorem native_marks :
    ∃ M : Marks (L.firstRotated T h) .disjoint, M.start=L.tVertex ∧ M.finish=L.sVertex := by
  obtain ⟨p,hp0,hpL,ht⟩ := L.mark_t T h
  obtain ⟨q,hq0,hqL,hs⟩ := L.mark_s T h
  let M : Marks (L.firstRotated T h) .disjoint :=
    { p := p
      q := q
      p_pos := Nat.pos_of_ne_zero (fun eq => hp0 (Fin.ext eq))
      p_lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => hpL (Fin.ext eq))
      q_pos := fun _ => Nat.pos_of_ne_zero (fun eq => hq0 (Fin.ext eq))
      q_lt := fun _ => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) (fun eq => hqL (Fin.ext eq)) }
  exact ⟨M,ht,hs⟩


theorem first_vertex (x : V₀) (hx : OldVertex (L.firstRotated T h) x) :
    OldVertex D x ∨ ∃ (i : Fin 3) (j : Fin ((T.arm i).length+1)), (T.arm i).vertex j=x := by
  obtain ⟨e,he,hin⟩ := (SequentialRetention.vertex_iff_incident _ x).mp hx
  by_cases hd : e∈D.edges
  · exact .inl ((SequentialRetention.vertex_iff_incident D x).mpr ⟨e,hd,hin⟩)
  · have ht : e∈T.trace := Eq.mp (congrArg (fun A : Finset F₀ => e∈A) (L.first_trace T h))
        (Finset.mem_sdiff.mpr ⟨he,hd⟩)
    obtain ⟨i,hi⟩ := (T.mem_trace e).mp ht
    exact .inr ⟨i,(T.arm i).incident_vertex hi hin⟩

theorem pair_graph_support (Q : Thread G L.tVertex L.sVertex)
    (qOld : Disjoint D.edges Q.path.edges) (splitTrace : Disjoint T.trace Q.path.edges)
    (qAwayOld : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (qAwayArms : ∀ x, Q.path.Interior x → ∀ i j, (T.arm i).vertex j≠x) :
    ∃ B : Core (G:=G), B.edges=((L.firstRotated T h).edges\(D.wire (2,1)).edges)∪Q.path.edges ∧
      B.edges\D.edges=T.trace∪Q.path.edges := by
  obtain ⟨M,ht,hs⟩ := L.native_marks T h
  let P := Q.path.relabelEnds ht.symm hs.symm
  have hc : M.ExteriorOf P := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro e he hp
      have hh : e∈Q.path.edges := hp
      by_cases hd : e∈D.edges
      · exact Finset.disjoint_left.mp qOld hd hh
      · have ht : e∈T.trace := Eq.mp (congrArg (fun A : Finset F₀ => e∈A) (L.first_trace T h))
            (Finset.mem_sdiff.mpr ⟨he,hd⟩)
        exact Finset.disjoint_left.mp splitTrace ht hh
    · intro x hx k i he
      have hx' : Q.path.Interior x := hx
      rcases L.first_vertex T h x ⟨k,i,he⟩ with ho|⟨j,l,hl⟩
      · exact qAwayOld x hx' ho
      · exact qAwayArms x hx' j l hl
  let B := secondWitness M P hc
  have he : B.edges=((L.firstRotated T h).edges\(D.wire (2,1)).edges)∪Q.path.edges :=
    (second_support M P hc).trans
      (congrArg (fun S : Finset F₀ => ((L.firstRotated T h).edges\S)∪Q.path.edges) (L.dropped_is_old T h))
  refine ⟨B,he,?_⟩
  ext e
  rw [he,Finset.mem_sdiff,Finset.mem_union,Finset.mem_union]
  constructor
  · rintro ⟨hb|hq,hn⟩
    · exact .inl (Eq.mp (congrArg (fun A : Finset F₀ => e∈A) (L.first_trace T h))
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,hn⟩))
    · exact .inr hq
  · rintro (ht|hq)
    · have hT : e∈(L.firstRotated T h).edges\D.edges :=
        Eq.mp (congrArg (fun A : Finset F₀ => e∈A) (L.first_trace T h).symm) ht
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hT
      exact ⟨.inl (Finset.mem_sdiff.mpr ⟨he,fun h => hn ((D.mem_edges e).mpr ⟨(2,1),h⟩)⟩),hn⟩
    · exact ⟨.inr hq,fun he => Finset.disjoint_left.mp qOld he hq⟩

end MarksOnOld

section PhysicalLegs
variable {leaf : Fin 3→V₀} {z : V₀} (T : Tripod G leaf z)

/-- The literal edge used to enter this part at its labeled leaf. -/
def entrance (i : Fin 3) : F₀ := (T.arm i).edge (T.arm i).firstIndex

theorem entrance_in_arm (i : Fin 3) : entrance T i∈(T.arm i).edges :=
  ((T.arm i).mem_edges _).mpr ⟨_,rfl⟩

theorem entrance_in_trace (i : Fin 3) : entrance T i∈T.trace :=
  T.arm_in_trace i (entrance_in_arm T i)

theorem entrance_incident (i : Fin 3) : G.Incident (entrance T i) (leaf i) :=
  Eq.mp (congrArg (G.Incident (entrance T i)) (T.arm i).firstIndex_first)
    ((T.arm i).adjacent (T.arm i).firstIndex).incident_left

theorem entrance_recovered (i : Fin 3) (e : F₀) (he : e∈T.trace)
    (hin : G.Incident e (leaf i)) : e=entrance T i := by
  obtain ⟨j,hj⟩ := (T.mem_trace e).mp he
  by_cases eq : i=j
  · subst j
    exact (T.arm i).initial_incident_unique hj (entrance_in_arm T i) hin (entrance_incident T i)
  · obtain ⟨k,hk⟩ := (T.arm j).incident_vertex hj hin
    have eqL := (T.onlyCenter i j eq 0 k ((T.arm i).first.trans hk.symm)).1
    have hn : 0=(T.arm i).length := congrArg Fin.val eqL
    have hp := (T.arm i).positive
    omega

end PhysicalLegs

section Ticket
variable {D B : Core (G:=G)} {L : MarksOnOld D}
variable {z : V₀} {T : Tripod G L.leaf z} {Q : Thread G L.tVertex L.sVertex}
variable {partT partQ : Finset F₀}

structure PaidTripod {D : Core (G:=G)} (L : MarksOnOld D)
    (B : Core (G:=G)) (T : Tripod G L.leaf z) (Q : Thread G L.tVertex L.sVertex)
    (partT partQ : Finset F₀) : Prop where
  exterior : B.edges\D.edges=T.trace∪Q.path.edges
  tripodPart : (B.edges\D.edges)∩partT=T.trace
  threadPart : (B.edges\D.edges)∩partQ=Q.path.edges
  firstEntrances : ∀ i : Fin 3, entrance T i∈B.edges
  otherCharged : Q.charged∈B.edges
  distinct : ∀ i : Fin 3, entrance T i≠Q.charged

theorem PaidTripod.decode_entrance (S : PaidTripod L B T Q partT partQ) (i : Fin 3) (e : F₀) :
    e∈(B.edges\D.edges)∩partT ∧ G.Incident e (L.leaf i) ↔ e=entrance T i := by
  rw [S.tripodPart]
  exact ⟨fun h => entrance_recovered T i e h.1 h.2,fun h => h.symm ▸
    ⟨entrance_in_trace T i,entrance_incident T i⟩⟩

theorem PaidTripod.decode_second (S : PaidTripod L B T Q partT partQ) (e : F₀) :
    e∈(B.edges\D.edges)∩partQ ∧ G.Incident e L.sVertex ↔ e=Q.charged := by
  rw [S.threadPart]
  exact ⟨fun h => Q.incident_at_target e h.1 h.2,fun h => h.symm ▸
    ⟨Q.has_charged,Q.charged_at_target⟩⟩

theorem PaidTripod.decode_route (S : PaidTripod L B T Q partT partQ)
    {i j : Fin 3} (hne : i≠j) (R : G.Path (L.leaf i) (L.leaf j))
    (inside : R.edges ⊆ (B.edges\D.edges)∩partT) :
    R.edges=(T.between hne).edges :=
  T.decode_unique hne R (fun e he => Eq.mp (congrArg (fun U : Finset F₀ => e∈U) S.tripodPart) (inside he))

/-- The nonlocal mixed/mixed common-mark witness with both charged legs
and all of the actual third entrance leg. The inputs mention only the
original graph, the specified marks, and the two physical parts. -/
theorem common_mark_tripod
    (here : K33Tripod.Exterior.BetweenCore D T)
    (split : Disjoint partT partQ) (tSide : T.trace⊆partT) (qSide : Q.path.edges⊆partQ)
    (qOld : Disjoint D.edges Q.path.edges)
    (qAwayOld : ∀ x, Q.path.Interior x → ¬ OldVertex D x)
    (qAwayArms : ∀ x, Q.path.Interior x → ∀ i j, (T.arm i).vertex j≠x) :
    ∃ B : Core (G:=G), PaidTripod L B T Q partT partQ ∧
      B.edges=((L.firstRotated T here).edges\(D.wire (2,1)).edges)∪Q.path.edges := by
  obtain ⟨B,hOld,hExt⟩ := L.pair_graph_support T here Q qOld (split.mono tSide qSide)
    qAwayOld qAwayArms
  refine ⟨B,⟨hExt,?_,?_,?_,?_,?_⟩,hOld⟩
  · rw [hExt]
    ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inl h,tSide h⟩⟩
    rintro ⟨ht|hq,ha⟩
    · exact ht
    · exact (Finset.disjoint_left.mp split ha (qSide hq)).elim
  · rw [hExt]
    ext e
    rw [Finset.mem_inter,Finset.mem_union]
    refine ⟨?_,fun h => ⟨.inr h,qSide h⟩⟩
    rintro ⟨ht|hq,ha⟩
    · exact (Finset.disjoint_left.mp split (tSide ht) ha).elim
    · exact hq
  · intro i
    exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => entrance T i∈S) hExt.symm)
      (Finset.mem_union.mpr (.inl (entrance_in_trace T i))))).1
  · exact (Finset.mem_sdiff.mp (Eq.mp
      (congrArg (fun S : Finset F₀ => Q.charged∈S) hExt.symm)
      (Finset.mem_union.mpr (.inr Q.has_charged)))).1
  · intro i h
    exact Finset.disjoint_left.mp split (tSide (entrance_in_trace T i))
      (Eq.mp (congrArg (fun x : F₀ => x∈partQ) h.symm) (qSide Q.has_charged))

theorem PaidTripod.tariff (S : PaidTripod L B T Q partT partQ) (w : F₀→ℕ)
    (positive : ∀ e∈B.edges, 1≤w e) (i : Fin 3) : w (entrance T i)*w Q.charged ≤ ∏ e ∈ B.edges, w e := by
  have hh : ({entrance T i,Q.charged} : Finset F₀)⊆B.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|hs
    · exact S.firstEntrances i
    · rw [Finset.mem_singleton.mp hs]
      exact S.otherCharged
  calc
    w (entrance T i)*w Q.charged = ∏ e ∈ ({entrance T i,Q.charged}:Finset F₀), w e := by
      simp [S.distinct i]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hh (fun e he _ => positive e he)

end Ticket

#print axioms second_support
#print axioms rotate_edges
#print axioms MarksOnOld.native_marks
#print axioms MarksOnOld.pair_graph_support
#print axioms entrance_recovered
#print axioms PaidTripod.decode_entrance
#print axioms PaidTripod.decode_second
#print axioms PaidTripod.decode_route
#print axioms common_mark_tripod
#print axioms PaidTripod.tariff

end
end Kuratowski.K33CommonMarkTripod
