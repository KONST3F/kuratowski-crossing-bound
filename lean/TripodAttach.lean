import TripodDecode
import PathSlices

/-! Construct a tripod from a prescribed physical path and the first
meeting of the chosen third arm, retaining its actual first edge. -/
namespace Kuratowski.TripodAttach
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

def leaves (a b c : V) (i : Fin 3) : V :=
  if i=0 then a else if i=1 then b else c

def ArmMeet {a b z : V} (P : G.Path a z) (Q : G.Path b z) : Prop :=
  ∀ i j, P.vertex i=Q.vertex j → i=Fin.last P.length ∧ j=Fin.last Q.length

theorem flip_meet {a b z : V} {P : G.Path a z} {Q : G.Path b z}
    (h : ArmMeet P Q) : ArmMeet Q P :=
  fun i j he => ⟨(h j i he.symm).2,(h j i he.symm).1⟩

variable {a b c z : V} (A : G.Path a z) (B : G.Path b z) (C : G.Path c z)

def arm (i : Fin 3) : G.Path (leaves a b c i) z :=
  if hi : i=0 then A.relabelEnds (by simp [leaves,hi]) rfl
  else if hj : i=1 then B.relabelEnds (by simp [leaves,hj]) rfl
  else C.relabelEnds (by simp [leaves,hi,hj]) rfl

theorem arm0 : arm A B C 0 = A := by
  rw [arm,dite_eq_left rfl]
  cases A
  rfl

theorem arm1 : arm A B C 1 = B := by
  rw [arm,dite_eq_right (by decide : (1:Fin 3) ≠ 0),dite_eq_left rfl]
  cases B
  rfl

theorem arm2 : arm A B C 2 = C := by
  rw [arm,dite_eq_right (by decide : (2:Fin 3) ≠ 0),dite_eq_right (by decide : (2:Fin 3) ≠ 1)]
  cases C
  rfl

private theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hh : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  exact hh i

private theorem all_arm_meet (hab : ArmMeet A B) (hac : ArmMeet A C) (hbc : ArmMeet B C) :
    ∀ i j : Fin 3, i≠j → ArmMeet (arm A B C i) (arm A B C j) := by
  intro i j h
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> try contradiction
  all_goals
    simp only [arm0,arm1,arm2]
    first | exact hab | exact hac | exact hbc | exact flip_meet hab | exact flip_meet hac | exact flip_meet hbc

private theorem all_arm_disj (hab : Disjoint A.edges B.edges) (hac : Disjoint A.edges C.edges)
    (hbc : Disjoint B.edges C.edges) :
    ∀ i j : Fin 3, i≠j → Disjoint (arm A B C i).edges (arm A B C j).edges := by
  intro i j h
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> try contradiction
  all_goals
    simp only [arm0,arm1,arm2]
    first | exact hab | exact hac | exact hbc | exact hab.symm | exact hac.symm | exact hbc.symm

def pack (hab : ArmMeet A B) (hac : ArmMeet A C) (hbc : ArmMeet B C)
    (dab : Disjoint A.edges B.edges) (dac : Disjoint A.edges C.edges)
    (dbc : Disjoint B.edges C.edges) :
    Tripod G (leaves a b c) z where
  arm := arm A B C
  onlyCenter := all_arm_meet A B C hab hac hbc
  separated := all_arm_disj A B C dab dac dbc

theorem pack_trace (hab : ArmMeet A B) (hac : ArmMeet A C) (hbc : ArmMeet B C)
    (dab : Disjoint A.edges B.edges) (dac : Disjoint A.edges C.edges)
    (dbc : Disjoint B.edges C.edges) :
    (pack A B C hab hac hbc dab dac dbc).trace=A.edges ∪ B.edges ∪ C.edges := by
  ext e
  rw [Tripod.mem_trace,Finset.mem_union,Finset.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    change e∈(arm A B C i).edges at hi
    rcases cases3 i with rfl|rfl|rfl
    · exact .inl (.inl (by simpa only [arm0] using hi))
    · exact .inl (.inr (by simpa only [arm1] using hi))
    · exact .inr (by simpa only [arm2] using hi)
  · rintro ((hi|hi)|hi)
    · exact ⟨0,by change e∈(arm A B C 0).edges; rwa [arm0]⟩
    · exact ⟨1,by change e∈(arm A B C 1).edges; rwa [arm1]⟩
    · exact ⟨2,by change e∈(arm A B C 2).edges; rwa [arm2]⟩

variable (P : G.Path a b) (m : Fin (P.length+1))
variable (hp : 0 < m.val) (hl : m.val < P.length)

def firstArm (hp : 0 < m.val) : G.Path a (P.vertex m) :=
  (P.slice 0 m (show (0:Fin (P.length+1)) < m from hp)).relabelEnds P.first rfl

def secondArm (hl : m.val < P.length) : G.Path b (P.vertex m) :=
  (P.slice m (Fin.last P.length) (show m < Fin.last P.length from hl)).reverse.relabelEnds P.last rfl

include hp hl in
theorem first_second_meet : ArmMeet (firstArm P m hp) (secondArm P m hl) := by
  intro i j he
  change Fin (m.val+1) at i
  change Fin (P.length-m.val+1) at j
  change P.vertex (P.sliceVertexIndex 0 m i) =
    P.vertex (P.sliceVertexIndex m (Fin.last _) j.rev) at he
  have hh := congrArg Fin.val (P.vertex.injective he)
  change 0+i.val = m.val+(P.length-m.val+1-(j.val+1)) at hh
  have he := i.isLt
  have hf := j.isLt
  refine ⟨Fin.ext ?_,Fin.ext ?_⟩
  · change i.val=m.val
    omega
  · change j.val=P.length-m.val
    omega

include hp hl in
theorem first_second_disjoint : Disjoint (firstArm P m hp).edges (secondArm P m hl).edges := by
  change Disjoint (P.slice 0 m (show (0:Fin (P.length+1)) < m from hp)).edges
    (P.slice m (Fin.last _) (show m < Fin.last P.length from hl)).reverse.edges
  rw [Graph.Path.reverse_edges]
  exact P.adjacent_slices_edges_disjoint hp hl

include hp hl in
theorem first_second_edges : (firstArm P m hp).edges ∪ (secondArm P m hl).edges = P.edges := by
  change (P.slice 0 m (show (0:Fin (P.length+1)) < m from hp)).edges ∪
    (P.slice m (Fin.last _) (show m < Fin.last P.length from hl)).reverse.edges = P.edges
  rw [Graph.Path.reverse_edges,P.adjacent_slices_edges_union hp hl]
  exact P.full_slice_edges

variable (R : G.Path c (P.vertex m))

def FirstContact : Prop :=
  ∀ j : Fin (R.length+1), j≠Fin.last R.length →
    ∀ i : Fin (P.length+1), P.vertex i ≠ R.vertex j

theorem no_old_edge_r (h : FirstContact P m R) : Disjoint P.edges R.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨j,rfl⟩ := (R.mem_edges e).mp hf
  obtain ⟨i,hi⟩ := P.incident_vertex he (R.adjacent j).incident_left
  exact h j.castSucc (fun he => (Nat.ne_of_lt j.isLt) (congrArg Fin.val he)) i hi

include hp in
theorem first_third_meet (h : FirstContact P m R) : ArmMeet (firstArm P m hp) R := by
  intro i j he
  change Fin (m.val+1) at i
  change P.vertex (P.sliceVertexIndex 0 m i)=R.vertex j at he
  have hj : j=Fin.last R.length := by
    by_cases hj : j=Fin.last R.length
    · exact hj
    · exact False.elim (h j hj _ he)
  refine ⟨Fin.ext ?_,hj⟩
  rw [hj,R.last] at he
  change i.val=m.val
  have hh := congrArg Fin.val (P.vertex.injective he)
  change 0+i.val=m.val at hh
  omega

include hl in
theorem second_third_meet (h : FirstContact P m R) : ArmMeet (secondArm P m hl) R := by
  intro i j he
  change Fin (P.length-m.val+1) at i
  change P.vertex (P.sliceVertexIndex m (Fin.last _) i.rev)=R.vertex j at he
  have hj : j=Fin.last R.length := by
    by_cases hj : j=Fin.last R.length
    · exact hj
    · exact False.elim (h j hj _ he)
  refine ⟨Fin.ext ?_,hj⟩
  rw [hj,R.last] at he
  have hv := congrArg Fin.val (P.vertex.injective he)
  change m.val+(P.length-m.val+1-(i.val+1))=m.val at hv
  have hh := i.isLt
  have hll : m.val < P.length := hl
  change i.val=P.length-m.val
  omega

def tripod (hp : 0 < m.val) (hl : m.val < P.length) (h : FirstContact P m R) :
    Tripod G (leaves a b c) (P.vertex m) :=
  pack (firstArm P m hp) (secondArm P m hl) R
    (first_second_meet P m hp hl) (first_third_meet P m hp R h) (second_third_meet P m hl R h)
    (first_second_disjoint P m hp hl)
    ((no_old_edge_r P m R h).mono (by
      intro e he
      rw [← first_second_edges P m hp hl]
      exact Finset.mem_union_left _ he) (fun _ x => x))
    ((no_old_edge_r P m R h).mono (by
      intro e he
      rw [← first_second_edges P m hp hl]
      exact Finset.mem_union_right _ he) (fun _ x => x))

theorem tripod_trace (hp : 0 < m.val) (hl : m.val < P.length) (h : FirstContact P m R) :
    (tripod P m R hp hl h).trace=P.edges ∪ R.edges := by
  rw [tripod,pack_trace,first_second_edges]


private theorem least_nat {A : Nat → Prop} (n : Nat) (hn : A n) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m < n, A m
    · obtain ⟨m,hm,ha⟩ := h
      exact ih m hm ha
    · exact ⟨n,hn,fun k hk => by
        by_cases hh : n ≤ k
        · exact hh
        · exact False.elim (h ⟨k,by omega,hk⟩)⟩

/-- Cut the actual route starting with the chosen target leg at its first
meeting with the prescribed path. The whole prefix, including the first
physical edge, occurs in the resulting tripod. The two endpoints of the
prescribed path are excluded from the third route. -/
theorem first_contact_tripod {d : V} (Q : G.Path c d)
    (start_not_on : ∀ i, P.vertex i ≠ Q.vertex 0)
    (avoidEnds : ∀ j, Q.vertex j ≠ a ∧ Q.vertex j ≠ b)
    (existsContact : ∃ j i, Q.vertex j = P.vertex i) :
    ∃ (m' : Fin (P.length+1)) (j : Fin (Q.length+1))
      (R' : G.Path c (P.vertex m')) (T : Tripod G (leaves a b c) (P.vertex m')),
      0 < m'.val ∧ m'.val < P.length ∧ 0 < j.val ∧
      (∀ e, e∈R'.edges ↔ ∃ k : Fin Q.length, k.val < j.val ∧ Q.edge k=e) ∧
      Q.edge ⟨0,Q.positive⟩ ∈ R'.edges ∧
      T.trace=P.edges ∪ R'.edges := by
  let Hit (n : Nat) := ∃ j : Fin (Q.length+1), j.val=n ∧ ∃ i, Q.vertex j=P.vertex i
  obtain ⟨j₀,i₀,h₀⟩ := existsContact
  obtain ⟨n,⟨j,hn,⟨i,hi⟩⟩,hLeast⟩ := least_nat (A := Hit) j₀.val ⟨j₀,rfl,i₀,h₀⟩
  have hj : 0 < j.val := by
    by_cases h : j.val=0
    · exact False.elim (start_not_on i (hi.symm.trans (congrArg Q.vertex (Fin.ext h))))
    · omega
  have hip : 0 < i.val := by
    by_cases he : i.val=0
    · exact False.elim ((avoidEnds j).1 (hi.trans ((congrArg P.vertex (Fin.ext he)).trans P.first)))
    · omega
  have hil : i.val < P.length := by
    have hh := i.isLt
    by_cases he : i.val=P.length
    · exact False.elim ((avoidEnds j).2 (hi.trans ((congrArg P.vertex (Fin.ext he)).trans P.last)))
    · omega
  let R' := (Q.slice 0 j (show (0:Fin (Q.length+1)) < j from hj)).relabelEnds Q.first hi
  have hr : FirstContact P i R' := by
    intro k hk l he
    change Fin (j.val+1) at k
    change P.vertex l = Q.vertex (Q.sliceVertexIndex 0 j k) at he
    have hhit := hLeast (Q.sliceVertexIndex 0 j k).val ⟨_,rfl,l,he.symm⟩
    have hk' : k.val ≠ j.val := fun hj => hk (Fin.ext hj)
    have hkk := k.isLt
    change n ≤ 0+k.val at hhit
    omega
  have er (e : E) : e∈R'.edges ↔ ∃ k : Fin Q.length, k.val < j.val ∧ Q.edge k=e := by
    change e∈(Q.slice 0 j (show (0:Fin (Q.length+1)) < j from hj)).edges ↔ _
    rw [Q.mem_slice_edges (show (0:Fin (Q.length+1)) < j from hj)]
    simp only [Fin.val_zero,Nat.zero_le,true_and]
  refine ⟨i,j,R',tripod P i R' hip hil hr,hip,hil,hj,er,?_,tripod_trace P i R' hip hil hr⟩
  exact (er _).mpr ⟨⟨0,Q.positive⟩,hj,rfl⟩

#print axioms first_contact_tripod

#print axioms tripod_trace
end
end Kuratowski.TripodAttach
