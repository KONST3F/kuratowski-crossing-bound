import Kuratowski.MarkedFive
import Kuratowski.MarkedPermutation

/-! Unlabelled K₅ payment theorem. Admissibility uses incidence only;
the route-table checks need not supply a permutation. -/
namespace Kuratowski.OnePart.Five
open Classical CoreBridges K5NativeCut FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
abbrev Node := Fin 5
abbrev inc := Kind.K5.graph.Incident
abbrev joins := Kind.K5.graph.Joins

def safe (i j l : Edge) : Prop :=
  ∀ c : Node, inc i c → inc j c → inc l c ∨ (meet i l ↔ ¬meet j l)

def safeHead (i : Edge) (a : Node) (j : Edge) : Prop :=
  ¬inc j a ∧ (inc i a ∨ meet i j)

theorem safe_rename (A : Aut .K5) (i j l : Edge)
    (h : safe (A.e i) (A.e j) (A.e l)) : safe i j l := by
  intro c hi hj
  have hh := h (A.v c) ((incident_iff A i c).mpr hi) ((incident_iff A j c).mpr hj)
  unfold inc at *
  rwa [incident_iff,meet_iff,meet_iff] at hh

theorem head_rename (A : Aut .K5) (i : Edge) (a : Node) (j : Edge)
    (h : safeHead (A.e i) (A.v a) (A.e j)) : safeHead i a j := by
  unfold safeHead inc at *
  rwa [incident_iff,incident_iff,meet_iff] at h

theorem safeA {l : Edge} (h : safe markP (markQ .adjacent) l) : admissible l := by
  have hl := h 0 (.inl rfl) (.inl rfl)
  constructor
  · intro he
    subst l
    exact (hl.resolve_left (by unfold inc Graph.Incident Kind.graph; decide)).mp
      ⟨(1:Fin 5),.inr rfl,.inl rfl⟩ ⟨(2:Fin 5),.inr rfl,.inr rfl⟩
  · intro he
    subst l
    have d : ¬meet markP h34 ∧ ¬meet (markQ .adjacent) h34 := by
      unfold meet Graph.Incident Kind.graph Kind.Vertex; decide
    exact d.1 ((hl.resolve_left (by unfold inc Graph.Incident Kind.graph; decide)).mpr d.2)

theorem safeH {l : Edge} (h : safeHead markP 2 l) : l ≠ h02 ∧ admissible l := by
  refine ⟨fun h₀ => h.1 (h₀.symm ▸ (show inc h02 (2 : Fin 5) from .inr rfl)),
    fun h₁ => h.1 (h₁.symm ▸ (show inc h12 (2 : Fin 5) from .inr rfl)),?_⟩
  intro he; subst l
  have d : ¬inc markP (2:Fin 5) ∧ ¬meet markP h34 := by
    unfold inc meet Graph.Incident Kind.graph Kind.Vertex; decide
  exact d.2 (h.2.resolve_left d.1)

theorem joins_eq {i j : Edge} {a b : Node} (hi : joins i a b) (hj : joins j a b) : i=j := by
  apply (Aut.simple .K5).2
  rcases hj with hj|hj
  · rw [hj]; exact hi
  · rw [hj]; exact hi.symm

theorem norm_head (i : Edge) (c : Node) (hn : ¬inc i c) :
    ∃ A : Aut .K5, A.e markP = i ∧ A.v (2:Fin 5) = c := by
  obtain ⟨p,h₀,h₁,h₂⟩ := perm3 i.val.1 i.val.2 c (ne_of_lt i.property)
    (fun h => hn (.inl h)) (fun h => hn (.inr h))
  refine ⟨Aut.five p,?_,h₂⟩
  have h : joins ((Aut.five p).e markP) (p 0) (p 1) := (Aut.five p).respects markP
  rw [h₀,h₁] at h
  exact (Aut.simple .K5).2 h

private theorem from_end {i : Edge} {a : Node} (hi : inc i a) :
    ∃ b : Node, a ≠ b ∧ joins i a b := by
  rcases hi with rfl|rfl
  · exact ⟨i.val.2,ne_of_lt i.property,.inl rfl⟩
  · exact ⟨i.val.1,ne_of_gt i.property,.inr rfl⟩

theorem norm_adjacent (i j : Edge) (hn : i ≠ j) (hm : meet i j) :
    ∃ A : Aut .K5, A.e markP = i ∧ A.e (markQ .adjacent) = j := by
  obtain ⟨a,hi,hj⟩ := hm
  obtain ⟨b,ab,hib⟩ := from_end hi
  obtain ⟨c,ac,hjc⟩ := from_end hj
  obtain ⟨p,h₀,h₁,h₂⟩ := perm3 a b c ab ac (fun e => hn (joins_eq hib (e.symm ▸ hjc)))
  have ht : joins ((Aut.five p).e markP) (p 0) (p 1) := (Aut.five p).respects markP
  have hu : joins ((Aut.five p).e (markQ .adjacent)) (p 0) (p 2) :=
    (Aut.five p).respects (markQ .adjacent)
  rw [h₀,h₁] at ht
  rw [h₀,h₂] at hu
  exact ⟨Aut.five p,joins_eq ht hib,joins_eq hu hjc⟩

theorem norm_separated (i j : Edge) (hm : ¬meet i j) :
    ∃ A : Aut .K5, A.e markP = i ∧ A.e (markQ .disjoint) = j := by
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := perm4 i.val.1 i.val.2 j.val.1 j.val.2 (ne_of_lt i.property)
    (fun h => hm ⟨_,.inl h,.inl rfl⟩) (fun h => hm ⟨_,.inl h,.inr rfl⟩)
    (fun h => hm ⟨_,.inr h,.inl rfl⟩) (fun h => hm ⟨_,.inr h,.inr rfl⟩)
    (ne_of_lt j.property)
  have ht : joins ((Aut.five p).e markP) (p 0) (p 1) := (Aut.five p).respects markP
  have hu : joins ((Aut.five p).e (markQ .disjoint)) (p 2) (p 3) :=
    (Aut.five p).respects (markQ .disjoint)
  rw [h₀,h₁] at ht
  rw [h₂,h₃] at hu
  exact ⟨Aut.five p,(Aut.simple .K5).2 ht,(Aut.simple .K5).2 hu⟩

variable {W F : Type} {G : Graph W F} {D : Subdivision Kind.K5.graph G}
variable {x y : W} {T : Finset F}

theorem any_marks {i j : Edge} (hn : i ≠ j) (hx : (D.wire i).Interior x)
    (hy : (D.wire j).Interior y) (h : Link D x y T) : Offers D T (safe i j) := by
  by_cases hm : meet i j
  · obtain ⟨A,rfl,rfl⟩ := norm_adjacent i j hn hm
    exact Offers.rename A (adjacent ((A.interior D _ _).mpr hx) ((A.interior D _ _).mpr hy)
      (h.rename A)) (fun l h => safeA (safe_rename A _ _ l h))
  obtain ⟨A,rfl,rfl⟩ := norm_separated i j hm
  exact Offers.rename A (separated ((A.interior D _ _).mpr hx) ((A.interior D _ _).mpr hy)
    (h.rename A)) (fun _ _ => trivial)

theorem any_head {i : Edge} {a : Node} (hx : (D.wire i).Interior x)
    (h : Link D (D.branch a) x T) : Keeps G D.edges T ∅ ∧
      ∀ {j e}, safeHead i a j → e ∈ (D.wire j).edges → Keeps G D.edges T {e} := by
  by_cases ha : inc i a
  · obtain ⟨h0,h1⟩ := h.simple_payment (OnWire.node D ha) (OnWire.interior hx)
    exact ⟨h0,fun {j _} hni he => h1 (i:=j) (fun hij => hni.1 (hij.symm ▸ ha)) he⟩
  obtain ⟨A,rfl,rfl⟩ := norm_head i a ha
  have hh : Link (A.on D) ((A.on D).branch (2:Fin 5)) x T := h.rename A
  obtain ⟨h0,h1⟩ := head ((A.interior D _ _).mpr hx) hh
  refine ⟨by simpa only [A.edges] using h0,?_⟩
  intro j e ho he
  obtain ⟨l,rfl⟩ := A.e.surjective j
  rw [← A.wire_edges D] at he
  obtain ⟨hl,ha⟩ := safeH (head_rename A _ _ _ ho)
  simpa only [A.edges] using h1 hl ha he

theorem nodes {a b : Node} (h : Link D (D.branch a) (D.branch b) T) :
    Keeps G D.edges T ∅ ∧
      ∀ {j e}, ¬inc j b → e ∈ (D.wire j).edges → Keeps G D.edges T {e} := by
  have ex : ∃ i : Edge, joins i a b := by
    rcases lt_or_gt_of_ne (show a ≠ b from fun e => h.ne (congrArg _ e)) with lt|lt
    · exact ⟨⟨(a,b),lt⟩,.inl rfl⟩
    · exact ⟨⟨(b,a),lt⟩,.inr rfl⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨h0,h1⟩ := h.simple_payment (OnWire.node D hi.incident_left) (OnWire.node D hi.incident_right)
  exact ⟨h0,fun {j _} hn he => h1 (i:=j) (fun hij => hn (hij.symm ▸ hi.incident_right)) he⟩

theorem basic (h : Link D x y T) (hx : OnCore D x) (hy : OnCore D y) :
    Keeps G D.edges T ∅ := by
  rcases (on_iff_branch_or_mark D x).mp hx with ⟨a,rfl⟩|⟨i,hi⟩ <;>
      rcases (on_iff_branch_or_mark D y).mp hy with ⟨b,rfl⟩|⟨j,hj⟩
  · exact (nodes h).1
  · exact (any_head hj h).1
  · exact (any_head hi h.symm).1
  · by_cases e : i=j
    · subst j; exact (h.simple_payment (OnWire.interior hi) (OnWire.interior hj)).1
    exact (any_marks e hi hj h).plain

#print axioms norm_adjacent
#print axioms norm_separated
#print axioms any_marks
#print axioms any_head
#print axioms nodes
#print axioms basic
end
end Kuratowski.OnePart.Five
