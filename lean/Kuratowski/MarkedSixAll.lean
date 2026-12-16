import Kuratowski.MarkedSix
import Kuratowski.MarkedPermutation

/-! No labelling hypotheses on the K₃,₃ carrier, node, or paid edge.
Only a link between old vertices of the same colour needs a tripod. -/
namespace Kuratowski.OnePart.Six
open Classical CoreBridges K33NativeCut FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
abbrev left (a : Fin 3) : Node := (Sum.inl a : Fin 3 ⊕ Fin 3)
abbrev right (a : Fin 3) : Node := (Sum.inr a : Fin 3 ⊕ Fin 3)
variable {W F : Type} {G : Graph W F} {D : Subdivision Kind.K33.graph G}
variable {x y : W} {T : Finset F}

theorem norm_marks (i j : Edge) (hn : i ≠ j) :
    ∃ (A : Aut .K33) (s : K33Attachments.Shape), s ≠ .head ∧ A.e (markP s) = i ∧
      A.e (markQ s) = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases ha : a=c
  · subst c
    obtain ⟨q,hq₀,hq₁⟩ := perm2 (by decide : 2≤3) b d (fun h => hn (Prod.ext rfl h))
    let p := Equiv.swap (0:Fin 3) a
    refine ⟨Aut.six p q false,.adjacent,by decide,?_,?_⟩
    · exact Prod.ext (Equiv.swap_apply_left _ _) hq₀
    · exact Prod.ext (Equiv.swap_apply_left _ _) hq₁
  obtain ⟨p,hp₀,hp₁⟩ := perm2 (by decide : 2≤3) a c ha
  by_cases hb : b=d
  · subst d
    let q := Equiv.swap (0:Fin 3) b
    refine ⟨Aut.six q p true,.adjacent,by decide,?_,?_⟩
    · exact Prod.ext hp₀ (Equiv.swap_apply_left _ _)
    · exact Prod.ext hp₁ (Equiv.swap_apply_left _ _)
  obtain ⟨q,hq₀,hq₁⟩ := perm2 (by decide : 2≤3) b d hb
  exact ⟨Aut.six p q false,.disjoint,by decide,Prod.ext hp₀ hq₀,Prod.ext hp₁ hq₁⟩

theorem norm_head (i : Edge) (a : Node) (hn : ¬Kind.K33.graph.Incident i a) :
    ∃ A : Aut .K33, A.e (markP .head) = i ∧ A.v (left 0) = a := by
  obtain ⟨b,c⟩ := i
  cases a with
  | inl a =>
    obtain ⟨p,hp₀,hp₁⟩ := perm2 (by decide : 2≤3) a b (fun h => hn (.inl (congrArg left h.symm)))
    exact ⟨Aut.six p (Equiv.swap 0 c) false,Prod.ext hp₁ (Equiv.swap_apply_left _ _),
      congrArg left hp₀⟩
  | inr a =>
    obtain ⟨q,hq₀,hq₁⟩ := perm2 (by decide : 2≤3) a c (fun h => hn (.inr (congrArg right h.symm)))
    exact ⟨Aut.six q (Equiv.swap 0 b) true,Prod.ext (Equiv.swap_apply_left _ _) hq₁,
      congrArg right hq₀⟩

theorem any_marks {i j : Edge} (hn : i ≠ j) (hx : (D.wire i).Interior x)
    (hy : (D.wire j).Interior y) (h : Link D x y T) : Offers D T (fun _ => True) := by
  obtain ⟨A,s,hs,rfl,rfl⟩ := norm_marks i j hn
  exact Offers.rename A (marked hs ((A.interior D _ _).mpr hx) ((A.interior D _ _).mpr hy)
    (h.rename A)) (fun _ _ => trivial)

theorem any_head {i : Edge} {a : Node} (hx : (D.wire i).Interior x)
    (h : Link D (D.branch a) x T) : Keeps G D.edges T ∅ ∧
      ∀ {j e}, ¬Kind.K33.graph.Incident j a → e ∈ (D.wire j).edges → Keeps G D.edges T {e} := by
  by_cases ha : Kind.K33.graph.Incident i a
  · obtain ⟨h0,h1⟩ := h.simple_payment (OnWire.node D ha) (OnWire.interior hx)
    exact ⟨h0,fun {j _} hni he => h1 (i:=j) (fun hij => hni (hij.symm ▸ ha)) he⟩
  obtain ⟨A,rfl,rfl⟩ := norm_head i a ha
  have hh : Link (A.on D) ((A.on D).branch (left 0)) x T := h.rename A
  obtain ⟨h0,h1⟩ := head ((A.interior D _ _).mpr hx) hh
  refine ⟨by simpa only [A.edges] using h0,?_⟩
  intro j e ho he
  obtain ⟨l,rfl⟩ := A.e.surjective j
  rw [← A.wire_edges D] at he
  have hl : l.1 ≠ 0 := fun h => ho ((incident_iff A l (left 0)).mpr (.inl (congrArg left h)))
  simpa only [A.edges] using h1 hl he

theorem opposite {a b : Node} {i : Edge} (hi : Kind.K33.graph.Joins i a b)
    (h : Link D (D.branch a) (D.branch b) T) : Keeps G D.edges T ∅ ∧
      ∀ {j e}, ¬Kind.K33.graph.Incident j b → e ∈ (D.wire j).edges → Keeps G D.edges T {e} := by
  obtain ⟨h0,h1⟩ := h.simple_payment (OnWire.node D hi.incident_left) (OnWire.node D hi.incident_right)
  exact ⟨h0,fun {j _} hn he => h1 (i:=j) (fun hij => hn (hij.symm ▸ hi.incident_right)) he⟩

def sameColour (D : Subdivision Kind.K33.graph G) (T : Finset F) : Prop :=
  ∃ a b, Link D (D.branch (left a)) (D.branch (left b)) T ∨
    Link D (D.branch (right a)) (D.branch (right b)) T

theorem basic (h : Link D x y T) (hx : OnCore D x) (hy : OnCore D y)
    (hn : ¬sameColour D T) : Keeps G D.edges T ∅ := by
  rcases (on_iff_branch_or_mark D x).mp hx with ⟨a,rfl⟩|⟨i,hi⟩ <;>
      rcases (on_iff_branch_or_mark D y).mp hy with ⟨b,rfl⟩|⟨j,hj⟩
  · cases a with
    | inl a =>
      cases b with
      | inl b => exact (hn ⟨a,b,.inl h⟩).elim
      | inr b => exact (opposite (i:=(a,b)) (.inl rfl) h).1
    | inr a =>
      cases b with
      | inl b => exact (opposite (i:=(b,a)) (.inr rfl) h).1
      | inr b => exact (hn ⟨a,b,.inr h⟩).elim
  · exact (any_head hj h).1
  · exact (any_head hi h.symm).1
  · by_cases e : i=j
    · subst j; exact (h.simple_payment (OnWire.interior hi) (OnWire.interior hj)).1
    exact (any_marks e hi hj h).plain

#print axioms norm_marks
#print axioms norm_head
#print axioms any_marks
#print axioms any_head
#print axioms opposite
#print axioms basic
end
end Kuratowski.OnePart.Six
