import Kuratowski.LabelContraction
import Mathlib.Logic.Relation

/-! Native paths extracted from finite edge-incidence reachability,
preserving every vertex-deletion condition. -/
namespace Kuratowski.Graph

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

def StepGood (G : Graph V E) (good : V → Prop) (a b : V) : Prop :=
  good a ∧ good b ∧ ∃ e, G.Joins e a b

def onePath {a b : V} (hab : a≠b) {e : E} (he : G.Joins e a b) : G.Path a b where
  length := 1
  positive := by decide
  vertex := ⟨fun i => if i=0 then a else b,by
    intro i j hh
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact False.elim (hab (by simpa [hi,hj] using hh))
    · exact False.elim (hab (by simpa [hi,hj] using hh.symm))
    · exact Fin.ext (by
        have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have ha := i.isLt
        have hb := j.isLt
        omega)⟩
  edge := ⟨fun _ => e,fun _ _ _ => Subsingleton.elim _ _⟩
  first := rfl
  last := rfl
  adjacent := fun i => by
    have hh : i=0 := Subsingleton.elim _ _
    subst i
    exact he

theorem onePath_good {a b : V} {e : E} {good : V → Prop}
    (hab : a≠b) (he : G.Joins e a b) (ha : good a) (hb : good b) :
    ∀ i, good ((onePath hab he).vertex i) := by
  intro i
  change good (if i=0 then a else b)
  split <;> assumption

theorem path_of_eqvgen (loopless : G.Loopless) {good : V→Prop} {a b : V}
    (h : Relation.EqvGen (StepGood G good) a b) :
    a=b ∨ ∃ P : G.Path a b, ∀ i, good (P.vertex i) := by
  induction h with
  | rel a b h =>
    obtain ⟨ha,hb,e,he⟩ := h
    by_cases hh : a=b
    · exact .inl hh
    · exact .inr ⟨onePath hh he,onePath_good hh he ha hb⟩
  | refl => exact .inl rfl
  | symm _ _ _ ih =>
    rcases ih with h | ⟨P,hP⟩
    · exact .inl h.symm
    · exact .inr ⟨P.reverse,P.good_reverse good hP⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ⟨P,hP⟩
    · exact ih'
    · rcases ih' with rfl | ⟨Q,hQ⟩
      · exact .inr ⟨P,hP⟩
      · by_cases h : a=c
        · exact .inl h
        · exact .inr (Graph.Path.between_of_common_end loopless P Q.reverse h good hP
            (Q.good_reverse good hQ))

theorem Path.eqvgen_vertex {a b : V} (P : G.Path a b) (r : V→V→Prop)
    (step : ∀ i : Fin P.length, r (P.vertex i.castSucc) (P.vertex i.succ)) : Relation.EqvGen r a b := by
  have closes (i : Fin (P.length+1)) : Relation.EqvGen r a (P.vertex i) := by
    induction i using Fin.induction with
    | zero => rw [P.first]; exact .refl _
    | succ i ih => exact .trans _ _ _ ih (.rel _ _ (step i))
  have h := closes (Fin.last P.length)
  rwa [P.last] at h

#print axioms path_of_eqvgen
#print axioms Path.eqvgen_vertex
end
end Kuratowski.Graph
