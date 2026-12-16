import Kuratowski.ContractionCount
import Kuratowski.ContractionInterior
import Kuratowski.SimpleContraction
import Mathlib.Tactic.FinCases

/-! A selected actual representative for each quotient edge suffices to lift
a topological K5 or K33. A genuinely balanced K5 branch split gives K33. -/
namespace Kuratowski
open scoped Classical
universe u v p q
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace Kind

theorem k5_simple : Kind.K5.graph.IsSimple := by
  constructor
  · intro j
    change j.val.1≠j.val.2
    exact ne_of_lt j.2
  · intro i j h
    rcases h with h|h
    · exact Subtype.ext h
    · have h₀ : i.1.1=j.1.2 := congrArg Prod.fst h
      have h₁ : i.1.2=j.1.1 := congrArg Prod.snd h
      have hx := i.2
      rw [h₀,h₁] at hx
      exact (lt_asymm j.2 hx).elim

theorem k5_complete (a b : Kind.K5.Vertex) (h : a≠b) :
    ∃ j,Kind.K5.graph.Joins j a b := by
  change Fin 5 at a b
  change (a : Fin 5) ≠ b at h
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨(a,b),h⟩,Or.inl rfl⟩
  · exact ⟨⟨(b,a),h⟩,Or.inr rfl⟩

private def decIncident (k : Kind) (a : k.Vertex) (j : k.Edge) : Decidable (k.graph.Incident j a) := by
  cases k
  · exact inferInstanceAs (Decidable (j.val.1=a ∨ j.val.2=a))
  · exact inferInstanceAs (Decidable (Sum.inl j.1=a ∨ Sum.inr j.2=a))

private def incidentComputable (k : Kind) (a : k.Vertex) : Finset k.Edge :=
  @Finset.filter k.Edge (fun j => k.graph.Incident j a) (decIncident k a) Finset.univ

private theorem incidentComputable_eq (k : Kind) (a : k.Vertex) :
    incidentComputable k a=SplitRep.incidentSet (H:=k.graph) a := by
  ext j
  rw [SplitRep.incidentSet_mem]
  simp [incidentComputable]

theorem k5_incident_card (a : Kind.K5.Vertex) :
    (SplitRep.incidentSet (H:=Kind.K5.graph) a).card=4 := by
  rw [←incidentComputable_eq Kind.K5]
  change Fin 5 at a
  fin_cases a <;> decide

theorem k33_incident_card (a : Kind.K33.Vertex) :
    (SplitRep.incidentSet (H:=Kind.K33.graph) a).card=3 := by
  rw [←incidentComputable_eq Kind.K33]
  change Fin 3 ⊕ Fin 3 at a
  rcases a with a|a <;> fin_cases a <;> decide

end Kind

namespace SplitRep
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q}
variable {G : Graph V E} {Q : Graph W L} {w : W}
variable (A : SplitRep G Q w)

include A in
theorem lift_kuratowski (k : Kind) (S : Subdivision k.graph Q) :
    ∃ k' : Kind,Nonempty (Subdivision k'.graph G) := by
  by_cases h : ∃ o,S.branch o=w
  · obtain ⟨o,ho⟩ := h
    cases k
    · rcases degree_four_complete_lifts A S o ho Kind.k5_simple Kind.k5_complete
        (Kind.k5_incident_card o) with h|h
      · exact ⟨.K5,h⟩
      · exact ⟨.K33,h⟩
    · exact ⟨.K33,low_degree_lifts A S o ho (le_of_eq (Kind.k33_incident_card o))⟩
  · exact ⟨k,nonbranch_lifts A S (fun o ho => h ⟨o,ho⟩)⟩
end SplitRep

namespace SimpleContraction
variable {V : Type u} {E : Type v} [LinearOrder V]
variable (G : Graph V E) {u v : V} (hne : u≠v)

theorem lift_kuratowski {e : E} (he : G.Joins e u v)
    (k : Kind) (S : Subdivision k.graph (graph G hne)) :
    ∃ k' : Kind,Nonempty (Subdivision k'.graph G) :=
  (splitRep G hne he).lift_kuratowski k S

theorem lift_kuratowski_set {e : E} (he : G.Joins e u v) {S : Finset (Edge G hne)}
    (hS : IsKuratowski (graph G hne) S) :
    ∃ T : Finset E,IsKuratowski G T := by
  obtain ⟨k,R,_⟩ := hS
  obtain ⟨k',⟨R'⟩⟩ := lift_kuratowski G hne he k R
  exact ⟨R'.edges,k',R',rfl⟩

#print axioms SplitRep.lift_kuratowski
#print axioms lift_kuratowski
#print axioms lift_kuratowski_set
end SimpleContraction
end
end Kuratowski
