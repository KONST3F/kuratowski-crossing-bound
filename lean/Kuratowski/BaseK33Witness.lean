import Kuratowski.BaseK33
import Kuratowski.CoreBudget

/-! The exact topological base contains the graph-theoretic K3,3
prototype, and its sole crossing is paid by that one occurrence. -/
namespace Kuratowski.PL.BaseK33
open Kuratowski
open Classical
noncomputable section

def baseVertex : Kind.K33.Vertex↪Fin 6 :=
  ⟨fun v => match v with
    | .inl a => index (2*a.val) (by decide)
    | .inr b => index (2*b.val+1) (by decide),
   by decide +kernel⟩

def baseCarrier (mode : Mode) (e : Kind.K33.Edge) : Fin (p mode) :=
  index ([[0,6,5],[1,2,8],[7,3,4]][e.1.val]!)[e.2.val]! (by cases mode <;> decide)

theorem baseCarrier_inj (mode : Mode) : Function.Injective (baseCarrier mode) := by
  cases mode <;> decide +kernel

theorem baseCarrier_joins (mode : Mode) : ∀ e : Kind.K33.Edge,
    (original mode).Joins (baseCarrier mode e) (baseVertex (Kind.K33.graph.ends e).1)
      (baseVertex (Kind.K33.graph.ends e).2) := by
  unfold Graph.Joins
  cases mode <;> decide +kernel

def baseWire (mode : Mode) (e : Kind.K33.Edge) :
    (original mode).Path (baseVertex (Kind.K33.graph.ends e).1) (baseVertex (Kind.K33.graph.ends e).2) where
  length := 1
  positive := by decide
  vertex := ⟨fun i : Fin 2 => if i=0 then baseVertex (Kind.K33.graph.ends e).1
      else baseVertex (Kind.K33.graph.ends e).2,by
    intro i j h
    have H₁ := e.1.isLt
    have H₂ := e.2.isLt
    fin_cases i <;> fin_cases j <;> simp_all [baseVertex,Kind.graph,index] <;> omega⟩
  edge := ⟨fun _ => baseCarrier mode e,fun _ _ _ => Subsingleton.elim _ _⟩
  first := rfl
  last := rfl
  adjacent := fun i => by
    have H := Fin.eq_zero i
    subst i
    exact baseCarrier_joins mode e

theorem baseWire_noInterior (mode : Mode) (e : Kind.K33.Edge) (v : Fin 6) :
    ¬ (baseWire mode e).Interior v := by
  rintro ⟨i,h0,h1,he⟩
  change Fin 2 at i
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

theorem baseWire_edges (mode : Mode) (e : Kind.K33.Edge) :
    (baseWire mode e).edges={baseCarrier mode e} := by
  ext i
  rw [Graph.Path.mem_edges,Finset.mem_singleton]
  constructor
  · rintro ⟨j,h⟩
    exact h.symm
  · rintro rfl
    exact ⟨⟨0,by change 0<(1:ℕ); decide⟩,rfl⟩

def occurrence (mode : Mode) : Subdivision Kind.K33.graph (original mode) where
  branch := baseVertex
  wire := baseWire mode
  interior_avoids_branch := fun e b => baseWire_noInterior mode e (baseVertex b)
  internal_disjoint := fun _ f _ x _ => baseWire_noInterior mode f x
  edge_disjoint := by
    intro e f h
    rw [baseWire_edges,baseWire_edges]
    exact Finset.disjoint_singleton.mpr (fun hh => h (baseCarrier_inj mode hh))

theorem carrier_mem_occurrence (mode : Mode) (e : Kind.K33.Edge) : baseCarrier mode e∈(occurrence mode).edges := by
  apply (Subdivision.mem_edges _ _).mpr
  exact ⟨e,by simp [occurrence,baseWire_edges]⟩

theorem crossed_base_carriers (mode : Mode) :
    let k : Fin (drawing mode).crossings := ⟨0,by rw [crossing_count]; decide⟩
    ((drawing mode).event k).first.val = baseCarrier mode (0,1) ∧
      ((drawing mode).event k).second.val = baseCarrier mode (2,0) := by
  obtain ⟨h1,h2⟩ := crossed_branches mode
  exact ⟨h1,h2⟩

theorem crossing_mass (mode : Mode) (w : Fin (p mode)→ℕ) :
    (drawing mode).certificate.cost w = w (baseCarrier mode (0,1))*w (baseCarrier mode (2,0)) := by
  change (List.ofFn (fun k : Fin 1 => w ((drawing mode).event k).first.val *
    w ((drawing mode).event k).second.val)).sum = _
  rw [List.ofFn_succ]
  simp only [List.ofFn_zero,List.sum_cons,List.sum_nil,add_zero]
  have H := crossed_base_carriers mode
  exact congrArg₂ (fun a b => w a*w b) H.1 H.2

theorem weighted_bound (mode : Mode) : WeightedBound (original mode) (all mode) := by
  intro w hw
  refine ⟨drawing mode,?_⟩
  rw [crossing_mass]
  have h₀ := carrier_mem_occurrence mode (0,1)
  have h₁ := carrier_mem_occurrence mode (2,0)
  have hne := fun h => (by decide : (0,1) ≠ ((2,0) : Kind.K33.Edge)) (baseCarrier_inj mode h)
  let A := ({baseCarrier mode (0,1),baseCarrier mode (2,0)} : Finset (Fin (p mode)))
  have hA : A⊆(occurrence mode).edges := by
    intro e he
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with (rfl|rfl)
    · exact h₀
    · exact h₁
  have H := Finset.prod_le_prod_of_subset_of_one_le (f:=w) hA (fun e _ _ => hw _ (Finset.mem_univ _))
  have HH : edgeMass w A=w (baseCarrier mode (0,1))*w (baseCarrier mode (2,0)) := by
    have hn : baseCarrier mode (0,1) ∉ ({baseCarrier mode (2,0)} : Finset (Fin (p mode))) :=
      fun h => hne (Finset.mem_singleton.mp h)
    change (∏ x∈({baseCarrier mode (0,1),baseCarrier mode (2,0)}:Finset (Fin (p mode))),w x) = _
    rw [Finset.prod_insert hn,Finset.prod_singleton]
  change edgeMass w A≤edgeMass w (occurrence mode).edges at H
  rw [HH] at H
  exact H.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    ((mem_kuratowskiSets _ _ _).mpr ⟨Finset.subset_univ _,⟨Kind.K33,occurrence mode,rfl⟩⟩))

end
end Kuratowski.PL.BaseK33

#print axioms Kuratowski.PL.BaseK33.occurrence
#print axioms Kuratowski.PL.BaseK33.crossing_mass
#print axioms Kuratowski.PL.BaseK33.weighted_bound

