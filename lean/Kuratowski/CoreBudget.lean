import Kuratowski.PLDrawing
import Kuratowski.ParallelStructural
import Mathlib.Tactic.FinCases

namespace Kuratowski
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v}

namespace Graph
variable (G : Graph V E)

/-- The path consisting of one actual non-loop edge. -/
def oneEdge (e : E) (hne : (G.ends e).1≠(G.ends e).2) :
    G.Path (G.ends e).1 (G.ends e).2 where
  length := 1
  positive := by decide
  vertex := ⟨fun i : Fin 2 => if i=0 then (G.ends e).1 else (G.ends e).2,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  edge := ⟨fun _ => e,fun _ _ _ => Subsingleton.elim _ _⟩
  first := by
    change (if (0:Fin 2)=0 then (G.ends e).1 else (G.ends e).2)=(G.ends e).1
    simp
  last := by rfl
  adjacent := fun i => by
    fin_cases i
    exact Or.inl (Prod.eta _).symm

@[simp] theorem oneEdge_edges (e : E) (hne : (G.ends e).1≠(G.ends e).2) :
    (G.oneEdge e hne).edges = {e} := by
  ext f
  rw [Path.mem_edges,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi⟩
    exact hi.symm
  · rintro rfl
    exact ⟨⟨0,by change 0<(1:ℕ); decide⟩,rfl⟩

theorem oneEdge_noInterior (e : E) (hne : (G.ends e).1≠(G.ends e).2) (x : V) :
    ¬ (G.oneEdge e hne).Interior x := by
  rintro ⟨i,h0,h1,_⟩
  change Fin 2 at i
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

def identitySubdivision (h : G.Loopless) : Subdivision G G where
  branch := Function.Embedding.refl V
  wire := fun e => G.oneEdge e (h e)
  interior_avoids_branch := fun e b => G.oneEdge_noInterior e (h e) b
  internal_disjoint := fun _ l _ x _ => G.oneEdge_noInterior l (h l) x
  edge_disjoint := by
    intro j l hl
    change Disjoint (G.oneEdge j (h j)).edges (G.oneEdge l (h l)).edges
    rw [oneEdge_edges,oneEdge_edges]
    exact Finset.disjoint_singleton.mpr hl

theorem identitySubdivision_edges [Fintype E] (h : G.Loopless) :
    (G.identitySubdivision h).edges=Finset.univ := by
  ext e
  rw [Subdivision.mem_edges]
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    refine ⟨e,?_⟩
    change e∈(G.oneEdge e (h e)).edges
    rw [oneEdge_edges]
    exact Finset.mem_singleton_self _

end Graph

theorem edgeMass_le_weightedCount [Fintype E] (G : Graph V E) (F : Finset E)
    (w : E→ℕ) (h : IsKuratowski G F) : edgeMass w F≤weightedCount G w F :=
  Finset.single_le_sum (fun _ _=>Nat.zero_le _) ((mem_kuratowskiSets _ _ _).mpr ⟨Finset.Subset.rfl,h⟩)

theorem prototype_occurs (k : Kind) : IsKuratowski k.graph (Finset.univ : Finset k.Edge) :=
  ⟨k,k.graph.identitySubdivision k.isSimple.1,k.graph.identitySubdivision_edges _⟩

namespace PL
variable {G : Graph V E} {F : Finset E} [Fintype E]

/-- A drawn single-occurrence core pays for its unique crossing,
if any, at all positive integral edge weights. -/
theorem one_crossing_occurrence_budget (D : Drawing G F) (hD : D.crossings≤1)
    (hF : IsKuratowski G F) (w : E→ℕ) (hw : ∀ e∈F, 1≤w e) :
    D.certificate.cost w ≤ weightedCount G w F := by
  have hlen : D.certificate.events.length ≤ 1 := by
    change (List.ofFn (fun i : Fin D.crossings =>
      ((D.event i).first.val,(D.event i).second.val))).length≤1
    rwa [List.length_ofFn]
  cases hls : D.certificate.events with
  | nil => simp [WeightedCrossing.Certificate.cost,hls]
  | cons p tail =>
    have htail : tail=[] := by
      rw [hls,List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    rw [htail] at hls
    have hm : p∈D.certificate.events := by simp [hls]
    have hsup := D.certificate.supported p hm
    have hne : p.1≠p.2 := by
      change p∈List.ofFn (fun i : Fin D.crossings =>
        ((D.event i).first.val,(D.event i).second.val)) at hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      exact fun he => (D.event i).distinct (Subtype.ext he)
    have hsub : ({p.1,p.2}:Finset E)⊆F := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      exact he.elim (fun h => h.symm ▸ hsup.1) (fun h => h.symm ▸ hsup.2)
    have hmass := Finset.prod_le_prod_of_subset_of_one_le (f:=w) hsub (fun e he _ => hw e he)
    change edgeMass w ({p.1,p.2}:Finset E)≤edgeMass w F at hmass
    have he : edgeMass w ({p.1,p.2}:Finset E) = w p.1*w p.2 := by
      simp [edgeMass,Finset.prod_insert,hne]
    rw [he] at hmass
    simpa [WeightedCrossing.Certificate.cost,hls] using
      hmass.trans (edgeMass_le_weightedCount G F w hF)

end PL
end
end Kuratowski

