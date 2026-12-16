import Kuratowski.Graph
import Kuratowski.TripodRank
import Mathlib.Algebra.Field.ZMod

/-! Binary incidence and the dimension cost of deleting a set of edges with return
paths in its complement. Edges retain native identities, so parallel legs work. -/
namespace Kuratowski.BinaryCycles
open scoped BigOperators Classical
noncomputable section
universe u v
abbrev F₂ := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {V : Type u} {E : Type v}

def atom [DecidableEq V] (v : V) : V → F₂ := Pi.single v 1

def edgeDir [DecidableEq V] (G : Graph V E) (e : E) : V → F₂ :=
  atom (G.ends e).1 + atom (G.ends e).2

theorem edgeDir_joins [DecidableEq V] (G : Graph V E) (e : E) {s t : V} (h : G.Joins e s t) :
    edgeDir G e = atom s + atom t := by
  rcases h with h | h <;> simp [edgeDir,h,add_comm]

def boundary [DecidableEq V] [Fintype E] (G : Graph V E) : (E → F₂) →ₗ[F₂] (V → F₂) where
  toFun x := ∑ e, x e • edgeDir G e
  map_add' _ _ := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

def cycle [DecidableEq V] [Fintype E] (G : Graph V E) : Submodule F₂ (E → F₂) :=
  LinearMap.ker (boundary G)

def indicator [DecidableEq E] (F : Finset E) : E → F₂ :=
  fun e => if e ∈ F then 1 else 0

theorem boundary_indicator [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Graph V E) (F : Finset E) :
    boundary G (indicator F) = ∑ e ∈ F, edgeDir G e := by
  change (∑ e, indicator F e • edgeDir G e) = _
  have hf : F = (Finset.univ : Finset E).filter fun e => e ∈ F := by ext e; simp
  conv_rhs => rw [hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : e ∈ F <;> simp [indicator,h]

/-- Every interior vertex of a path occurs twice in the binary boundary. -/
theorem sum_path_endpoints {W : Type*} [AddCommGroup W]
    (h₂ : ∀ x : W, x + x = 0) {n : ℕ} (f : Fin (n+1) → W) :
    (∑ i : Fin n, (f i.castSucc + f i.succ)) = f 0 + f (Fin.last n) := by
  rw [Finset.sum_add_distrib]
  let a := ∑ i : Fin n, f i.castSucc
  let b := ∑ i : Fin n, f i.succ
  let t := f (Fin.last n)
  have he : a + t = f 0 + b := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  change a+b = f 0+t
  calc
    _ = (a+t)+(b+t) := by rw [show (a+t)+(b+t) = (a+b)+(t+t) by abel,h₂,add_zero]
    _ = f 0+t := by
      rw [he,show f 0 + b + (b+t) = f 0 + t + (b+b) by abel,h₂,add_zero]

theorem boundary_path [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {s t : V} (P : G.Path s t) :
    boundary G (indicator P.edges) = atom s + atom t := by
  rw [boundary_indicator]
  change (∑ e ∈ Finset.univ.map P.edge, edgeDir G e) = _
  rw [Finset.sum_map]
  calc
    _ = ∑ i : Fin P.length, (atom (P.vertex i.castSucc) + atom (P.vertex i.succ)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact edgeDir_joins G _ (P.adjacent i)
    _ = _ := by
      have h := sum_path_endpoints (W := V → F₂) TripodRank.add_self_char_two
        (fun i : Fin (P.length+1) => atom (P.vertex i))
      simpa only [P.first,P.last] using h

/-- Close a path on a distinct native edge (allowing a 2-cycle). -/
theorem cycle_close [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {e : E} (P : G.Path (G.ends e).1 (G.ends e).2)
    (he : e ∉ P.edges) : indicator (insert e P.edges) ∈ cycle G := by
  change boundary G (indicator (insert e P.edges)) = 0
  rw [boundary_indicator, Finset.sum_insert he, ← boundary_indicator G P.edges, boundary_path]
  exact TripodRank.add_self_char_two _

def deleteEval [DecidableEq V] [Fintype E] (G : Graph V E) (F : Finset E) :
    cycle G →ₗ[F₂] (F → F₂) where
  toFun x e := x.val e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deleting F costs |F| independent cycle coordinates if each deleted edge can be
closed by one simple path avoiding all deleted edges. No vertex-disjointness is needed. -/
theorem deleteEval_range [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Graph V E) (F : Finset E)
    (hc : ∀ e ∈ F, ∃ P : G.Path (G.ends e).1 (G.ends e).2, Disjoint F P.edges) :
    LinearMap.range (deleteEval G F) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun F₂ F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  obtain ⟨P,hP⟩ := hc e.val e.property
  have he : e.val ∉ P.edges := fun hh => (Finset.disjoint_left.mp hP) e.property hh
  refine ⟨⟨indicator (insert e.val P.edges),cycle_close P he⟩,?_⟩
  ext j
  change indicator (insert e.val P.edges) j.val = (Pi.basisFun F₂ F e) j
  by_cases h : j = e
  · subst j
    simp [indicator,Pi.basisFun_apply]
  · have hj : j.val ∉ P.edges := fun hh => (Finset.disjoint_left.mp hP) j.property hh
    have hv : j.val ≠ e.val := fun h' => h (Subtype.ext h')
    simp [indicator,Pi.basisFun_apply,h,hv,hj]

theorem deleteEval_codim [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Graph V E) (F : Finset E)
    (hc : ∀ e ∈ F, ∃ P : G.Path (G.ends e).1 (G.ends e).2, Disjoint F P.edges) :
    F.card + Module.finrank F₂ (LinearMap.ker (deleteEval G F)) =
      Module.finrank F₂ (cycle G) := by
  have h := (deleteEval G F).finrank_range_add_finrank_ker
  rw [deleteEval_range G F hc] at h
  have htop : Module.finrank F₂ (⊤ : Submodule F₂ (F → F₂)) = F.card := by simp
  rw [htop] at h
  exact h

/-- Linear extension of a vector assigned at every vertex, used to eliminate
all chosen prefix paths by the cycle's even boundary. -/
def potential [Fintype V] (L : V → E → F₂) : (V → F₂) →ₗ[F₂] (E → F₂) where
  toFun x := ∑ v, x v • L v
  map_add' _ _ := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem potential_atom [Fintype V] [DecidableEq V] (L : V → E → F₂) (v : V) :
    potential L (atom v) = L v := by
  change (∑ i : V, atom v i • L i) = _
  rw [Finset.sum_eq_single v]
  · simp [atom]
  · intro j _ hj
    simp [atom, Pi.single_eq_of_ne hj]
  · simp

theorem single_sum_eq [Fintype E] [DecidableEq E] (x : E → F₂) :
    (∑ e, x e • Pi.single e 1) = x := by
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]

theorem cycle_span_of_potential [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (L : V → E → F₂) (H : Submodule F₂ (E → F₂))
    (hL : ∀ e, Pi.single e 1 + L (G.ends e).1 + L (G.ends e).2 ∈ H) :
    cycle G ≤ H := by
  intro x hx
  have hb : boundary G x = 0 := hx
  have hp := congrArg (potential L) hb
  have he : (∑ e, x e • (L (G.ends e).1 + L (G.ends e).2)) = 0 := by
    change potential L (∑ e, x e • edgeDir G e) = potential L 0 at hp
    simpa [map_sum, map_smul, edgeDir, map_add, potential_atom] using hp
  have hm : (∑ e, x e • (Pi.single e 1 + L (G.ends e).1 + L (G.ends e).2)) ∈ H :=
    Submodule.sum_mem _ (fun e _ => H.smul_mem (x e) (hL e))
  have hs : (∑ e, x e • (Pi.single e 1 + L (G.ends e).1 + L (G.ends e).2)) = x := by
    calc
      _ = (∑ e, x e • Pi.single e 1) + (∑ e, x e • (L (G.ends e).1 + L (G.ends e).2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        rw [add_assoc, smul_add]
      _ = x := by rw [he,add_zero,single_sum_eq]
  exact hs ▸ hm

theorem indicator_insert [DecidableEq E] {P : Finset E} {e : E} (he : e ∉ P) :
    indicator (insert e P) = Pi.single e 1 + indicator P := by
  funext j
  by_cases h : j = e <;> simp [indicator,h,he]

theorem indicator_union_disjoint [DecidableEq E] {P Q : Finset E} (h : Disjoint P Q) :
    indicator (P ∪ Q) = indicator P + indicator Q := by
  funext j
  by_cases hp : j ∈ P
  · have hq : j ∉ Q := fun hq => Finset.disjoint_left.mp h hp hq
    simp [indicator,hp,hq]
  · by_cases hq : j ∈ Q <;> simp [indicator,hp,hq]

/-- All cycle indicators formed by closing an alternate path with the fixed edge. -/
def fixedEdgeCycles [DecidableEq E] (G : Graph V E) (e : E) : Submodule F₂ (E → F₂) :=
  Submodule.span F₂ {x | ∃ P : G.Path (G.ends e).1 (G.ends e).2,
    e ∉ P.edges ∧ x = indicator (insert e P.edges)}

theorem fixedEdgeCycles_le [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Graph V E) (e : E) : fixedEdgeCycles G e ≤ cycle G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,hP,rfl⟩
  exact cycle_close P hP

theorem fixedEdgeCycles_mem [DecidableEq E] {G : Graph V E} (e : E)
    (P : G.Path (G.ends e).1 (G.ends e).2) (hP : e ∉ P.edges) :
    indicator (insert e P.edges) ∈ fixedEdgeCycles G e :=
  Submodule.subset_span ⟨P,hP,rfl⟩

theorem two_alternate_paths_mem [DecidableEq E] {G : Graph V E} (e : E)
    (P Q : G.Path (G.ends e).1 (G.ends e).2) (hP : e ∉ P.edges) (hQ : e ∉ Q.edges) :
    indicator P.edges + indicator Q.edges ∈ fixedEdgeCycles G e := by
  have h := (fixedEdgeCycles G e).add_mem (fixedEdgeCycles_mem e P hP)
    (fixedEdgeCycles_mem e Q hQ)
  rw [indicator_insert hP,indicator_insert hQ] at h
  have hh : (Pi.single e 1 + indicator P.edges) + (Pi.single e 1 + indicator Q.edges) =
      indicator P.edges + indicator Q.edges := by
    rw [show (Pi.single e 1 + indicator P.edges) + (Pi.single e 1 + indicator Q.edges) =
      (Pi.single e 1 + Pi.single e 1) + (indicator P.edges + indicator Q.edges) by abel,
      TripodRank.add_self_char_two,zero_add]
  rwa [hh] at h

end
end Kuratowski.BinaryCycles
