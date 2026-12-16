import Kuratowski.TripodExact

namespace Kuratowski.Subdivision
open scoped Classical BigOperators
open BinaryCycles
noncomputable section
universe u v u' v'
variable {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
variable {H : Graph U L} {G : Graph V E} (S : Subdivision H G)

theorem wire_unique {e : E} {i j : L} (hi : e∈(S.wire i).edges) (hj : e∈(S.wire j).edges) : i=j := by
  by_contra hn
  exact (Finset.disjoint_left.mp (S.edge_disjoint _ _ hn)) hi hj

theorem interior_of_wire_excludes_other {i j : L} (hn : i≠j) {x : V}
    (hi : (S.wire i).Interior x) : ¬ (S.wire j).Visits x := by
  intro hj
  rcases (S.wire j).visits_cases hj with rfl|rfl|hh
  · exact S.interior_avoids_branch i _ hi
  · exact S.interior_avoids_branch i _ hi
  · exact S.internal_disjoint _ _ hn x hi hh

private theorem edgeDir_zero_if_not_incident [DecidableEq V] {e : E} {x : V}
    (h : ¬ G.Incident e x) : edgeDir G e x=0 := by
  have ha : (G.ends e).1 ≠ x := fun h' => h (Or.inl h')
  have hb : (G.ends e).2 ≠ x := fun h' => h (Or.inr h')
  simp [edgeDir,atom,Ne.symm ha,Ne.symm hb]

private theorem edgeDir_one_of_path [DecidableEq V] {a b : V} (P : G.Path a b)
    (i : Fin P.length) :
    edgeDir G (P.edge i) (P.vertex i.castSucc)=1 ∧ edgeDir G (P.edge i) (P.vertex i.succ)=1 := by
  have h : P.vertex i.castSucc ≠ P.vertex i.succ := by
    intro he
    have hh := congrArg Fin.val (P.vertex.injective he)
    change i.val=i.val+1 at hh
    omega
  rw [edgeDir_joins G _ (P.adjacent i)]
  simp [atom,h,Ne.symm h]

theorem adjacent_wire_values [Fintype L] [Fintype E] [DecidableEq V]
    (z : E → F₂) (hz : z∈cycle G) (hS : ∀ e∉S.edges,z e=0)
    (l : L) (i j : Fin (S.wire l).length) (hij : j.val=i.val+1) :
    z ((S.wire l).edge i) = z ((S.wire l).edge j) := by
  let P := S.wire l
  let x := P.vertex i.succ
  have hxj : j.castSucc=i.succ := Fin.ext hij
  have hP : P.Interior x := by
    refine ⟨i.succ,?_ ,?_,rfl⟩
    · intro he
      have hh := congrArg Fin.val he
      change i.val+1=0 at hh
      omega
    · intro he
      have hh := congrArg Fin.val he
      change i.val+1=P.length at hh
      have hj := j.isLt
      change j.val < P.length at hj
      omega
  let a := P.edge i
  let b := P.edge j
  have hab : a≠b := by
    intro h
    have hh := congrArg Fin.val (P.edge.injective h)
    omega
  have ha : edgeDir G a x=1 := (edgeDir_one_of_path P i).2
  have hb : edgeDir G b x=1 := by
    rw [show x = P.vertex j.castSucc from congrArg P.vertex hxj.symm]
    exact (edgeDir_one_of_path P j).1
  have he (e : E) (hn : e≠a) (hn' : e≠b) : z e • edgeDir G e x = 0 := by
    by_cases hs : e∈S.edges
    · by_cases hi : G.Incident e x
      · obtain ⟨m,hm⟩ := (S.mem_edges e).mp hs
        have hvisit : (S.wire m).Visits x := (S.wire m).incident_vertex hm hi
        by_cases hl : l=m
        · subst m
          obtain ⟨k,hk⟩ := (P.mem_edges e).mp hm
          rw [← hk] at hi
          rcases P.incident_at hi with h|h
          · have hk' : k=j := Fin.ext (by
              have hh := congrArg Fin.val (P.vertex.injective h)
              change k.val=i.val+1 at hh
              omega)
            exact (hn' (hk.symm.trans (congrArg P.edge hk'))).elim
          · have hk' : k=i := Fin.ext (by
              have hh := congrArg Fin.val (P.vertex.injective h)
              change k.val+1=i.val+1 at hh
              omega)
            exact (hn (hk.symm.trans (congrArg P.edge hk'))).elim
        · exact (S.interior_of_wire_excludes_other hl hP hvisit).elim
      · rw [edgeDir_zero_if_not_incident hi,smul_zero]
    · rw [hS e hs,zero_smul]
  have hsum : ∑ e, z e • edgeDir G e x = 0 := by
    have hh := congrFun (show boundary G z=0 from hz) x
    change (∑ e,z e • edgeDir G e) x=0 at hh
    rw [Finset.sum_apply] at hh
    exact hh
  have hsum' : (∑ e∈({a,b} : Finset E), z e • edgeDir G e x) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ hh
    exact he e (fun h => hh (Finset.mem_insert.mpr (Or.inl h)))
      (fun h => hh (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
  rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton,ha,hb,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hsum'
  have he : z a+z b = z b+z b := hsum'.trans (TripodRank.add_self_char_two _).symm
  exact add_right_cancel he

theorem wire_value_constant [Fintype L] [Fintype E] [DecidableEq V]
    (z : E → F₂) (hz : z∈cycle G) (hS : ∀ e∉S.edges,z e=0)
    (l : L) (i j : Fin (S.wire l).length) :
    z ((S.wire l).edge i) = z ((S.wire l).edge j) := by
  let P := S.wire l
  have h (n : ℕ) (hn : n<P.length) :
      z (P.edge ⟨n,hn⟩) = z (P.edge ⟨0,P.positive⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hN : n<P.length := by omega
      exact (S.adjacent_wire_values z hz hS l ⟨n,hN⟩ ⟨n+1,hn⟩ rfl).symm.trans (ih hN)
  exact (h i.val i.isLt).trans (h j.val j.isLt).symm

/-- Copy an old edge coordinate to each edge of its physical wire, and zero to
edges outside all old wires. -/
def copyEdges [Fintype L] [DecidableEq E] : (L → F₂) →ₗ[F₂] (E → F₂) where
  toFun x := ∑ l, x l • indicator (S.wire l).edges
  map_add' x y := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem copyEdges_at [Fintype L] [DecidableEq E] (x : L → F₂) {e : E} {l : L}
    (h : e∈(S.wire l).edges) : S.copyEdges x e=x l := by
  change (∑ l,x l • indicator (S.wire l).edges) e=_
  rw [Finset.sum_apply,Finset.sum_eq_single l]
  · simp [Pi.smul_apply,indicator,h]
  · intro j _ hj
    have hh : e∉(S.wire j).edges := fun hh => hj (S.wire_unique hh h)
    simp [Pi.smul_apply,indicator,hh]
  · simp

theorem copyEdges_outside [Fintype L] [DecidableEq E] (x : L → F₂) {e : E} (h : e∉S.edges) :
    S.copyEdges x e=0 := by
  change (∑ l,x l • indicator (S.wire l).edges) e=_
  rw [Finset.sum_apply]
  have hh (l : L) : e∉(S.wire l).edges := fun he => h ((S.mem_edges e).mpr ⟨l,he⟩)
  simp [Pi.smul_apply,indicator,hh]

def copyVertices [Fintype U] [DecidableEq V] : (U → F₂) →ₗ[F₂] (V → F₂) :=
  potential (fun u => atom (S.branch u))

theorem copyVertices_inj [Fintype U] [DecidableEq V] : Function.Injective S.copyVertices := by
  intro x y he
  have hh (z : U → F₂) (u : U) : S.copyVertices z (S.branch u)=z u := by
    change (∑ q,z q • atom (S.branch q)) (S.branch u) = _
    rw [Finset.sum_apply,Finset.sum_eq_single u]
    · simp [Pi.smul_apply,atom]
    · intro j _ hj
      have hh : S.branch u ≠ S.branch j := fun h => hj (S.branch.injective h.symm)
      simp [Pi.smul_apply,atom,hh]
    · simp
  funext u
  rw [← hh x u,← hh y u,he]

theorem copy_boundary [Fintype L] [Fintype E] [Fintype U]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (z : L → F₂) :
    boundary G (S.copyEdges z) = S.copyVertices (boundary H z) := by
  change boundary G (∑ l,z l • indicator (S.wire l).edges) =
    S.copyVertices (∑ l,z l • edgeDir H l)
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [boundary_path]
  unfold copyVertices edgeDir
  simp [potential_atom]

theorem copy_cycle [Fintype L] [Fintype E] [Fintype U]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] {z : L → F₂} (hz : z∈cycle H) :
    S.copyEdges z ∈ cycle G := by
  change boundary G (S.copyEdges z)=0
  rw [copy_boundary,show boundary H z=0 from hz,map_zero]

theorem restore_supported [Fintype L] [Fintype E] [DecidableEq V] [DecidableEq E]
    (pick : L → E) (hpick : ∀ l,pick l∈(S.wire l).edges)
    (z : E → F₂) (hz : z∈cycle G) (hS : ∀ e∉S.edges,z e=0) :
    S.copyEdges (z ∘ pick) = z := by
  funext e
  by_cases he : e∈S.edges
  · obtain ⟨l,hl⟩ := (S.mem_edges e).mp he
    rw [S.copyEdges_at (z ∘ pick) hl]
    obtain ⟨i,hi⟩ := ((S.wire l).mem_edges (pick l)).mp (hpick l)
    obtain ⟨j,hj⟩ := ((S.wire l).mem_edges e).mp hl
    change z (pick l)=z e
    exact (congrArg z hi).symm.trans ((S.wire_value_constant z hz hS l i j).trans (congrArg z hj))
  · rw [S.copyEdges_outside (z ∘ pick) he,hS e he]

theorem compress_cycle [Fintype L] [Fintype E] [Fintype U]
    [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (pick : L → E) (hpick : ∀ l,pick l∈(S.wire l).edges)
    (z : E → F₂) (hz : z∈cycle G) (hS : ∀ e∉S.edges,z e=0) :
    z ∘ pick ∈ cycle H := by
  change boundary H (z ∘ pick)=0
  apply S.copyVertices_inj
  rw [← copy_boundary,S.restore_supported pick hpick z hz hS,map_zero]
  exact hz

theorem copy_indicator [Fintype L] [DecidableEq E] [DecidableEq L] (T : Finset L) :
    S.copyEdges (indicator T) = indicator (T.biUnion (fun l => (S.wire l).edges)) := by
  funext e
  by_cases h : e∈S.edges
  · obtain ⟨l,hl⟩ := (S.mem_edges e).mp h
    rw [S.copyEdges_at _ hl]
    have hh : e∈T.biUnion (fun l => (S.wire l).edges) ↔ l∈T := by
      constructor
      · intro he
        obtain ⟨j,hj,hje⟩ := Finset.mem_biUnion.mp he
        exact S.wire_unique hje hl ▸ hj
      · exact fun h => Finset.mem_biUnion.mpr ⟨l,h,hl⟩
    simp [indicator,hh]
  · have hh : e∉T.biUnion (fun l => (S.wire l).edges) := by
      intro he
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp he
      exact h ((S.mem_edges e).mpr ⟨l,hl⟩)
    rw [S.copyEdges_outside _ h]
    simp [indicator,hh]

end
end Kuratowski.Subdivision

namespace Kuratowski.PortCoordinates
open scoped Classical
noncomputable section
open BinaryCycles
universe u v
variable {I : Type u} {J : Type v}

def doubleMap (L : (I → F₂) →ₗ[F₂] (J → F₂)) : (I → I → F₂) →ₗ[F₂] (J → J → F₂) where
  toFun := extendMatrix L
  map_add' A B := by
    funext x y
    change L (fun i => L (A i+B i) y) x = L (fun i => L (A i) y) x + L (fun i => L (B i) y) x
    simp only [map_add,Pi.add_apply]
    have hh : (fun i => L (A i) y + L (B i) y) =
      (fun i => L (A i) y) + (fun i => L (B i) y) := rfl
    rw [hh,map_add]
    rfl
  map_smul' c A := by
    funext x y
    change L (fun i => L (c • A i) y) x = c • L (fun i => L (A i) y) x
    simp only [map_smul,Pi.smul_apply]
    have hh : (fun i => c • L (A i) y) = c • (fun i => L (A i) y) := rfl
    rw [hh,map_smul]
    rfl

theorem doubleMap_square (L : (I → F₂) →ₗ[F₂] (J → F₂)) (z : I → F₂) :
    doubleMap L (square z) = square (L z) := by
  funext x y
  have hh (i : I) : (fun j => z i*z j) = z i • z := rfl
  change L (fun i => L (fun j => z i*z j) y) x = L z x * L z y
  simp_rw [hh,map_smul,Pi.smul_apply,smul_eq_mul]
  have h : (fun i => z i * L z y) = L z y • z := by funext i; exact mul_comm _ _
  rw [h,map_smul]
  exact mul_comm _ _

end
end Kuratowski.PortCoordinates

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
open BinaryCycles
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable (D : Frame U C E F) (D' : Frame U' C' E' F')
variable [Fintype (E ⊕ F)] [finNew : Fintype (E' ⊕ F')] [Fintype U]
variable (S : Subdivision (merged D) (merged D'))

/-- Exact old-kernel transport. The graph terms are an actual subdivision of the
old merged graph, preserved real leg labels on one representative per old wire,
and native old-path lifting. No new-edge row rank is assumed. -/
theorem c3_subdivision_zero_kernel
    (pick : E ⊕ F → E' ⊕ F')
    (hpick : ∀ l,pick l∈(S.wire l).edges)
    (hbad : ∀ x y,sameLabelOff D x y → sameLabelOff D' (pick x) (pick y))
    (hClean : ∀ z∈CleanTrace D,S.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (A : GramMat (E' ⊕ F')) (hA : A∈C3Target D')
    (hZero : ∀ e∉S.edges,∀ y,A e y=0) : A∈C3Gram D' := by
  let B : GramMat (E ⊕ F) := fun x y => A (pick x) (pick y)
  have hc (y : E' ⊕ F') : (fun e => A e y)∈cycle (merged D') := hA.2.1 _
  have hca (y : E' ⊕ F') : (fun e => A y e)∈cycle (merged D') :=
    (funext (fun e => hA.1 e y)) ▸ hc y
  have hz (y : E' ⊕ F') (e : E' ⊕ F') (h : e∉S.edges) : A y e=0 :=
    (hA.1 y e).trans (hZero e h y)
  have hB : B∈ C3Target D := by
    refine ⟨fun _ _ => hA.1 _ _,?_,fun _ _ h => hA.2.2 _ _ (hbad _ _ h)⟩
    intro y
    exact S.compress_cycle pick hpick (fun e => A e (pick y)) (hc (pick y))
      (fun e h => hZero e h (pick y))
  have hre : PortCoordinates.doubleMap S.copyEdges B=A := by
    funext x y
    change S.copyEdges (fun i => S.copyEdges (fun j => A (pick i) (pick j)) y) x = A x y
    have hh (i : E ⊕ F) : S.copyEdges (fun j => A (pick i) (pick j)) y=A (pick i) y :=
      congrFun (S.restore_supported pick hpick (fun e => A (pick i) e) (hca (pick i)) (hz (pick i))) y
    simp_rw [hh]
    exact congrFun (S.restore_supported pick hpick (fun e => A e y) (hc y)
      (fun e h => hZero e h y)) x
  have hLift : (C3Gram D).map (PortCoordinates.doubleMap S.copyEdges) ≤ C3Gram D' := by
    unfold C3Gram
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [PortCoordinates.doubleMap_square]
    exact Submodule.subset_span ⟨S.copyEdges z,hClean z hz,rfl⟩
  exact hLift ⟨B,hOld.symm ▸ hB,hre⟩

/-- The ear transition is complete whenever the stated physical old subdivision
and old path lifts exist, and its only new edge is the specified internal edge. -/
theorem c3_single_internal_ear
    [Fintype U'] [Fintype C'] [Fintype E'] [Fintype F']
    (pick : E ⊕ F → E' ⊕ F') (hpick : ∀ l,pick l∈(S.wire l).edges)
    (hbad : ∀ x y,sameLabelOff D x y → sameLabelOff D' (pick x) (pick y))
    (hClean : ∀ z∈CleanTrace D,S.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (f : E') (hnew : ∀ e∉S.edges,e=.inl f)
    (hG : D'.inside.IsSimple) (conn : FullConnection D') (hC : 3 ≤ Fintype.card C')
    (hu : ∀ x y,x≠y → Nonempty (D'.inside.Path x y)) :
    C3Gram D' = C3Target D' := by
  have hFin : finNew = instFintypeSum E' F' := Subsingleton.elim _ _
  subst finNew
  apply TripodRank.exact_of_projection _ _ (rowMap (.inl f))
    (gram_subset_target D') _ (c3_ear_internal_projection D' hG conn hC hu f)
  intro A hA
  apply c3_subdivision_zero_kernel D D' S pick hpick hbad hClean hOld A hA.1
  intro e he y
  rw [hnew e he,hA.1.1]
  exact congrFun (show rowMap (.inl f) A=0 from hA.2) y

/-- Leg-ending ear, including additional old legs carrying the same label. -/
theorem c3_single_foot_ear
    [Fintype U'] [Fintype C'] [Fintype E'] [Fintype F']
    (pick : E ⊕ F → E' ⊕ F') (hpick : ∀ l,pick l∈(S.wire l).edges)
    (hbad : ∀ x y,sameLabelOff D x y → sameLabelOff D' (pick x) (pick y))
    (hClean : ∀ z∈CleanTrace D,S.copyEdges z∈CleanTrace D')
    (hOld : C3Gram D = C3Target D)
    (f : F') (hnew : ∀ e∉S.edges,e=.inr f)
    (hG : D'.inside.Loopless) (conn : FullConnection D')
    (b : C') (hb : b≠(D'.foot f).2)
    (hu : ∀ x y,x≠y → Nonempty (D'.inside.Path x y)) :
    C3Gram D' = C3Target D' := by
  apply TripodRank.exact_of_projection _ _ (rowMap (.inr f))
    (gram_subset_target D') _ (c3_ear_foot_projection D' hG conn f b hb hu)
  intro A hA
  apply c3_subdivision_zero_kernel D D' S pick hpick hbad hClean hOld A hA.1
  intro e he y
  rw [hnew e he,hA.1.1]
  exact congrFun (show rowMap (.inr f) A=0 from hA.2) y

end
end Kuratowski.LabelContraction
#print axioms Kuratowski.Subdivision.wire_value_constant
#print axioms Kuratowski.Subdivision.compress_cycle
#print axioms Kuratowski.LabelContraction.c3_subdivision_zero_kernel
#print axioms Kuratowski.LabelContraction.c3_single_internal_ear
#print axioms Kuratowski.LabelContraction.c3_single_foot_ear

