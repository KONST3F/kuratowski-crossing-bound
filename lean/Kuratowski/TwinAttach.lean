import Kuratowski.TwinCharge

/-! At the original vertices each occurrence on a selected lane gives
one occurrence of each copy. All other endpoint multiplicities are
unchanged, even in the presence of blank slots. -/
namespace Kuratowski.Twin
open Rotation Slot PlanarizationSeed SupportCuts PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V V' E E' : Type} {F : Finset E} {F' : Finset E'}
    {O : FaceBook α} {R : List (α×α)} {P : List (Plate α)}
    {φ : α → Option F} {a : F}
    {L : Extension F F' a} {w : E→ℕ} {v : E'→ℕ}
    {G : Graph V E} {G' : Graph V' E'}

theorem Extension.hits (L : Extension F F' a) (P : List (Plate α))
    (φ : α → Option F) (dir : α → Bool) (x : List α)
    (e : F) (f : F') (hf : L.lift e=f ∨ (e=a ∧ f=L.b)) :
    TaggedVertices.hits F' (L.ink P φ dir) f (x.flatMap (firstPair (flags P φ a)))=
    TaggedVertices.hits F φ e x := by
  apply sum_flat
  intro d _
  have fresh := L.fresh
  have fresh' : ∀ i, L.b≠L.lift i := fun i => Ne.symm (fresh i)
  rcases hf with rfl|⟨rfl,rfl⟩
  · by_cases hp : φ d=some a
    · cases hs : dir d <;>
        simp [firstPair,flags,ink,recolour,hp,hs,L.lift.injective.eq_iff,fresh']
    · cases hs : φ d with
      | none => simp [firstPair,flags,ink,recolour,hs]
      | some i =>
        have hi : i≠a := fun h => hp (by rw [hs,h])
        simp [firstPair,flags,ink,recolour,hs,hi,L.lift.injective.eq_iff]
  · by_cases hp : φ d=some e
    · cases hs : dir d <;> simp [firstPair,flags,ink,recolour,hp,hs,fresh]
    · cases hs : φ d with
      | none => simp [firstPair,flags,ink,recolour,hs]
      | some i =>
        have hi : i≠e := fun h => hp (by rw [hs,h])
        simp [firstPair,flags,ink,recolour,hs,hi,fresh]

structure Corresponds (G : Graph V E) (G' : Graph V' E') (L : Extension F F' a)
    (ρ : V ≃ V') : Prop where
  old : ∀ e : F, G'.Joins (L.lift e).val (ρ (G.ends e.val).1) (ρ (G.ends e.val).2)
  fresh : G'.Joins L.b.val (ρ (G.ends a.val).1) (ρ (G.ends a.val).2)

def raised (P : List (Plate α)) (φ : α → Option F) (a : F) (ρ : V ≃ V')
    (vertex : V → List α) (u : V') := (vertex (ρ.symm u)).flatMap (firstPair (flags P φ a))

theorem Corresponds.ends {ρ : V ≃ V'} (H : Corresponds G G' L ρ)
    (P : List (Plate α)) (φ : α → Option F) (dir : α → Bool)
    (vertex : V → List α) (hV : Ends G F φ vertex) :
    Ends G' F' (L.ink P φ dir) (raised P φ a ρ vertex) := by
  intro u f
  obtain ⟨e,he,hf⟩ :
      ∃ e : F, (L.lift e=f ∨ (e=a ∧ f=L.b)) ∧
        G'.Joins f.val (ρ (G.ends e.val).1) (ρ (G.ends e.val).2) := by
    rcases L.covers f with ⟨e,rfl⟩|rfl
    · exact ⟨e,Or.inl rfl,H.old e⟩
    · exact ⟨a,Or.inr ⟨rfl,rfl⟩,H.fresh⟩
  obtain ⟨x,rfl⟩ := ρ.surjective u
  rw [raised,ρ.symm_apply_apply,L.hits P φ dir _ e f he,hV x e]
  rcases hf with h|h <;> rw [h] <;> simp [ρ.injective.eq_iff,Nat.add_comm]

theorem raised_perm [Fintype V] [Fintype V'] (ρ : V ≃ V') (P : List (Plate α))
    (φ : α → Option F) (a : F) (vertex : V → List α)
    (hO : (Finset.univ.toList.map vertex).Perm O) :
    (Finset.univ.toList.map (raised P φ a ρ vertex)).Perm
      (O.map (List.flatMap (firstPair (flags P φ a)))) := by
  have h : (Finset.univ.toList.map ρ.symm).Perm Finset.univ.toList := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.map ρ.symm.injective (Finset.nodup_toList _))
      (Finset.nodup_toList _)).mpr
    intro x; simp [ρ.symm.surjective x]
  have h' := (h.map vertex).trans hO
  have h₀ := h'.map (List.flatMap (firstPair (flags P φ a)))
  simp only [List.map_map,Function.comp_def] at h₀
  exact h₀

theorem Source.expand [DecidableEq α] [Fintype V] [Fintype V'] (H : Source O P R φ a)
    (h : Render) {ρ : V ≃ V'} (hG : Corresponds G G' L ρ) (vertex : V → List α)
    (hO : (Finset.univ.toList.map vertex).Perm O) (hV : Ends G F φ vertex) :
    ∃ B : Decorated G' F', ∀ w v, L.Balance w v →
      B.bill v=(P.map (Plate.price φ w)).sum := by
  obtain ⟨dir,h₁,h₂⟩ := H.orient
  obtain ⟨B,hB⟩ := h (O.map (List.flatMap (firstPair (flags P φ a))))
    (P.flatMap (Plate.inflate (flags P φ a))) _ _ _ H.layout.result (H.ink_valid L dir h₁)
    (raised_perm ρ P φ a vertex hO) (hG.ends P φ dir vertex hV)
    (by
      intro q hq
      obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hq
      exact (H.turn L dir h₂ t ht).1 q hm)
  refine ⟨B,fun w v hv => (hB v).trans ?_⟩
  exact sum_flat _ _ _ _ (fun t ht => (H.turn L dir h₂ t ht).2 w v hv)

#print axioms Source.expand
end
end Kuratowski.Twin
