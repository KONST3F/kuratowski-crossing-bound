import Kuratowski.ZeroRaw

/-! Reconstruction of a native dart rotation from a spherical book on
endpoint pairs. The row count and nonisolation ensure one row per vertex. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {W F : FaceBook (V×V)}

omit [Fintype E] in
theorem rows_of_raw (r : Raw W F) (hcount : W.length=Fintype.card V)
    (hi : ∀ d : V×V,d∈W.flatten ↔ Adj G d.1 d.2) (hn : ∀ v,∃ w,Adj G v w) :
    ∃ word : V → List (V×V),
      (Finset.univ.toList.map word).Perm W ∧
      (∀ v,word v ≠ []) ∧ (∀ v d,d∈word v ↔ d∈W.flatten ∧ d.1=v) := by
  have hex (v : V) : ∃ w∈W, w≠[] ∧ ∀ d∈w,d.1=v := by
    obtain ⟨x,hx⟩ := hn v
    obtain ⟨w,hw,hvx⟩ := List.mem_flatten.mp ((hi (v,x)).mpr hx)
    obtain ⟨t,ht⟩ := r.own _ hw
    exact ⟨w,hw,List.ne_nil_of_mem hvx,fun d hd => (ht _ hd).trans (ht _ hvx).symm⟩
  choose word hw hne htail using hex
  have hinj : Function.Injective word := by
    intro x y he
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (hne x)
    exact (htail _ _ hd).symm.trans (htail _ _ (he ▸ hd : d∈word y))
  have hsub : Finset.univ.toList.map word ⊆ W := by
    intro w h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact hw x
  have hp := (((Finset.nodup_toList _).map hinj).subperm hsub).perm_of_length_le
    (by simp [hcount])
  refine ⟨word,hp,hne,?_⟩
  intro v d
  constructor
  · intro hd
    exact ⟨List.mem_flatten.mpr ⟨word v,hw v,hd⟩,htail _ _ hd⟩
  · rintro ⟨hd,hv⟩
    obtain ⟨w,hm,hd⟩ := List.mem_flatten.mp hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr hm)
    rwa [← hv,htail _ _ hd]

theorem sphere_of_raw [Nonempty V] (r : Raw W F) (hG : G.IsSimple)
    (hcount : W.length=Fintype.card V)
    (hi : ∀ d : V×V,d∈W.flatten ↔ Adj G d.1 d.2) (hn : ∀ v,∃ w,Adj G v w) :
    Nonempty (Sphere G) := by
  obtain ⟨word,hp,hne,hw⟩ := rows_of_raw r hcount hi hn
  let : Nonempty (DType E) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w,ha⟩ := hn v
    obtain ⟨d,_⟩ := directed_exists ha
    exact ⟨d⟩
  let g := Function.invFun (directed G)
  have hl : Function.LeftInverse g (directed G) := Function.leftInverse_invFun (directed_inj hG)
  have hr (d : V×V) (hd : d∈W.flatten) : directed G (g d)=d := by
    obtain ⟨a,ha⟩ := directed_exists ((hi d).mp hd)
    change directed G a=d at ha
    rw [← ha,hl]
  let D : DartRotation G (allEdges (E:=E)) := {
    word := fun v => (word v).map g
    nodup := by
      intro v
      have hm : word v ∈ W := hp.mem_iff.mp (List.mem_map.mpr ⟨v,by simp,rfl⟩)
      refine ((List.sublist_flatten_of_mem hm).nodup r.nd).map_on ?_
      intro d hd e he h
      exact (hr d ((hw v d).mp hd).1).symm.trans
        ((congrArg (directed G) h).trans (hr e ((hw v e).mp he).1))
    nonempty := fun v h => hne v (List.map_eq_nil_iff.mp h)
    contents := by
      intro v d
      constructor
      · intro h
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact (congrArg Prod.fst (hr e ((hw v e).mp he).1)).trans ((hw v e).mp he).2
      · intro h
        exact List.mem_map.mpr ⟨directed G d,(hw v _).mpr
          ⟨(hi _).mpr ⟨_,directed_joins _ d⟩,h⟩,hl d⟩
  }
  have hperm : D.initial.Perm (push g W) := by
    simpa only [DartRotation.initial,D,push,List.map_map,Function.comp_def] using
      hp.map (List.map g)
  refine ⟨D,push g F,push_ne _ _ r.faces,?_,?_⟩
  · apply ((hperm.flatMap_right cycleArcs).map _).trans
    apply push_equation g r.eqn
    intro d hd
    have hh := directed_flip G (g d)
    rw [hr d hd] at hh
    rw [← hh,hl]
  · have hh := nodup_perm_same_members D.initial.flatten Finset.univ.toList
      D.initial_nodup (Finset.nodup_toList _) (fun d => by simp [D.dart_mem_initial d])
    have he := (hperm.flatten.symm.trans hh).length_eq
    simp only [push_flat,List.length_map,Finset.length_toList,Finset.card_univ,Dart,
      Fintype.card_prod,Fintype.card_coe,allEdges,Fintype.card_bool] at he
    simp only [push,List.length_map]
    have := r.euler
    omega

#print axioms sphere_of_raw
end
end Kuratowski.Zero
