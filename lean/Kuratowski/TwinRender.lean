import Kuratowski.PaintRows

/-! The no-bend spherical bridge used in simultaneous edge expansion. -/
namespace Kuratowski.Twin
open Classical Rotation PlanarizationSeed SupportCuts PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem render : Render := by
  intro α V E _ _ G F O T R φ vertex S h p ends good
  let L : List (Ordinary V Empty ⊕ Fin T.length) :=
    (Finset.univ.toList.map fun v : V => .inl (.inl v)) ++
      ((List.finRange T.length).map Sum.inr)
  let g : Ordinary V Empty ⊕ Fin T.length → List α :=
    Sum.elim (Sum.elim vertex Empty.elim) (fun k => (T.get k).word)
  have all : ∀ z,z∈L := by
    rintro ((v|e)|k)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, by simp,rfl⟩)
    · exact e.elim
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨k,by simp,rfl⟩)
  have hp : (L.map g).Perm (O++T.map Quad.word) := by
    simp only [L,List.map_append,List.map_map]
    change (Finset.univ.toList.map vertex ++
      (List.finRange T.length).map (Quad.word ∘ T.get)).Perm _
    rw [← List.map_map,List.map_get_finRange]
    exact p.append_right _
  let H := Rows.of_perm S.nd S.words all hp
  obtain ⟨D,cost⟩ := render_rows H S h ends (fun e => e.elim)
    (fun k => φ (T.get k).x) (fun k => φ (T.get k).y) (by
      intro k
      obtain ⟨hx,hy,_⟩ := good _ (List.get_mem T k)
      change (T.get k).word.map φ = _
      simp only [Quad.word,List.map_cons,List.map_nil,hx,hy]) (fun k => (good _ (List.get_mem T k)).2.2)
  refine ⟨D,fun w => ?_⟩
  rw [cost,← List.sum_ofFn]
  exact congrArg List.sum ((List.map_ofFn (g:=Quad.price φ w) (f:=T.get)).symm.trans
    (congrArg (List.map (Quad.price φ w)) (List.ofFn_get T)))

#print axioms render
end
end Kuratowski.Twin
