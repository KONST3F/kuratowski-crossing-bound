import SpliceFinishRows

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) {p q kl kr : ℕ}

theorem renders_order [Fintype V]
    (hs : Touch G (Z.left∪Z.right) Z.s) (ht : Touch G (Z.left∪Z.right) Z.t)
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr)
    (c : List (Option (Option (SumEdges Z)))) :
    (c :: midRows Z w L R).Perm (Finset.univ.toList.map (rowTogether Z w L R c)) := by
  let src : Vert G (Z.left∪Z.right) := ⟨Z.s,hs⟩
  let snk : Vert G (Z.left∪Z.right) := ⟨Z.t,ht⟩
  let l := sideLift Z (S:=Z.left) Finset.subset_union_left hs ht
  let r := sideLift Z (S:=Z.right) Finset.subset_union_right hs ht
  let out := rowTogether Z w L R c
  have offL (x : SideV G Z.left Z.s Z.t) (h : x ∈ L.mid) :
      Touch G Z.left x.val ∧ x.val ≠ Z.s ∧ x.val ≠ Z.t := by
    obtain ⟨hs,ht⟩ := (L.mid_full x).mp h
    exact ⟨((touch_side_iff G _ _ _ _).mp x.property).resolve_right (fun k => k.elim hs ht),hs,ht⟩
  have offR (x : SideV G Z.right Z.s Z.t) (h : x ∈ R.mid) :
      Touch G Z.right x.val ∧ x.val ≠ Z.s ∧ x.val ≠ Z.t := by
    obtain ⟨hs,ht⟩ := (R.mid_full x).mp h
    exact ⟨((touch_side_iff G _ _ _ _).mp x.property).resolve_right (fun k => k.elim hs ht),hs,ht⟩
  have houtL (x) (hx : x∈L.mid) : out (l x) = L.row x := by
    obtain ⟨h,hs,ht⟩ := offL x hx
    simp [out,rowTogether,l,sideLift_val,hs,ht,h,fromBase]
  have houtR (x) (hx : x∈R.mid) : out (r x) = R.row x := by
    obtain ⟨h,hs,ht⟩ := offR x hx
    have nl : ¬Touch G Z.left x.val := fun hl => (Z.common x.val hl h).elim hs ht
    simp [out,rowTogether,r,sideLift_val,hs,ht,nl,fromBase]
  have ns : src ∉ L.mid.map l ++ R.mid.map r := by
    intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact (offL x hx).2.1 (congrArg Subtype.val he)
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact (offR x hx).2.1 (congrArg Subtype.val he)
  have nt : snk ∉ L.mid.map l ++ R.mid.map r := by
    intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact (offL x hx).2.2 (congrArg Subtype.val he)
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact (offR x hx).2.2 (congrArg Subtype.val he)
  have nst : snk ≠ src := fun h => Z.distinct.symm (congrArg Subtype.val h)
  let vs := snk :: src :: (L.mid.map l ++ R.mid.map r)
  have hnd : vs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨ns,?_⟩⟩
    · exact fun h => (List.mem_cons.mp h).elim nst nt
    · refine List.nodup_append.mpr ⟨L.mid_nodup.map l.injective,R.mid_nodup.map r.injective,?_⟩
      intro a ha b hb he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hlu,hsu,htu⟩ := offL u hu
      obtain ⟨hrv,_,_⟩ := offR v hv
      have hh : u.val=v.val := congrArg Subtype.val he
      exact (Z.common u.val hlu (hh.symm ▸ hrv)).elim hsu htu
  have hv (x : Vert G (Z.left∪Z.right)) : x ∈ vs := by
    by_cases h1 : x.val=Z.s
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (Subtype.ext h1)))
    by_cases h2 : x.val=Z.t
    · exact List.mem_cons.mpr (.inl (Subtype.ext h2))
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    rcases (touch_union_iff G _ _ _).mp x.property with h|h
    · let u := fromBase Z x.val h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u,(L.mid_full u).mpr ⟨h1,h2⟩,Subtype.ext rfl⟩)
    · let v := fromBase Z x.val h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v,(R.mid_full v).mpr ⟨h1,h2⟩,Subtype.ext rfl⟩)
  have hperm : vs.Perm (Finset.univ : Finset (Vert G (Z.left∪Z.right))).toList :=
    (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr (by intro x; simp [hv])
  have heq : vs.map out = c :: midRows Z w L R := by
    have xs : out src = centerRow Z w L R := by simp [out,src,rowTogether]
    have xt : out snk = c := by simp [out,snk,rowTogether,Z.distinct.symm]
    simp only [vs,List.map_cons,List.map_append,List.map_map,xs,xt,midRows,Function.comp_def]
    rw [List.map_congr_left houtL,List.map_congr_left houtR]
  rw [← heq]
  exact hperm.map out

end
end Kuratowski.Rotation.Painted
