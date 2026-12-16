import SpliceHeads

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
variable {V E : Type}

abbrev SideV (G : Graph V E) (S : Finset E) (s t : V) :=
  Vert (G.addVirtual s t) (augmented S)

structure PreparedSide (G : Graph V E) (S U : Finset E) (s t : V) (w : E → ℕ) (p k : ℕ) where
  a : List (Option (Option U))
  b : List (Option (Option U))
  mid : List (SideV G S s t)
  row : SideV G S s t → List (Option (Option U))
  bs : List (Option (Option U))
  ts : List (Option (Option U) × Option (Option U))
  a_quiet : some none ∉ a
  b_quiet : some none ∉ b
  mid_quiet : ∀ v ∈ mid, some none ∉ row v
  mid_full : ∀ v, v ∈ mid ↔ v.val ≠ s ∧ v.val ≠ t
  mid_nodup : mid.Nodup
  a_incidences : ∀ e : U, incidences (some e) a = if e.val∈S then endsCount G s e.val else 0
  b_incidences : ∀ e : U, incidences (some e) b = if e.val∈S then endsCount G t e.val else 0
  row_incidences : ∀ v, ∀ e : U, incidences (some e) (row v) = if e.val∈S then endsCount G v.val e.val else 0
  proper_turns : ∀ x ∈ ts, proper x
  affordable : tab (fun x : Option U => x.elim p (fun y => w y.val)) ts ≤ k
  realised : Real ((some none::a)::(some none::b)::(mid.map row ++ bs.map bend ++ ts.map turn))

private theorem paint_ticket {S U : Finset E} (h : S⊆U) (w : E→ℕ) (p : ℕ) :
    (fun x : Option U => x.elim p (fun y => w y.val)) ∘ sourcePaint h =
      fun e : ↥(Finset.univ : Finset (↥(augmented S))) => augmentedWeight w p e.val.val := by
  funext e
  have he := paintEdge_val h e.val
  change (paintEdge h e.val).elim p (fun y => w y.val) = e.val.val.elim p w
  rw [← he]
  cases paintEdge h e.val <;> rfl

theorem prepared_of_decorated [Fintype V] {G : Graph V E} (s t : V) (hst : s ≠ t)
    {S U : Finset E} (hS : S ⊆ U) (w : E → ℕ) (p k : ℕ)
    (D : Decorated (native (G.addVirtual s t) (augmented S)) Finset.univ)
    (hd : D.bill (fun e => augmentedWeight w p e.val) ≤ k) :
    Nonempty (PreparedSide G S U s t w p k) := by
  let sv : SideV G S s t := ⟨s,(touch_side_iff G S s t s).mpr (.inr (.inl rfl))⟩
  let tv : SideV G S s t := ⟨t,(touch_side_iff G S s t t).mpr (.inr (.inr rfl))⟩
  have hst' : sv ≠ tv := fun h => hst (congrArg Subtype.val h)
  let ls : List (SideV G S s t) := Finset.univ.toList
  let mid := excludeBoth sv tv ls
  let start := sv :: tv :: mid
  have Dp := list_with_poles sv tv hst' ls (Finset.nodup_toList _) (by simp [ls]) (by simp [ls])
  have hall (v : SideV G S s t) : v ∈ start := by
    exact Dp.2.mem_iff.mpr (by simp [ls])
  let ink := sourcePaint hS
  let row := fun v => (normalRow D v).map (Option.map ink)
  let bs := (bends D).map (Option.map ink)
  let ts := (turns D).map (Prod.map (Option.map ink) (Option.map ink))
  have hr : Real ((row sv)::(row tv)::(mid.map row ++ bs.map bend ++ ts.map turn)) := by
    have H := labelled_reink ink (start.map (normalRow D)) (bends D) (turns D)
      (decorated_reorder D start Dp.1 hall)
    simpa only [start,mid,row,bs,ts,List.map_cons,List.map_append,List.map_map,Function.comp_def,List.cons_append,List.append_assoc] using H
  have hv : incidences none (row sv)=1 := by
    have h := side_guide s t hS D sv
    simpa [row,ink,sv,hst.symm] using h
  have ht : incidences none (row tv)=1 := by
    have h := side_guide s t hS D tv
    simpa [row,ink,tv,hst] using h
  obtain ⟨a,b,hs,pa,pb,qa,qb⟩ := two_heads none (row sv) (row tv) _ hr hv ht
  refine ⟨{ a := a, b := b, mid := mid, row := row, bs := bs, ts := ts
            a_quiet := qa, b_quiet := qb, mid_quiet := ?_, mid_full := ?_
            mid_nodup := (Finset.nodup_toList _).filter _
            a_incidences := ?_, b_incidences := ?_, row_incidences := ?_
            proper_turns := ?_, affordable := ?_, realised := hs }⟩
  · intro v h
    obtain ⟨_,hs,ht⟩ := (mem_excludeBoth sv tv v ls).mp h
    apply incidence_zero_no_colour
    have hvs : s ≠ v.val := fun H => hs (Subtype.ext H.symm)
    have hvt : t ≠ v.val := fun H => ht (Subtype.ext H.symm)
    simpa [row,ink,hvs,hvt] using side_guide s t hS D v
  · intro v
    simp [mid,ls,Subtype.ext_iff,sv,tv]
  · intro e
    exact (remove_guide_count e _ _ pa).trans (side_colours s t hS D sv e)
  · intro e
    exact (remove_guide_count e _ _ pb).trans (side_colours s t hS D tv e)
  · intro v e
    exact side_colours s t hS D v e
  · intro x hx
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hx
    exact proper_relabel ink x (turns_proper D x hm)
  · dsimp only [ts,ink]
    rw [tab_relabel,paint_ticket,tab_turns D (fun e => augmentedWeight w p e.val)]
    exact hd

end
end Kuratowski.Rotation.Painted
