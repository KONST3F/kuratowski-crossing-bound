import Kuratowski.PaintRows
import SeamScene

/-! Recovering a labelled drawing from a *bag* of painted cyclic rows.
Equal coloured rows need not be distinguishable. The permutation is
lifted to the actual dart words before assigning any vertex. -/
namespace Kuratowski.Rotation.Painted
open Classical PlanarizationSeed SupportCuts PL.FragmentRecovery Twin
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem assign_rows {Z α β : Type} (L : List Z) (W : FaceBook α)
    (paint : α → β) (g : Z → List β)
    (all : ∀ z,z∈L) (nd : L.Nodup)
    (h : (W.map (List.map paint)).Perm (L.map g)) :
    ∃ f : Z → List α, (L.map f).Perm W ∧ ∀ z,(f z).map paint = g z := by
  have q := congrFun (congrFun (List.eq_map_comp_perm (List.map paint)) (L.map g)) W
  obtain ⟨U,hu,hUW⟩ := q.mpr h.symm
  have len : L.length = U.length := by simpa using congrArg List.length hu
  let f (z : Z) := U[L.idxOf z]'(by rw [←len];exact List.idxOf_lt_length_iff.mpr (all z))
  have eq : L.map f = U := by
    refine List.ext_getElem (by simpa using len) ?_
    intro i hi hu
    rw [List.getElem_map]
    unfold f
    simp only [nd.idxOf_getElem]
  refine ⟨f,eq.symm ▸ hUW,fun z => ?_⟩
  have equal : L.map g = L.map (List.map paint ∘ f) := by
    rw [← List.map_map,eq]
    exact hu
  exact (List.map_inj_left.mp equal z (all z)).symm

variable {α V E : Type} [DecidableEq α] [Fintype E]

private def mark (x : Option E) : Option (Finset.univ : Finset E) :=
  x.map fun e => ⟨e,Finset.mem_univ _⟩

private theorem mark_none {x : Option E} : mark x ≠ none → x ≠ none :=
  fun h e => h (e ▸ rfl)

private theorem mark_eq {x : Option E} {e : (Finset.univ : Finset E)} :
    mark x = some e ↔ x = some e.val := by
  cases x <;> simp [mark,Subtype.ext_iff]

private theorem cash (w : E→ℕ) (x : Option E) :
    Pieces.ticket Finset.univ w (mark x) = x.elim 0 w := by cases x <;> rfl

omit [DecidableEq α] in
private theorem marks [DecidableEq E] (ink : α→Option E)
    (e : (Finset.univ : Finset E)) (u : List α) :
    TaggedVertices.hits Finset.univ (mark ∘ ink) e u = (u.map ink).count (some e.val) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    unfold TaggedVertices.hits at *
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.count_cons,Nat.add_comm]
    simp [mark_eq]

namespace Scene
variable (S : Scene α E)

omit [Fintype E] in
private theorem surface : Surface S.W S.ps := by
  refine ⟨S.clean,S.live,S.words,S.fresh,S.fit,S.conn,S.faces,S.ne,?_,S.euler⟩
  rw [← weave_is_treeMate]
  exact S.arcs

private theorem valid_paint (hn : S.NoLoops) : ValidPaint S.W S.ps (mark ∘ S.ink) := by
  intro a ha hc
  have hc' := mark_none hc
  obtain ⟨b,h|h⟩ := paired_iff.mp (S.covered _ ha hc')
  · rw [treeMate_left_of_mem S.fresh h]
    exact ⟨(S.fit _ h).2.2.symm,congrArg mark (S.paired _ h).symm,hn _ h hc'⟩
  · rw [treeMate_right_of_mem S.fresh h]
    refine ⟨(S.fit _ h).2.2,congrArg mark (S.paired _ h),?_⟩
    rintro ⟨w,hw,h₁,h₂⟩
    exact hn _ h (fun e => hc' ((S.paired _ h).symm.trans e)) ⟨_,hw,h₂,h₁⟩

private def places (V : Type) [Fintype V] (b m : ℕ) :
    List (Ordinary V (Fin b) ⊕ Fin m) :=
  Finset.univ.toList.map (fun v : V => .inl (.inl v)) ++
    (List.finRange b).map (fun i => .inl (.inr i)) ++
    (List.finRange m).map Sum.inr

private theorem full [Fintype V] {b m : ℕ} (z : Ordinary V (Fin b) ⊕ Fin m) :
    z ∈ places V b m := by
  rcases z with ((v|i)|k) <;> simp [places]

private theorem uniq [Fintype V] {b m : ℕ} : (places V b m).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_,?_,?_⟩,?_,?_⟩
  · exact List.Nodup.map (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) (Finset.nodup_toList _)
  · exact List.Nodup.map (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)) (List.nodup_finRange _)
  · simp
  · exact List.Nodup.map (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange _)
  · simp

theorem render [Fintype V] [DecidableEq V] [DecidableEq E]
    (hn : S.NoLoops) (G : Graph V E)
    (atV : V → List (Option E)) (bends : List (Option E))
    (turns : List (Option E × Option E))
    (hp : S.rows.Perm ((Finset.univ.toList.map atV ++ bends.map bend) ++ turns.map turn))
    (hv : ∀ v e, (atV v).count (some e) =
      (if (G.ends e).1=v then 1 else 0)+(if (G.ends e).2=v then 1 else 0))
    (ht : ∀ p∈turns,proper p) :
    ∃ D : Decorated G Finset.univ,∀ w,D.bill w = tab w turns := by
  let L := places V bends.length turns.length
  let g : Ordinary V (Fin bends.length) ⊕ Fin turns.length → List (Option E) :=
    Sum.elim (Sum.elim atV (bend ∘ bends.get)) (turn ∘ turns.get)
  have he : S.rows.Perm (L.map g) := by
    simp only [L,places,List.map_append,List.map_map]
    change S.rows.Perm ((Finset.univ.toList.map atV ++
      (List.finRange bends.length).map (bend ∘ bends.get)) ++
      (List.finRange turns.length).map (turn ∘ turns.get))
    rw [← List.map_map,List.map_get_finRange,← List.map_map,List.map_get_finRange]
    exact hp
  obtain ⟨f,per,rows⟩ := assign_rows L S.W S.ink g full uniq he
  let H := Rows.of_perm S.clean S.words full per
  have hv' : Ends G Finset.univ (mark ∘ S.ink) (fun v => H.word (.inl (.inl v))) := by
    intro v e
    change TaggedVertices.hits _ _ _ (f (.inl (.inl v))) = _
    rw [marks,rows]
    change (atV v).count _ = _
    rw [hv]
    by_cases h₁ : (G.ends e.val).1=v <;> by_cases h₂ : (G.ends e.val).2=v <;> simp [h₁,h₂]
  have hb : ∀ i : Fin bends.length,∃ x,
      (H.word (.inl (.inr i))).map (mark ∘ S.ink)=[x,x] := by
    intro i
    refine ⟨mark (bends.get i),?_⟩
    change (f (.inl (.inr i))).map _ = _
    rw [← List.map_map,rows]
    rfl
  obtain ⟨D,cost⟩ := render_rows H S.surface (S.valid_paint hn) hv' hb
    (fun k => mark (turns.get k).1) (fun k => mark (turns.get k).2) (by
      intro k
      change (f (.inr k)).map _ = _
      rw [← List.map_map,rows]
      rfl) (by
      intro k e h₁ h₂
      exact ht _ (turns.get_mem k) _ (mark_eq.mp h₁) (mark_eq.mp h₂))
  refine ⟨D,fun w => ?_⟩
  rw [cost]
  simp only [cash]
  rw [← List.sum_ofFn]
  exact congrArg List.sum ((List.map_ofFn (g:=fee w) (f:=turns.get)).symm.trans
    (congrArg (List.map (fee w)) (List.ofFn_get turns)))

#print axioms render
end Scene
end
end Kuratowski.Rotation.Painted
