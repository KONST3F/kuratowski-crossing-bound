import ResumeGeometrySwap

/-! Composition of a sweep step with a completed chamber. Fresh
crossing vertices are indexed by the two input chords which actually
produce them. No slots of the old skeleton are used up accidentally. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α I K Z : Type} [DecidableEq α]

structure Stock (α I K Z : Type) where
  fresh : (I × I × Fin 4) ↪ α
  vertex : α → K
  colour : α → Z
  ink : I → Z
  node : I × I ↪ K
  location : ∀ i j p, vertex (fresh (i,j,p)) = node (i,j)
  tint : ∀ i j (p : Fin 4), colour (fresh (i,j,p)) = if p=0 ∨ p=2 then ink i else ink j

namespace Stock
variable (S : Stock α I K Z)

def tile (i j : I) := [S.fresh (i,j,0),S.fresh (i,j,1),S.fresh (i,j,2),S.fresh (i,j,3)]

omit [DecidableEq α] in
theorem tile_nodup (i j : I) : (S.tile i j).Nodup := by
  simp [tile]

omit [DecidableEq α] in
theorem tile_tint (i j : I) :
    (S.tile i j).map S.colour = [S.ink i,S.ink j,S.ink i,S.ink j] := by
  simp [tile,S.tint]

omit [DecidableEq α] in
theorem tile_loc {i j : I} {x : α} (h : x ∈ S.tile i j) : S.vertex x = S.node (i,j) := by
  simp only [tile,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact S.location _ _ _

omit [DecidableEq α] in
theorem tile_inj {i j k l : I} (h : S.tile i j = S.tile k l) : (i,j) = (k,l) :=
  S.node.injective ((S.location i j 0).symm.trans (S.tile_loc (h ▸ List.mem_cons_self)))

def sound (p : α × α) : Prop := S.vertex p.1 ≠ S.vertex p.2 ∧ S.colour p.1 = S.colour p.2

def along (U : K → Prop) (ps : List (α×α)) : Prop :=
  ∀ p ∈ ps, U (S.vertex p.1) ↔ U (S.vertex p.2)

variable (T : Board α I)

structure Ready : Prop where
  paint : ∀ p : I × Bool, p.1 ∈ T.active → S.colour (T.spot p) = S.ink p.1
  separate : ∀ i ∈ T.active, S.vertex (T.spot (i,false)) ≠ S.vertex (T.spot (i,true))
  available : ∀ i j, T.clashes i j → ∀ x ∈ T.word, S.node (i,j) ≠ S.vertex x

structure Finished where
  chamber : Chamber (α:=α)
  boundary : chamber.boundary = T.word
  clean : (T.word ++ chamber.interior.flatten).Nodup
  faces : ∀ u ∈ chamber.faces, u ≠ []
  recorded : ∀ w ∈ chamber.interior, ∃ i j, T.clashes i j ∧ w = S.tile i j
  once : ∀ i j, S.tile i j ∈ chamber.interior → S.tile j i ∉ chamber.interior
  ends : ∀ x, x ∈ pairedDarts chamber.edges ↔ T.used x ∨ x ∈ chamber.interior.flatten
  colours : ∀ p ∈ chamber.edges, S.sound p
  attached : ∀ U, S.along U chamber.edges →
    (∀ x ∈ T.word, U (S.vertex x)) → ∀ x ∈ chamber.interior.flatten, U (S.vertex x)

structure Passage where
  peel : Peel T.word
  next : Board α I
  word : peel.next = next.word
  inherited : ∀ i j, next.clashes i j → T.clashes i j
  clean : (T.word ++ peel.inner.flatten).Nodup
  recorded : ∀ w ∈ peel.inner, ∃ i j, T.clashes i j ∧ ¬ next.clashes i j ∧ w = S.tile i j
  single : ∀ u ∈ peel.inner, ∀ v ∈ peel.inner, u = v
  unique : (pairedDarts peel.add).Nodup
  slots : ∀ x, (x ∈ pairedDarts peel.add ∨ next.used x) ↔ T.used x ∨ x ∈ peel.inner.flatten
  quiet : ∀ x ∈ pairedDarts peel.add, ¬ next.used x
  colours : ∀ p ∈ peel.add, S.sound p
  attached : ∀ U, S.along U peel.add →
    (∀ x ∈ T.word, U (S.vertex x)) → ∀ x ∈ peel.inner.flatten, U (S.vertex x)

namespace Passage
variable {S T} (P : S.Passage T) (B : S.Finished P.next)

theorem later {i j : I} (hc : P.next.clashes i j) (u : α)
    (hu : u ∈ P.peel.inner.flatten) : S.node (i,j) ≠ S.vertex u := by
  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp hu
  obtain ⟨k,l,_,hne,rfl⟩ := P.recorded w hw
  intro he
  have H := S.node.injective (he.trans (S.tile_loc h))
  cases H
  exact hne hc

theorem fresh (h : S.Ready T) (x : α) (hx : x ∈ B.chamber.interior.flatten) :
    x ∉ T.word ++ P.peel.inner.flatten := by
  obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp hx
  obtain ⟨i,j,hc,rfl⟩ := B.recorded w hw
  intro hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h.available i j (P.inherited i j hc) _ hg (S.tile_loc hm).symm
  · exact P.later hc _ hg (S.tile_loc hm).symm

theorem add_mem {x : α} (hx : x ∈ pairedDarts P.peel.add) :
    x ∈ T.word ++ P.peel.inner.flatten := by
  apply List.mem_append.mpr
  rcases (P.slots x).mp (.inl hx) with ⟨p,hp,rfl⟩|h
  · exact .inl (T.placed p hp)
  · exact .inr h

theorem quiet_dead (h : S.Ready T) (x : α) (hx : x ∈ P.peel.dead) :
    x ∉ pairedDarts B.chamber.edges := by
  intro hg
  rcases (B.ends x).mp hg with ⟨p,hp,rfl⟩|hm
  · have H := P.peel.rearrange.nodup_iff.mp P.clean
    exact (List.nodup_append.mp H).2.2 _ hx _ (P.word.symm ▸ P.next.placed p hp) rfl
  · exact P.fresh B h _ hm (P.peel.rearrange.mem_iff.mpr (List.mem_append_left _ hx))

theorem all_unique (h : S.Ready T) :
    (pairedDarts (P.peel.add ++ B.chamber.edges)).Nodup := by
  rw [show pairedDarts (P.peel.add ++ B.chamber.edges) =
    pairedDarts P.peel.add ++ pairedDarts B.chamber.edges from List.flatMap_append]
  apply List.nodup_append.mpr
  refine ⟨P.unique,B.chamber.localDarts,?_⟩
  rintro a ha b hb rfl
  rcases (B.ends a).mp hb with hh|hh
  · exact P.quiet a ha hh
  · exact P.fresh B h a hh (P.add_mem ha)

theorem all_slots (x : α) : x ∈ pairedDarts (P.peel.add ++ B.chamber.edges) ↔
    T.used x ∨ x ∈ (P.peel.inner ++ B.chamber.interior).flatten := by
  rw [show pairedDarts (P.peel.add ++ B.chamber.edges) =
    pairedDarts P.peel.add ++ pairedDarts B.chamber.edges from List.flatMap_append]
  rw [List.mem_append,B.ends,← or_assoc,P.slots,or_assoc,List.flatten_append,List.mem_append]

theorem all_paint (p : α × α) (hp : p ∈ P.peel.add ++ B.chamber.edges) : S.sound p :=
  (List.mem_append.mp hp).elim (P.colours p) (B.colours p)

theorem all_ok : admissiblePairs (T.word ++ (P.peel.inner ++ B.chamber.interior).flatten)
    (P.peel.add ++ B.chamber.edges) := by
  intro p hp
  have H (x : α) (hx : x ∈ [p.1,p.2]) :
      x ∈ T.word ++ (P.peel.inner ++ B.chamber.interior).flatten := by
    have hg : x ∈ pairedDarts (P.peel.add ++ B.chamber.edges) := List.mem_flatMap.mpr ⟨p,hp,hx⟩
    rcases (P.all_slots B x).mp hg with ⟨t,ht,rfl⟩|hh
    · exact List.mem_append_left _ (T.placed _ ht)
    · exact List.mem_append_right _ hh
  exact ⟨H _ (by simp),H _ (by simp),fun he => (P.all_paint B p hp).1 (congrArg S.vertex he)⟩

def unwind (h : S.Ready T) : Chamber (α:=α) where
  boundary := T.word
  interior := P.peel.inner ++ B.chamber.interior
  edges := P.peel.add ++ B.chamber.edges
  faces := P.peel.dead :: B.chamber.faces
  localDarts := P.all_unique B h
  eligible := P.all_ok B
  localBook := P.peel.append_exchange B.chamber (B.boundary.trans P.word.symm)
    (fun x hx hp => P.fresh B h x hx (P.add_mem hp)) (P.quiet_dead B h)
  disk_counts := P.peel.append_count B.chamber

def finish (h : S.Ready T) : S.Finished T where
  chamber := P.unwind B h
  boundary := rfl
  clean := by
    change (T.word ++ (P.peel.inner ++ B.chamber.interior).flatten).Nodup
    rw [List.flatten_append,← List.append_assoc]
    exact List.nodup_append.mpr ⟨P.clean,(List.nodup_append.mp B.clean).2.1,
      fun _ hx _ hy he => P.fresh B h _ hy (he ▸ hx)⟩
  faces u hu := by
    rcases List.mem_cons.mp hu with rfl|h'
    · exact P.peel.nonempty
    · exact B.faces u h'
  recorded u hu := by
    rcases List.mem_append.mp hu with h₁|h₂
    · obtain ⟨i,j,hc,_,he⟩ := P.recorded u h₁
      exact ⟨i,j,hc,he⟩
    · obtain ⟨i,j,hc,he⟩ := B.recorded u h₂
      exact ⟨i,j,P.inherited i j hc,he⟩
  once i j hi hj := by
    have earlier (a b : I) (ha : S.tile a b ∈ P.peel.inner) :
        a ≠ b ∧ ¬ P.next.clashes a b := by
      obtain ⟨k,l,hc,hn,he⟩ := P.recorded _ ha
      cases S.tile_inj he
      exact ⟨T.clashes_distinct hc,hn⟩
    have later (a b : I) (ha : S.tile a b ∈ B.chamber.interior) : P.next.clashes a b := by
      obtain ⟨k,l,hc,he⟩ := B.recorded _ ha
      cases S.tile_inj he
      exact hc
    rcases List.mem_append.mp hi with a|a <;> rcases List.mem_append.mp hj with b|b
    · exact (earlier _ _ a).1 (congrArg Prod.fst (S.tile_inj (P.single _ a _ b)))
    · exact (earlier _ _ a).2 (P.next.clashes_symm (later _ _ b))
    · exact (earlier _ _ b).2 (P.next.clashes_symm (later _ _ a))
    · exact B.once i j a b
  ends := P.all_slots B
  colours := P.all_paint B
  attached U hu hstart := by
    have step := P.attached U (fun p hp => hu p (List.mem_append_left _ hp)) hstart
    have hnext (x : α) (hx : x ∈ P.next.word) : U (S.vertex x) := by
      have hh := P.peel.rearrange.mem_iff.mpr (List.mem_append_right _ (P.word.symm ▸ hx))
      exact (List.mem_append.mp hh).elim (hstart x) (step x)
    have tail := B.attached U (fun p hp => hu p (List.mem_append_right _ hp)) hnext
    intro x hx
    change x ∈ (P.peel.inner ++ B.chamber.interior).flatten at hx
    rw [List.flatten_append] at hx
    exact (List.mem_append.mp hx).elim (step x) (tail x)

end Passage
end Stock
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Stock.Passage.finish
