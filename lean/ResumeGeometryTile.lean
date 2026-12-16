import ResumeGeometryClose

/-! A crossing is introduced only when its two chords originally
alternate. All four fresh darts remain tracked. In particular every new
vertex is attached to the existing boundary by actual ribbons. -/

namespace Kuratowski.Rotation.Sweep.Board
open RoomSeams Classical
noncomputable section

variable {α I K Z : Type} [DecidableEq α] {T : Board α I} {P : T.Pivot}
variable (A : Frame P) (S : Stock α I K Z)

structure Tile where
  turn : Turn A
  ports : [turn.a,turn.u,turn.v,turn.d] = S.tile P.lead turn.j

namespace Tile
variable {A S} (B : Tile A S)
abbrev t := B.turn

theorem nodes (x : α) (h : x ∈ [B.t.a,B.t.u,B.t.v,B.t.d]) :
    S.vertex x = S.node (P.lead,B.t.j) :=
  S.tile_loc (B.ports ▸ h)

theorem colours : S.colour B.t.a = S.ink P.lead ∧ S.colour B.t.u = S.ink B.t.j ∧
    S.colour B.t.v = S.ink P.lead ∧ S.colour B.t.d = S.ink B.t.j := by
  have H := (congrArg (List.map S.colour) B.ports).trans (S.tile_tint _ _)
  simpa only [List.map_cons,List.map_nil,List.cons.injEq,and_true,t] using H

theorem disjoint {x : α} (h : x ∈ [B.t.a,B.t.u,B.t.v,B.t.d]) : x ∉ T.word := by
  intro hn
  rw [← A.word] at hn
  exact (List.nodup_append.mp B.t.clean).2.2 x hn x h rfl

theorem later {x : α} (h : B.t.board.used x) :
    x = B.t.v ∨ x = B.t.u ∨ (T.used x ∧ x ≠ A.C.x ∧ x ≠ A.C.y) := by
  obtain ⟨p,hp,rfl⟩ := h
  by_cases h₁ : p = (P.lead,false)
  · subst p
    exact .inl B.t.fresh_lead
  by_cases h₂ : p = P.next
  · subst p
    exact .inr (.inl B.t.fresh_next)
  rw [B.t.untouched p h₁ h₂]
  exact .inr (.inr ⟨⟨p,hp,rfl⟩,
    fun he => h₁ (T.unique p _ hp P.member (he.trans A.first)),
    fun he => h₂ (T.unique p _ hp P.next_mem (he.trans A.second))⟩)

theorem slots (x : α) :
    (x ∈ [A.C.x,B.t.a,B.t.d,A.C.y] ∨ B.t.board.used x) ↔
      T.used x ∨ x ∈ [B.t.a,B.t.u,B.t.v,B.t.d] := by
  have hx : T.used A.C.x := ⟨_,P.member,A.first.symm⟩
  have hy : T.used A.C.y := ⟨_,P.next_mem,A.second.symm⟩
  have hu : B.t.board.used B.t.u := ⟨_,P.next_mem,B.t.fresh_next⟩
  have hv : B.t.board.used B.t.v := ⟨(P.lead,false),P.member,B.t.fresh_lead⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rintro (h|h)
    · grind
    · have h' := B.later h
      grind
  · rintro (⟨p,hp,rfl⟩|h)
    · by_cases h₁ : p = (P.lead,false)
      · exact .inl (.inl ((congrArg T.spot h₁).trans A.first.symm))
      by_cases h₂ : p = P.next
      · exact .inl (.inr (.inr (.inr ((congrArg T.spot h₂).trans A.second.symm))))
      exact .inr ⟨p,hp,B.t.untouched p h₁ h₂⟩
    · grind

theorem quiet (x : α) (hx : x ∈ [A.C.x,B.t.a,B.t.d,A.C.y]) : ¬ B.t.board.used x := by
  have hn := (List.nodup_append.mp B.t.clean).2.1
  have hx' : A.C.x ∉ [B.t.a,B.t.u,B.t.v,B.t.d] := fun h => B.disjoint h A.x_mem
  have hy' : A.C.y ∉ [B.t.a,B.t.u,B.t.v,B.t.d] := fun h => B.disjoint h A.y_mem
  have ha : ¬T.used B.t.a := by
    rintro ⟨p,hp,h⟩
    exact B.disjoint (x:=B.t.a) (by simp) (h ▸ T.placed p hp)
  have hd : ¬T.used B.t.d := by
    rintro ⟨p,hp,h⟩
    exact B.disjoint (x:=B.t.d) (by simp) (h ▸ T.placed p hp)
  intro h
  have he := B.later h
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false] at hn hx' hy' hx
  grind

theorem clean : (T.word ++ [[B.t.a,B.t.u,B.t.v,B.t.d]].flatten).Nodup := by
  rw [← A.word]
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using B.t.clean

theorem unique : [A.C.x,B.t.a,B.t.d,A.C.y].Nodup := by
  have hn := (List.nodup_append.mp B.t.clean).2.1
  have hx' : A.C.x ∉ [B.t.a,B.t.u,B.t.v,B.t.d] := fun h => B.disjoint h A.x_mem
  have hy' : A.C.y ∉ [B.t.a,B.t.u,B.t.v,B.t.d] := fun h => B.disjoint h A.y_mem
  have hxy := A.x_ne_y
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false] at hn hx' hy' ⊢
  grind

def pass (h : S.Ready T) : S.Passage T where
  peel := (A.C.swap B.t.a B.t.u B.t.v B.t.d B.t.clean).reword A.word
  next := B.t.board
  word := rfl
  inherited := B.t.inherited
  clean := B.clean
  recorded w hw := ⟨P.lead,B.t.j,B.t.clash,B.t.uncrossed,(List.mem_singleton.mp hw).trans B.ports⟩
  single _ hu _ hv := (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
  unique := B.unique
  slots x := by
    change (x ∈ [A.C.x,B.t.a,B.t.d,A.C.y] ∨ B.t.board.used x) ↔
      T.used x ∨ x ∈ [[B.t.a,B.t.u,B.t.v,B.t.d]].flatten
    rw [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact B.slots x
  quiet := B.quiet
  colours p hp := by
    rcases List.mem_cons.mp hp with he|he
    · subst p
      change S.vertex A.C.x ≠ S.vertex B.t.a ∧ S.colour A.C.x = S.colour B.t.a
      rw [B.nodes B.t.a (by simp)]
      exact ⟨(h.available _ _ B.t.clash _ A.x_mem).symm,by rw [A.first,h.paint _ P.member,B.colours.1]⟩
    · obtain rfl := List.mem_singleton.mp he
      change S.vertex B.t.d ≠ S.vertex A.C.y ∧ S.colour B.t.d = S.colour A.C.y
      rw [B.nodes B.t.d (by simp)]
      exact ⟨h.available _ _ B.t.clash _ A.y_mem,by
        rw [A.second,h.paint _ P.next_mem,B.t.next,B.colours.2.2.2]⟩
  attached U hu hstart x hx := by
    have H : U (S.vertex B.t.a) := (hu (A.C.x,B.t.a) List.mem_cons_self).mp (hstart _ A.x_mem)
    change x ∈ [[B.t.a,B.t.u,B.t.v,B.t.d]].flatten at hx
    rw [List.flatten_cons,List.flatten_nil,List.append_nil] at hx
    rw [B.nodes x hx,← B.nodes B.t.a (by simp)]
    exact H

theorem ready (h : S.Ready T) : S.Ready (B.pass h).next := by
  apply (B.pass h).ready h
  · intro p hp
    change S.colour (B.t.board.spot p) = _
    by_cases h₁ : p = (P.lead,false)
    · rw [h₁,B.t.fresh_lead]
      exact B.colours.2.2.1
    by_cases h₂ : p = P.next
    · rw [h₂,B.t.fresh_next,B.t.next]
      exact B.colours.2.1
    rw [B.t.untouched p h₁ h₂,h.paint _ hp]
  · intro i hi
    change S.vertex (B.t.board.spot (i,false)) ≠ S.vertex (B.t.board.spot (i,true))
    rw [B.t.untouched (i,true) (by simp) (by simp [B.t.next])]
    by_cases h₁ : (i,false) = (P.lead,false)
    · rw [h₁,B.t.fresh_lead,B.nodes B.t.v (by simp)]
      exact h.available _ _ B.t.clash _ (T.placed _ hi)
    by_cases h₂ : (i,false) = P.next
    · rw [h₂,B.t.fresh_next,B.nodes B.t.u (by simp)]
      exact h.available _ _ B.t.clash _ (T.placed _ hi)
    rw [B.t.untouched _ h₁ h₂]
    exact h.separate i hi

end Tile
end
end Kuratowski.Rotation.Sweep.Board
