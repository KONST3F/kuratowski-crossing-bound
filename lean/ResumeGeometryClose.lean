import ResumeGeometryPassage

/-! Initial chamber, ghost boundary, and adjacent cancellation step. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α I K Z : Type} [DecidableEq α]

def Peel.reword {w w' : List α} (P : Peel w) (h : w = w') : Peel w' where
  next := P.next
  dead := P.dead
  inner := P.inner
  add := P.add
  exchange := by rw [← h]; exact P.exchange
  count := P.count
  nonempty := P.nonempty

namespace Stock
variable (S : Stock α I K Z) {T : Board α I}

def empty (h : ¬T.active.Nonempty) : S.Finished T where
  chamber := {
    boundary := T.word
    interior := []
    edges := []
    faces := [T.word]
    localDarts := List.nodup_nil
    eligible := by simp [admissiblePairs]
    localBook := by simp [weave,faceArcs]
    disk_counts := rfl }
  boundary := rfl
  clean := by simpa using T.clean
  faces u hu := (List.mem_singleton.mp hu).symm ▸ T.nonempty
  recorded _ hu := by cases hu
  once _ _ hu := by cases hu
  ends _ := by
    constructor
    · intro he; cases he
    · rintro (⟨p,hp,_⟩|he)
      · exact (h ⟨_,hp⟩).elim
      · cases he
  colours _ hu := by cases hu
  attached _ _ _ _ hu := by cases hu

namespace Passage
variable {S} (P : S.Passage T)

theorem ready (h : S.Ready T)
    (paint : ∀ p : I × Bool, p.1 ∈ P.next.active → S.colour (P.next.spot p) = S.ink p.1)
    (apart : ∀ i ∈ P.next.active, S.vertex (P.next.spot (i,false)) ≠ S.vertex (P.next.spot (i,true))) :
    S.Ready P.next where
  paint := paint
  separate := apart
  available i j hc x hx := by
    rw [← P.word] at hx
    have H := P.peel.rearrange.mem_iff.mpr (List.mem_append_right _ hx)
    exact (List.mem_append.mp H).elim (h.available i j (P.inherited i j hc) x) (P.later hc x)

end Passage

end Stock

namespace Board
variable {T : Board α I} {P : T.Pivot} (A : Frame P) {S : Stock α I K Z}

namespace Frame

theorem x_ne_y : A.C.x ≠ A.C.y := by
  intro h
  have he := T.unique (P.lead,false) P.next P.member P.next_mem
    (A.first.symm.trans (h.trans A.second))
  exact P.ordered.ne (congrArg T.rank he)

theorem x_mem : A.C.x ∈ T.word := A.first.symm ▸ T.placed _ P.member

theorem y_mem : A.C.y ∈ T.word := A.second.symm ▸ T.placed _ P.next_mem

variable (h : P.next = (P.lead,true))

theorem close_slots (x : α) : (x ∈ [A.C.x,A.C.y] ∨ (A.close h).board.used x) ↔ T.used x := by
  constructor
  · rintro (hs|⟨p,hp,rfl⟩)
    · rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨_,P.member,A.first.symm⟩
      · exact ⟨_,P.next_mem,A.second.symm.trans (List.mem_singleton.mp hs).symm⟩
    · exact ⟨p,(A.close h).subset hp,rfl⟩
  · rintro ⟨⟨i,b⟩,hp,rfl⟩
    by_cases he : i = P.lead
    · subst i
      cases b
      · exact .inl (List.mem_cons.mpr (.inl A.first.symm))
      · exact .inl (List.mem_cons.mpr (.inr (List.mem_singleton.mpr
          ((congrArg T.spot h.symm).trans A.second.symm))))
    · exact .inr ⟨(i,b),Finset.mem_erase.mpr ⟨he,hp⟩,rfl⟩

theorem close_quiet (x : α) (hx : x ∈ [A.C.x,A.C.y]) : ¬(A.close h).board.used x := by
  rintro ⟨p,hp,he⟩
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
  rcases List.mem_cons.mp hx with hx|hx
  · exact hn (congrArg Prod.fst (T.unique p (P.lead,false) hp P.member (he.trans (hx.trans A.first))))
  · have H := T.unique p P.next hp P.next_mem (he.trans ((List.mem_singleton.mp hx).trans A.second))
    exact hn (congrArg Prod.fst (H.trans h))

def closePass (ready : S.Ready T) : S.Passage T where
  peel := (A.C.close A.clean).reword A.word
  next := (A.close h).board
  word := rfl
  inherited := A.close_sub h
  clean := by simpa [Cut.close,Peel.reword] using T.clean
  recorded _ hu := by cases hu
  single _ hu := by cases hu
  unique := by
    change [A.C.x,A.C.y].Nodup
    simp [A.x_ne_y]
  slots x := by
    change (x ∈ [A.C.x,A.C.y] ∨ (A.close h).board.used x) ↔ T.used x ∨ x ∈ []
    simp only [A.close_slots h,List.mem_nil_iff,or_false]
  quiet := A.close_quiet h
  colours p hp := by
    obtain rfl := List.mem_singleton.mp hp
    change S.vertex A.C.x ≠ S.vertex A.C.y ∧ S.colour A.C.x = S.colour A.C.y
    rw [A.first,A.second,h]
    exact ⟨ready.separate _ P.member,(ready.paint _ P.member).trans (ready.paint (P.lead,true) P.member).symm⟩
  attached _ _ _ _ hu := by cases hu

theorem ready_close (ready : S.Ready T) : S.Ready (A.closePass h ready).next :=
  (A.closePass h ready).ready ready (fun p hp => ready.paint p ((A.close h).subset hp))
    (fun i hi => ready.separate i ((A.close h).subset hi))

end Frame
end Board
end
end Kuratowski.Rotation.Sweep
