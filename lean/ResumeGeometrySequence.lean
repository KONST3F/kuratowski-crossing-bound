import ResumeGeometryPhase

/-! Strict comparison on compressed side sectors is valid in the
physical pre-graft face list. Equal mark sectors are ordered by the
common physical order on the core terminals. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (n : P.M.Segment → ℕ)

def gapSite : P.Gap n → P.M.Landing
  | .inl a => .inl (site P.D (P.atSite a))
  | .inr (⟨s,_⟩,b) => .inr (s,b)

theorem at_mark (x : On P.D) {i : k.Edge} (h : site P.D x = .inr i) :
    ∃ j, x = P.M.positions P.D (.inr ⟨i,j⟩) := by
  obtain ⟨v,rfl⟩ := (P.M.positions P.D).surjective x
  rcases v with v|⟨i',j⟩
  · rw [site_branch _ _ (a:=v) rfl] at h
    contradiction
  · rw [site_mark _ _ (P.M.mark_interior P.D i' j)] at h
    cases h
    exact ⟨_,rfl⟩

namespace Seating
variable {P} (A : P.Seating)

def gapRoom : P.Gap n → ℕ
  | .inl s => A.seats s
  | .inr (⟨s,_⟩,b) => P.M.roomId s b

theorem gap_at (x : P.Gap n) : Sum.inr x ∈ A.boundary n (A.gapRoom n x) := by
  rcases x with s|⟨⟨i,j⟩,b⟩
  · exact A.terminal_in n s
  · exact A.track_in n i b j

theorem grade_record {x : P.Gap n} {r : ℕ} (hr : A.gapRoom n x = r) :
    ∃ h ∈ P.M.here r, ∃ t,
      (A.posts n).post x = P.M.travel P.D n h t ∧
      P.M.grade P.D n r h t = P.M.spot r (P.gapSite n x) := by
  subst r
  rcases x with s|⟨⟨i,j⟩,b⟩
  · have H := A.position_shape n s
    obtain ⟨v,hv⟩ := (P.M.positions P.D).surjective (P.atSite s)
    change ∃ h ∈ P.M.here (A.seats s), ∃ t,
      A.position n s = P.M.travel P.D n h t ∧
      P.M.grade P.D n (A.seats s) h t = P.M.spot (A.seats s) (.inl (site P.D (P.atSite s)))
    rw [←hv] at H ⊢
    rw [landing,Equiv.symm_apply_apply] at H
    rcases v with v|⟨i,j⟩
    · obtain ⟨h,hh,het,ht⟩ := H
      rw [site_branch _ _ (a:=v) rfl]
      exact ⟨_,hh,_,ht,P.M.corner_grade P.D n hh het⟩
    · obtain ⟨e,he⟩ := H
      rw [site_mark _ _ (P.M.mark_interior P.D i j)]
      have hs := P.M.side_in (.inl i) (P.M.markSide i)
      rw [P.M.side_mark,←e] at hs
      refine ⟨_,hs,stepNumber (j.castAdd (n (.inl i))) (P.M.markSide i),he,?_⟩
      rw [grade,spot,P.M.phase_mark]
  · refine ⟨_,P.M.side_in i b,stepNumber (j.natAdd (P.M.span P.D i)) b,rfl,?_⟩
    rw [grade,gapSite,spot,P.M.phase_window]

theorem by_spot {r : ℕ} {a b : P.Gap n} (ha : A.gapRoom n a = r) (hb : A.gapRoom n b = r)
    (h : P.M.spot r (P.gapSite n a) < P.M.spot r (P.gapSite n b)) :
    [Sum.inr a,Sum.inr b].Sublist (A.boundary n r) := by
  obtain ⟨s,hs,i,he,ei⟩ := A.grade_record n ha
  obtain ⟨t,ht,j,hf,ej⟩ := A.grade_record n hb
  apply A.post_pair n
  rw [he,hf]
  exact P.M.separated _ _ hs ht (by rwa [ei,ej])

theorem mark_record {s : P.MouthSlot} {i : k.Edge}
    (j : Fin (P.M.count P.D i)) (hs : P.atSite s = P.M.positions P.D (.inr ⟨i,j⟩)) :
    A.seats s = P.M.markFace i ∧ A.position n s =
      P.M.along P.D n (.inl i) (j.castAdd (n (.inl i))) (P.M.markSide i) := by
  have H := A.position_shape n s
  rw [hs,landing,Equiv.symm_apply_apply] at H
  exact H

theorem by_mark {s t : P.MouthSlot} {i : k.Edge} (hs : site P.D (P.atSite s) = .inr i)
    (ht : site P.D (P.atSite t) = .inr i)
    (h : if P.M.readUp i then (P.atSite s).val < (P.atSite t).val
      else (P.atSite t).val < (P.atSite s).val) :
    [Sum.inr (.inl s),Sum.inr (.inl t)].Sublist (A.boundary n (P.M.markFace i)) := by
  obtain ⟨j,hj⟩ := P.at_mark _ hs
  obtain ⟨l,hl⟩ := P.at_mark _ ht
  have he := (A.mark_record n j hj).2
  have hf := (A.mark_record n l hl).2
  apply A.post_pair n
  change [A.position n s,A.position n t].Sublist _
  rw [he,hf,←P.M.side_mark i]
  apply P.M.along_order
  simp only [hj,hl,Mode.readUp,beq_iff_eq] at h
  have H := P.directed_marks i j l h
  cases h₀ : P.M.markSide i <;> rw [h₀] at H <;> exact H

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.by_spot
#print axioms Kuratowski.OnePart.Plan.Seating.by_mark
