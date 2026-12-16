import RoomCellCarry

/-! No independently assumed marker IDs: an oriented face with disjoint
half-open physical boundary segments has at most one emitted marker at
each parameter. An open sample also rules out overlap with the new line. -/
namespace Kuratowski.RoomMarkerUnique

open RoomCellCut RoomCellCarry RoomTapeClip RoomTape RoomSignGeometry
open ParabolaCut DartSignRun DartInterior BoundaryEmitter AffineSubdivision DartContactAssembly

variable {D : Type}

/-- Adjacent sides may share their final/initial vertex. Taking each side
half-open records that shared vertex exactly once. -/
structure SimpleSideWord (phys : D→Segment Plane) (w : List D) : Prop where
  uniqueDart : w.Nodup
  halfOpenDisjoint : ∀ a∈w, ∀ b∈w, a≠b → ∀ u v : ℝ,
    0≤u → u<1 → 0≤v → v<1 → (phys a).at u≠(phys b).at v

noncomputable def edgeContact (g : AffineScalar Plane) (e : Segment Plane) : Option Plane :=
  if opposite (g.value e.start) (g.value e.finish) then some (e.at (root g e))
  else if g.value e.start=0 then some e.start else none

theorem emit_mark_list (g : AffineScalar Plane) (d : D) (e : Segment Plane) :
    (emit g d e).filterMap Atom.reserve?=(edgeContact g e).toList := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,edgeContact,ite_eq_left h,ite_eq_left h]
    rfl
  · simp only [emit,edgeContact,h,ite_false]
    by_cases hz : g.value e.start=0 <;> simp [hz,Atom.reserve?]

theorem EdgeContact.occurs_at (g : AffineScalar Plane) (e : Segment Plane) {x : Plane}
    (hx : x∈edgeContact g e) : ∃ t : ℝ, 0≤t ∧ t<1 ∧ x=e.at t := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have H := root_inside g e h
    exact ⟨_,H.1.le,H.2.1,by simpa [edgeContact,h] using hx.symm⟩
  · rw [edgeContact,ite_eq_right h] at hx
    by_cases hz : g.value e.start=0
    · exact ⟨0,le_rfl,zero_lt_one,by simpa [hz,Segment.at] using hx.symm⟩
    · simp [hz] at hx

theorem EdgeContact.zero (g : AffineScalar Plane) (e : Segment Plane) {x : Plane}
    (hx : x∈edgeContact g e) : g.value x=0 := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have K : x=e.at (root g e) := by simpa [edgeContact,h] using hx.symm
    rw [K]
    exact (root_inside g e h).2.2
  · rw [edgeContact,ite_eq_right h] at hx
    by_cases hz : g.value e.start=0
    · have hX : x=e.start := by simpa [hz] using hx.symm
      exact hX.symm ▸ hz
    · simp [hz] at hx

theorem params_filterMap (g : AffineScalar Plane) (phys : D→Segment Plane) (w : List D) :
    parameters (emitBoundary g phys w)=
      w.filterMap (fun d => (edgeContact g (phys d)).map Prod.fst) := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    rw [parameters,emitBoundary,List.flatMap_cons,List.filterMap_append,emit_mark_list,List.map_append]
    change ((edgeContact g (phys d)).toList.map Prod.fst) ++ parameters (emitBoundary g phys ds)
      = (d::ds).filterMap _
    rw [ih]
    cases he : edgeContact g (phys d) with
    | none => simp [he]
    | some x => simp [he]

theorem filterMap_nodup_local {A B : Type} (w : List A) (f : A→Option B) (hN : w.Nodup)
    (h : ∀ a∈w, ∀ b∈w, ∀ x, x∈f a → x∈f b → a=b) :
    (w.filterMap f).Nodup := by
  induction w with
  | nil => simp
  | cons d ds ih =>
    have H := List.nodup_cons.mp hN
    have I := ih H.2 (fun a ha b hb x => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) x)
    cases he : f d with
    | none => simpa [List.filterMap_cons,he] using I
    | some x =>
      rw [List.filterMap_cons,he]
      apply List.nodup_cons.mpr
      refine ⟨?_,I⟩
      intro hx
      obtain ⟨b,hb,hx'⟩ := List.mem_filterMap.mp hx
      have E := h d List.mem_cons_self b (List.mem_cons_of_mem _ hb) x (by simp [he]) hx'
      exact H.1 (E.symm ▸ hb)

theorem SimpleSideWord.distinct_parameters {H : ℝ} (p : Chord H)
    {phys : D→Segment Plane} {w : List D} (h : SimpleSideWord phys w) :
    (parameters (emitBoundary p.line phys w)).Nodup := by
  rw [params_filterMap]
  apply filterMap_nodup_local _ _ h.uniqueDart
  intro a ha b hb t hA hB
  have Pull (e : Segment Plane) (h : t∈(edgeContact p.line e).map Prod.fst) :
      ∃ u : ℝ, 0≤u ∧ u<1 ∧ p.point t=e.at u := by
    rcases he : edgeContact p.line e with _|x
    · simp [he] at h
    · have hx : x∈edgeContact p.line e := he
      have hT : x.1=t := by simpa [he] using h
      have X : x=p.point t := by
        have K := ClipFrontier.on_line_is_point p (EdgeContact.zero p.line e hx)
        rwa [hT] at K
      obtain ⟨u,hu,hU,hE⟩ := EdgeContact.occurs_at p.line e hx
      exact ⟨u,hu,hU,X.symm.trans hE⟩
  obtain ⟨u,hu,hU,U⟩ := Pull (phys a) hA
  obtain ⟨v,hv,hV,V⟩ := Pull (phys b) hB
  by_contra hne
  exact h.halfOpenDisjoint a ha b hb hne u v hu hU hv hV (U.symm.trans V)

/-- Every ordinary segment on a genuinely cut old face has a nonzero
endpoint against the chord line: both zeros would put the strict-left
interior sample on the supporting line of that segment. -/
theorem no_overlap_from_sample {H : ℝ} (p : Chord H) (e : Segment Plane)
    (sample : ℝ) (left : leftOf e (p.point sample)) :
    p.line.value e.start≠0 ∨ p.line.value e.finish≠0 := by
  by_contra hn
  push Not at hn
  obtain ⟨hA,hB⟩ := hn
  have E₁ := ClipFrontier.on_line_is_point p hA
  have E₂ := ClipFrontier.on_line_is_point p hB
  unfold leftOf at left
  have K : det (e.finish-e.start) (p.point sample-e.start) =
      det (p.point e.finish.1-p.point e.start.1) (p.point sample-p.point e.start.1) := by
    congr 1 <;> congr 1
  rw [K] at left
  rw [Chord.segment_det,p.point_value,mul_zero] at left
  exact (lt_irrefl _) left

end Kuratowski.RoomMarkerUnique

#print axioms Kuratowski.RoomMarkerUnique.SimpleSideWord.distinct_parameters
#print axioms Kuratowski.RoomMarkerUnique.no_overlap_from_sample
