import ResumeGeometrySide

/-! Exterior incidence census at the actual core vertices. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem rep_lives (x : P.FeetOrExtras) :
    ¬P.OnBase (P.repEdge x) ∧ G.Incident (P.repEdge x).val (P.repSite x).val := by
  rcases x with ⟨C,f⟩|⟨e,b⟩
  · have h : f.edge.val ∈ P.zone (.inl C) := Foot.in_piece P.D F f _
    exact ⟨fun h' => h'.elim
      (fun he => Finset.disjoint_left.mp (P.off_core _) he h)
      (P.off_chord _ h),f.joins.incident_right⟩
  · have hn : ¬P.OnBase (P.repEdge (.inr (e,b))) :=
      fun h => h.elim (P.extra_data e).2.1 (P.extra_data e).2.2.2.2
    exact ⟨hn,by
      cases b
      · exact (P.extra_joins e).incident_left
      · exact (P.extra_joins e).incident_right⟩

theorem slot_lives (x : P.MouthSlot) :
    ¬P.OnBase (P.slotEdge x) ∧ G.Incident (P.slotEdge x).val (P.atSite x).val := by
  rw [←P.slotRep_site,←P.slotRep_edge]
  exact P.rep_lives _

theorem rep_found (v : On P.D) (e : F) (hn : ¬P.OnBase e)
    (hi : G.Incident e.val v.val) :
    ∃ x, P.repEdge x = e ∧ P.repSite x = v := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  by_cases h : OnCore P.D (G.ends e.val).1
  · by_cases h' : OnCore P.D (G.ends e.val).2
    · let i : P.Extra := ⟨e.val,(mem_piece _ _ _ _ _).mpr ⟨e.property,
        (own_baseExtra_iff _ _ _ _ _).mpr ⟨rfl,h₁,h,h',h₂⟩⟩⟩
      change G.Incident i.val v.val at hi
      have hh : (P.lo i).val = v.val ∨ (P.hi i).val = v.val := by
        unfold Graph.Incident at hi
        rcases P.extra_joins i with hj|hj <;> rw [hj] at hi
        · exact hi
        · exact hi.symm
      rcases hh with hh|hh
      · exact ⟨.inr (i,false),rfl,Subtype.ext hh⟩
      · exact ⟨.inr (i,true),rfl,Subtype.ext hh⟩
    · let a : Off P.D := ⟨(G.ends e.val).2,h'⟩
      have hv := hi.resolve_right (fun he => h' (he.symm ▸ v.property))
      exact ⟨.inl ⟨_,⟨e,a,v,rfl,.inr (Prod.ext hv rfl)⟩⟩,rfl,rfl⟩
  · let a : Off P.D := ⟨(G.ends e.val).1,h⟩
    have hv := hi.resolve_left (fun he => h (he.symm ▸ v.property))
    exact ⟨.inl ⟨_,⟨e,a,v,rfl,.inl (Prod.ext rfl hv)⟩⟩,rfl,rfl⟩

theorem slot_found (v : On P.D) (e : F) :
    (∃ x, P.slotEdge x = e ∧ P.atSite x = v) ↔ ¬P.OnBase e ∧ G.Incident e.val v.val := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact P.slot_lives _
  · rintro ⟨hn,hi⟩
    obtain ⟨x,he,hv⟩ := P.rep_found v e hn hi
    refine ⟨P.slotRep.symm x,?_⟩
    rw [←P.slotRep_site,←P.slotRep_edge,Equiv.apply_symm_apply,he,hv]; simp

open Rotation PlanarizationSeed
theorem one_hit {α : Type} {e : F} {w : List α} {φ : α → Option F}
    (clean : w.Nodup) {x : α} (hx : x ∈ w) (hφ : φ x = some e)
    (hu : ∀ y ∈ w, φ y = some e → y = x) : TaggedVertices.hits F φ e w = 1 := by
  let L := w.filter (fun y => decide (φ y = some e))
  have hl : L.Perm [x] := by
    refine (List.perm_ext_iff_of_nodup (clean.filter _) (by simp)).mpr ?_
    intro z
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    exact ⟨fun h => hu _ h.1 h.2,by rintro rfl; exact ⟨hx,hφ⟩⟩
  unfold TaggedVertices.hits
  rw [List.sum_map_ite (fun y => φ y = some e) (fun _ => 1) (fun _ => 0)]
  rw [(hl.map (fun _ => (1 : ℕ))).sum_eq]
  simp

theorem none_hit {α : Type} {e : F} {w : List α} {φ : α → Option F}
    (hu : ∀ y ∈ w, φ y ≠ some e) : TaggedVertices.hits F φ e w = 0 := by
  apply List.sum_eq_zero
  intro i hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
  rw [ite_eq_right (hu _ hy)]

end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.slot_found
#print axioms Kuratowski.OnePart.Plan.one_hit
