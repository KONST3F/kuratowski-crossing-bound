import ResumeGeometrySupply

/-! Disjointness, activity, and billing of the simultaneous face
refinements. Old darts are never spent by two separate rooms. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α R K Z : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem fee_append (colour : α → Z) (wt : Z → ℕ) (u v : FaceBook α) :
    fee colour wt (u++v) = fee colour wt u + fee colour wt v := by
  simp only [fee,List.map_append,List.sum_append]

namespace Rooms
variable (W : Rooms α R K Z)

def boundaries (rs : List R) : FaceBook α := rs.map fun r => (W.room r).word
abbrev panels (rs : List R) := rs.map W.cell
abbrev inside (rs : List R) := allInterior (W.panels rs)
abbrev links (rs : List R) := allEdges (W.panels rs)
abbrev panes (rs : List R) := allFaces (W.panels rs)

theorem disjoint {r s : R} (h : (W.room r).word.Disjoint (W.room s).word) :
    (W.cell r).work.Disjoint (W.cell s).work := by
  intro x hr hs
  rcases W.work_cases r x hr with ⟨a,ha,rfl⟩|⟨i,j,hx⟩
  · exact h ha ((W.old_work s a).mp hs)
  rcases W.work_cases s x hs with ⟨a,_,rfl⟩|⟨i',j',hy⟩
  · cases hx
  obtain rfl := (Sigma.mk.inj (Sum.inr.inj (hx.symm.trans hy))).1
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (W.room r).nonempty
  exact h ha ha

theorem word_clean (r : R) : (W.cell r).work.Nodup := by
  rw [Chamber.work,W.boundary]
  exact (W.compiled r).clean

variable {rs : List R}

theorem work_clean (hn : (W.boundaries rs).flatten.Nodup) :
    (allWork (W.panels rs)).Nodup := by
  rw [allWork,panels,List.flatMap_map,List.nodup_flatMap]
  exact ⟨fun r _ => W.word_clean r, (List.pairwise_map.mp
    (List.nodup_flatten.mp hn).2).imp (fun h => W.disjoint h)⟩

theorem inside_clean (hn : (W.boundaries rs).flatten.Nodup) : (W.inside rs).flatten.Nodup := by
  have H := List.nodup_flatMap.mp (W.work_clean hn)
  rw [inside,allInterior,List.flatten_eq_flatMap,List.flatMap_assoc]
  simp only [List.flatMap_id,List.nodup_flatMap]
  refine ⟨fun u hu => (List.nodup_append.mp (H.1 _ hu)).2.1, H.2.imp ?_⟩
  intro a b h x p q
  exact h (List.mem_append_right _ p) (List.mem_append_right _ q)

theorem links_clean (hn : (W.boundaries rs).flatten.Nodup) :
    (pairedDarts (W.links rs)).Nodup := by
  have H := List.nodup_flatMap.mp (W.work_clean hn)
  rw [links,paired_allEdges,List.nodup_flatMap]
  refine ⟨fun u _ => u.localDarts, H.2.imp ?_⟩
  intro a b h x p q
  exact h (a.paired_in p) (b.paired_in q)

theorem face_nonempty {u} (hu : u ∈ W.panes rs) : u ≠ [] := by
  obtain ⟨c,hc,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
  exact (W.compiled r).faces _ hu

theorem inside_iff {x : W.Dart} : x ∈ (W.inside rs).flatten ↔
    ∃ r ∈ rs, x ∈ (W.cell r).interior.flatten := by
  simp only [inside,allInterior,panels,List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_map,
    List.mem_flatMap]

theorem outside (rs : List R) (x : α) : W.old x ∉ (W.inside rs).flatten := by
  intro hx
  obtain ⟨r,_,h⟩ := W.inside_iff.mp hx
  exact W.old_absent r x h

theorem links_iff {x : W.Dart} : x ∈ pairedDarts (W.links rs) ↔
    ∃ r ∈ rs, x ∈ pairedDarts (W.cell r).edges := by
  rw [links,paired_allEdges,panels,List.flatMap_map,List.mem_flatMap]

theorem links_old (rs : List R) (x : α) : W.old x ∈ pairedDarts (W.links rs) ↔
    ∃ r ∈ rs, x ∈ pairedDarts (W.room r).pairs := by
  simp only [W.links_iff,W.old_used]

theorem links_inner {x : W.Dart} (hx : x ∈ (W.inside rs).flatten) :
    x ∈ pairedDarts (W.links rs) := by
  obtain ⟨r,hr,h⟩ := W.inside_iff.mp hx
  exact W.links_iff.mpr ⟨_,hr,(W.cell_ends r x).mpr (.inr h)⟩

theorem links_sound {p} (hp : p ∈ W.links rs) :
    W.location p.1 ≠ W.location p.2 ∧ W.dye p.1 = W.dye p.2 := by
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
  exact (W.compiled r).colours p h

theorem inner_record {u} (hu : u ∈ W.inside rs) :
    ∃ r ∈ rs, ∃ i j, (W.room r).alternates i j ∧ u = (W.stock r).tile i j := by
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact ⟨r,hr,W.record r h⟩

theorem expense (rs : List R) (wt : Z → ℕ) :
    fee W.dye wt (W.inside rs) ≤ (rs.map fun r => (W.room r).total W.colour wt).sum := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    change fee W.dye wt ((W.cell r).interior ++ W.inside rs) ≤ _
    rw [fee_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (W.cost r wt) ih
end Rooms
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Rooms.work_clean
#print axioms Kuratowski.Rotation.Sweep.Rooms.expense
