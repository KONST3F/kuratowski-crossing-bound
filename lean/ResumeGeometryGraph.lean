import ResumeGeometryMount

/-! No chosen spanning tree or abstract planarization graph is needed.
The word labels and the actual ribbon positions supply both endpoints,
and a spanning sublist is extracted from connectedness. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical SpanningExtraction
noncomputable section

variable {α R K Z V : Type} [DecidableEq α]

structure Names (vs : FaceBook α) (V : Type) where
  word : V → List α
  mem : ∀ v, word v ∈ vs
  unique : Function.Injective word
  cover : ∀ u ∈ vs, ∃ v, word v = u

namespace Blueprint
variable {W : Rooms α R K Z} (P : Blueprint W)

theorem clean_all : P.vs.flatten.Nodup := W.vertices_clean _ _ P.room_clean P.clean
theorem clean_pairs : (pairedDarts P.ps).Nodup := W.ribbons_clean _ _ P.room_clean P.distinct P.fresh
theorem live_all : ∀ u ∈ P.vs, u ≠ [] := W.vertex_nonempty _ _ P.live
theorem words_nodup : P.vs.Nodup := by
  apply (List.nodup_flatten.mp P.clean_all).2.imp_of_mem
  intro u v hu _ h he
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (P.live_all u hu)
  exact h hx (he ▸ hx)

theorem nonempty : P.vs ≠ [] := by
  intro h
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ P.nontrivial
  have H : u.map W.old ∈ P.vs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
  rw [h] at H
  cases H

theorem extract :
    ∃ T C, (T++C).Perm P.ps ∧ Nonempty (EulerBook P.vs T C) := by
  obtain ⟨T,C,hp,hacy,hsize⟩ := spanning_ribbons P.vs P.ps P.nonempty P.clean_all
    P.live_all P.clean_pairs P.endpoints P.connected_all
  have hn : (pairedDarts (T++C)).Nodup := (hp.flatMap_right _).nodup_iff.mpr P.clean_pairs
  have h := W.global_weave _ _ _ P.room_clean P.trace
  have hg := h
  rw [weave_is_treeMate] at hg
  rw [← weave_disjoint_perm hp hn] at h
  exact ⟨T,C,hp,⟨{
    wordNodup := P.clean_all
    words_nonempty := P.live_all
    ribbons_nodup := hn
    ends_admissible := fun p hh => P.endpoints p (hp.mem_iff.mp hh)
    cycle_free_tree := hacy
    spanning_count := hsize
    faces := P.fs
    faces_nodup := (same_darts_of_src_perm _ _ _ hg).nodup P.clean_all
    faces_nonempty := fun _ hu => W.face_nonempty hu
    successor_rel := h
    euler_two := by rw [hp.length_eq]; exact W.global_euler _ _ _ P.euler
  }⟩⟩

abbrev Link := Fin P.ps.length

theorem edge_unique (i j : P.Link) (x : W.Dart) (hx : x = (P.ps.get i).1 ∨ x = (P.ps.get i).2)
    (hy : x = (P.ps.get j).1 ∨ x = (P.ps.get j).2) : i = j := by
  have h := (List.nodup_flatMap.mp P.clean_pairs).2
  have nx : x ∈ [(P.ps.get i).1,(P.ps.get i).2] := by simpa using hx
  have ny : x ∈ [(P.ps.get j).1,(P.ps.get j).2] := by simpa using hy
  rcases lt_trichotomy i j with hi|he|hj
  · exact (List.pairwise_iff_get.mp h i j hi nx ny).elim
  · exact he
  · exact (List.pairwise_iff_get.mp h j i hj ny nx).elim

variable (N : Names P.vs V)

theorem seat_exists (x : W.Dart) (hx : x ∈ P.vs.flatten) :
    ∃ v, x ∈ N.word v := by
  obtain ⟨u,hu,h⟩ := List.mem_flatten.mp hx
  obtain ⟨v,rfl⟩ := N.cover u hu
  exact ⟨v,h⟩

def graph : Graph V P.Link where
  ends i := ((P.seat_exists N _ (P.endpoints _ (List.get_mem _ i)).1).choose,
    (P.seat_exists N _ (P.endpoints _ (List.get_mem _ i)).2.1).choose)

theorem left_at (i : P.Link) : (P.ps.get i).1 ∈ N.word ((P.graph N).ends i).1 :=
  (P.seat_exists N _ (P.endpoints _ (List.get_mem _ i)).1).choose_spec
theorem right_at (i : P.Link) : (P.ps.get i).2 ∈ N.word ((P.graph N).ends i).2 :=
  (P.seat_exists N _ (P.endpoints _ (List.get_mem _ i)).2.1).choose_spec

theorem loopless : (P.graph N).Loopless := by
  intro i hi
  have H := P.right_at N i
  rw [← hi] at H
  exact (P.sound (List.get_mem _ i)).1 (P.location_at (N.mem _) (P.left_at N i) H)

variable {T C : List (W.Dart × W.Dart)} (hp : (T++C).Perm P.ps)

def darts (hp : (T++C).Perm P.ps) : GraphDarts (P.graph N) Finset.univ P.vs T C where
  word := N.word
  word_mem := N.mem
  word_inj := N.unique
  darts i := P.ps.get i.val
  left_mem i := P.left_at N i.val
  right_mem i := P.right_at N i.val
  ribbon i := .inl (hp.mem_iff.mpr (List.get_mem _ i.val))
  unique _ _ h x hx hy := h (Subtype.ext (P.edge_unique _ _ x hx hy))

theorem dart_coverage {x} (hx : x ∈ pairedDarts P.ps) :
    ∃ i : (Finset.univ : Finset P.Link), x = ((P.darts N hp).darts i).1 ∨
      x = ((P.darts N hp).darts i).2 := by
  obtain ⟨p,hp',h⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp'
  exact ⟨⟨i,Finset.mem_univ _⟩,by simpa [darts] using h⟩
end Blueprint
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Blueprint.extract
#print axioms Kuratowski.Rotation.Sweep.Blueprint.darts
