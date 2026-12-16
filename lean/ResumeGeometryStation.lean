import ResumeGeometryScatter

/-! The sector after an incoming face dart is the sector at the
opposite vertex dart.  The inserted letter is as yet unpaired. -/
namespace Kuratowski.Rotation.Sweep.Scatter
open Classical RoomSeams RoomSplice SpanningExtraction OnePart.Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E S : Type} {F : Finset E} [DecidableEq E] (T : Scatter (Dart F) S)

def turn : Scatter (Dart F) S := {T with post := fun s => opposite (T.post s)}

def add : Dart F ⊕ S → List (Dart F ⊕ S)
  | .inl a => (T.bucket a).map Sum.inr
  | .inr _ => []

omit [DecidableEq E] in
theorem opposite_twice (a : Dart F) : opposite (opposite a) = a := by
  simp [opposite]

theorem turn_bucket (a : Dart F) : T.turn.bucket a = T.bucket (opposite a) := by
  have he (s : S) : T.turn.post s = a ↔ T.post s = opposite a := by
    change opposite (T.post s) = a ↔ _
    exact ⟨fun h => (opposite_twice _).symm.trans (congrArg opposite h),
      fun h => (congrArg opposite h).trans (opposite_twice _)⟩
  simp only [bucket,he]
  rfl

variable (es : List F) [DecidableEq S]

omit [DecidableEq E] [DecidableEq S] in
theorem distinct (hN : es.Nodup) : (pairedDarts (ps S (ribbons es))).Nodup := by
  rw [ps,paired_onPairs]
  exact (DartRotation.ribbons_nodup_darts es hN).map Sum.inl_injective

omit [DecidableEq E] [DecidableEq S] in
theorem paired_left (he : ∀ e : F, e ∈ es) (d : Dart F) :
    Sum.inl d ∈ pairedDarts (ps S (ribbons es)) := by
  rw [ps,paired_onPairs,List.mem_map]
  refine ⟨d,List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨d.1,he _,rfl⟩,?_⟩,rfl⟩
  rcases d with ⟨e,(_|_)⟩ <;> simp [dartPair]

omit [DecidableEq E] [DecidableEq S] in
theorem free (s : S) : Sum.inr s ∉ pairedDarts (ps S (ribbons es)) := by
  rw [ps,paired_onPairs]
  simp

theorem mate (hN : es.Nodup) (he : ∀ e : F, e ∈ es) (d : Dart F) :
    treeMate (ps S (ribbons es)) (.inl d) = .inl (opposite d) := by
  have h : (Sum.inl (d.1,false),Sum.inl (d.1,true)) ∈ ps S (ribbons es) :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨d.1,he _,rfl⟩,rfl⟩
  rcases d with ⟨_,(_|_)⟩
  · exact treeMate_left_of_mem (distinct es hN) h
  · exact treeMate_right_of_mem (distinct es hN) h

omit [DecidableEq S] in
theorem push (w : FaceBook (Dart F)) :
    expandBook T.add (w.map (List.map Sum.inl)) = T.book w := by
  simp only [expandBook,expandWord,List.map_map,Function.comp_def,List.flatMap_map]
  rfl

theorem pull (hN : es.Nodup) (he : ∀ e : F, e ∈ es) (w : FaceBook (Dart F)) :
    expandBook (T.add ∘ treeMate (ps S (ribbons es))) (w.map (List.map Sum.inl)) =
      T.turn.book w := by
  simp only [expandBook,expandWord,List.map_map,Function.comp_def,List.flatMap_map,mate es hN he]
  apply List.map_congr_left
  intro x _
  apply congrArg (fun f => x.flatMap f)
  funext a
  rw [atom,turn_bucket]
  rfl

theorem woven {vs fs : FaceBook (Dart F)} (hN : es.Nodup) (he : ∀ e : F, e ∈ es)
    (trace : (weave (ribbons es) (faceArcs vs)).Perm (faceArcs fs)) :
    (weave (ps S (ribbons es)) (faceArcs (T.turn.book vs))).Perm (faceArcs (T.book fs)) := by
  rw [←T.pull es hN he,←T.push]
  refine insert_inactive_sectors _ _ _ _ ?_ (book_onPairs Function.Embedding.inl trace)
  rintro (a|s) y hy
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact free es z
  · exact (List.not_mem_nil hy).elim

end
end Kuratowski.Rotation.Sweep.Scatter
#print axioms Kuratowski.Rotation.Sweep.Scatter.woven
