import GraftForest

namespace Kuratowski.Rotation.Graft
open Classical SpanningExtraction
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def pairMap (f : α → β) (p : α×α) : β×β := (f p.1,f p.2)

omit [DecidableEq α] [DecidableEq β] in
theorem pairedDarts_map (f : α → β) (ps : List (α×α)) :
    pairedDarts (ps.map (pairMap f)) = (pairedDarts ps).map f := by
  simp [pairedDarts,pairMap,List.flatMap_map,List.map_flatMap]

omit [DecidableEq α] [DecidableEq β] in
theorem flatten_map (f : α → β) (fs : FaceBook α) :
    (fs.map (List.map f)).flatten = fs.flatten.map f := by
  induction fs with
  | nil => rfl
  | cons u v ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

theorem weave_map (f : α ↪ β) (ps ar : List (α×α)) :
    weave (ps.map (pairMap f)) (ar.map (pairMap f)) = (weave ps ar).map (pairMap f) := by
  induction ps generalizing ar with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have H (x : α) : swapDart (f a) (f b) (f x)=f (swapDart a b x) := by
      by_cases ha : x=a
      · simp [ha]
      by_cases hb : x=b
      · simp [hb]
      · have na : f x≠f a := fun g => ha (f.injective g)
        have nb : f x≠f b := fun g => hb (f.injective g)
        simp [swapDart,ha,hb,na,nb]
    change weave (ps.map (pairMap f))
      ((ar.map (pairMap f)).map (mapSource (swapDart (f a) (f b)))) =
      (weave ps (ar.map (mapSource (swapDart a b)))).map (pairMap f)
    rw [← ih]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact Prod.ext (H p.1) rfl

omit [DecidableEq α] [DecidableEq β] in
theorem reach_map (f : α → β) {W : FaceBook α} {ps : List (α×α)} {x y : α}
    (h : ForestReach W ps x y) :
    ForestReach (W.map (List.map f)) (ps.map (pairMap f)) (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | vertex h =>
    obtain ⟨u,hu,hx,hy⟩ := h
    exact .vertex ⟨u.map f,List.mem_map_of_mem hu,List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩
  | edge h => exact .edge (List.mem_map_of_mem (f:=pairMap f) h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

omit [DecidableEq α] [DecidableEq β] in
theorem connected_map (f : α → β) {W : FaceBook α} {ps : List (α×α)}
    (h : Connected W ps) : Connected (W.map (List.map f)) (ps.map (pairMap f)) := by
  intro x hx y hy
  rw [flatten_map] at hx hy
  obtain ⟨x₀,hx₀,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y₀,hy₀,rfl⟩ := List.mem_map.mp hy
  exact reach_map f (h x₀ hx₀ y₀ hy₀)

omit [DecidableEq α] [DecidableEq β] in
private theorem ends_map (f : α ↪ β) {W : FaceBook α} {ps : List (α×α)}
    (h : admissiblePairs W.flatten ps) :
    admissiblePairs (W.map (List.map f)).flatten (ps.map (pairMap f)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have K := h q hq
  rw [flatten_map]
  exact ⟨List.mem_map_of_mem K.1,List.mem_map_of_mem K.2.1,fun e => K.2.2 (f.injective e)⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem live_map (f : α → β) {W : FaceBook α} (h : ∀ u ∈ W, u≠[]) :
    ∀ v ∈ W.map (List.map f), v ≠ [] := by
  intro v hv h'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact h u hu (List.map_eq_nil_iff.mp h')

omit [DecidableEq α] [DecidableEq β] in
theorem map_faceArcs (f : α → β) (W : FaceBook α) :
    faceArcs (W.map (List.map f)) = (faceArcs W).map (pairMap f) :=
  LaneSubdivision.faceArcs_map f W

def Surface.map (B : Surface α) (f : α ↪ β) : Surface β where
  vs := B.vs.map (List.map f)
  fs := B.fs.map (List.map f)
  ps := B.ps.map (pairMap f)
  clean := by rw [flatten_map]; exact B.clean.map f.injective
  live := live_map f B.live
  faces := live_map f B.faces
  connected := connected_map f B.connected
  distinct := by rw [pairedDarts_map]; exact B.distinct.map f.injective
  ends := ends_map f B.ends
  trace := by rw [map_faceArcs,map_faceArcs,weave_map]; exact B.trace.map _
  euler := by simpa using B.euler

def Stem.map (T : Stem α) (f : α ↪ β) : Stem β where
  vs := T.vs.map (List.map f)
  ps := T.ps.map (pairMap f)
  root := f T.root
  tail := T.tail.map f
  fresh := by rw [flatten_map]; exact T.fresh.map f.injective
  ends := ends_map f T.ends
  ribbons := by rw [pairedDarts_map]; exact T.ribbons.map f.injective
  free := by rw [pairedDarts_map]; exact fun h => T.free ((List.mem_map_of_injective f.injective).mp h)
  contour := by
    rw [map_faceArcs,weave_map]
    have K := map_faceArcs f [T.root::T.tail]
    simp only [faceArcs,List.map_cons,List.flatMap_cons,List.map_nil,List.flatMap_nil,List.append_nil] at K
    rw [K]
    exact T.contour.map _
  inventory := by rw [flatten_map]; exact T.inventory.map _
  span := by simpa using T.span

def Stem.redEq {A : Type} {i j : DecidableEq A} (T : @Stem A i) : @Stem A j where
  vs := @Stem.vs A i T
  ps := @Stem.ps A i T
  root := @Stem.root A i T
  tail := @Stem.tail A i T
  fresh := @Stem.fresh A i T
  ends := @Stem.ends A i T
  ribbons := @Stem.ribbons A i T
  free := @Stem.free A i T
  contour := by have H : i=j := Subsingleton.elim _ _; cases H; exact @Stem.contour A i T
  inventory := @Stem.inventory A i T
  span := @Stem.span A i T

theorem Stem.map_live (T : Stem α) (f : α ↪ β) (h : ∀ u∈T.vs,u≠[]) :
    ∀ u∈(T.map f).vs, u≠[] := live_map f h

end
end Kuratowski.Rotation.Graft
