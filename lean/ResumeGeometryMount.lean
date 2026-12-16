import ResumeGeometryGlobal

/-! All new tiles belong to the same connected surface as the skeleton.
Even unused old darts are retained, and hence remain accessible. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical SpanningExtraction
noncomputable section

variable {α R K Z : Type} [DecidableEq α]

structure Blueprint (W : Rooms α R K Z) where
  rows : List R
  vertices : FaceBook α
  base : List (α×α)
  nontrivial : vertices ≠ []
  clean : vertices.flatten.Nodup
  live : ∀ u ∈ vertices, u ≠ []
  connected : Connected vertices base
  distinct : (pairedDarts base).Nodup
  present : ∀ x ∈ pairedDarts base, x ∈ vertices.flatten
  attached : ∀ p ∈ base, W.vertex p.1 ≠ W.vertex p.2 ∧ W.colour p.1 = W.colour p.2
  seated : ∀ u ∈ vertices, ∀ x ∈ u, ∀ y ∈ u, W.vertex x = W.vertex y
  fresh : ∀ r ∈ rows, ∀ x ∈ pairedDarts (W.room r).pairs, x ∉ pairedDarts base
  trace : (weave base (faceArcs vertices)).Perm (faceArcs (W.boundaries rows))
  euler : (W.boundaries rows).length + vertices.length = base.length + 2

namespace Blueprint
variable {W : Rooms α R K Z} (P : Blueprint W)

abbrev vs := W.finalV P.rows P.vertices
abbrev ps := W.finalE P.rows P.base
abbrev fs := W.panes P.rows

theorem inventory : P.vertices.flatten.Perm (W.boundaries P.rows).flatten := by
  have H := P.trace
  rw [weave_is_treeMate] at H
  exact same_darts_of_src_perm _ _ _ H

theorem room_clean : (W.boundaries P.rows).flatten.Nodup := P.inventory.nodup P.clean

theorem slot {r : R} (hr : r ∈ P.rows) {x : α} (hx : x ∈ (W.room r).word) :
    x ∈ P.vertices.flatten :=
  P.inventory.mem_iff.mpr (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,hx⟩)

theorem vs_iff {x : W.Dart} : x ∈ P.vs.flatten ↔
    (∃ d ∈ P.vertices.flatten, W.old d = x) ∨ x ∈ (W.inside P.rows).flatten := by
  rw [vs,Rooms.finalV,List.flatten_append,← List.map_flatten,List.mem_append,List.mem_map]

theorem ps_iff {x : W.Dart} : x ∈ pairedDarts P.ps ↔
    (∃ d ∈ pairedDarts P.base, W.old d = x) ∨ x ∈ pairedDarts (W.links P.rows) := by
  rw [ps,Rooms.finalE,show ∀ x y : List (W.Dart × W.Dart),
    pairedDarts (x++y) = pairedDarts x ++ pairedDarts y from fun _ _ => List.flatMap_append,
    paired_onPairs,List.mem_append,List.mem_map]

theorem inside_base {x : W.Dart} (hx : x ∈ pairedDarts P.ps) : x ∈ P.vs.flatten := by
  rcases P.ps_iff.mp hx with ⟨d,h,rfl⟩|h
  · exact P.vs_iff.mpr (.inl ⟨d,P.present _ h,rfl⟩)
  obtain ⟨r,hr,h⟩ := W.links_iff.mp h
  have hh := (W.cell r).paired_in h
  rw [Chamber.work,W.boundary] at hh
  rcases List.mem_append.mp hh with hm|hm
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    exact P.vs_iff.mpr (.inl ⟨d,P.slot hr hd,rfl⟩)
  · exact P.vs_iff.mpr (.inr (W.inside_iff.mpr ⟨_,hr,hm⟩))

theorem sound {p} (hp : p ∈ P.ps) :
    W.location p.1 ≠ W.location p.2 ∧ W.dye p.1 = W.dye p.2 := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨fun h => (P.attached q hq).1 (Sum.inl.inj h),(P.attached q hq).2⟩
  · exact W.links_sound h

theorem endpoints : admissiblePairs P.vs.flatten P.ps := by
  intro p hp
  exact ⟨P.inside_base (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩),
    P.inside_base (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩),
    fun he => (P.sound hp).1 (congrArg W.location he)⟩

theorem location_at {u} (hu : u ∈ P.vs) {x y} (hx : x ∈ u) (hy : y ∈ u) :
    W.location x = W.location y := by
  rcases List.mem_append.mp hu with hm|hm
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact congrArg Sum.inl (P.seated v hv a ha b hb)
  · obtain ⟨r,_,i,j,_,rfl⟩ := W.inner_record hm
    exact ((W.stock r).tile_loc hx).trans ((W.stock r).tile_loc hy).symm

theorem old_path {a b} (ha : a ∈ P.vertices.flatten) (hb : b ∈ P.vertices.flatten) :
    ForestReach P.vs P.ps (W.old a) (W.old b) := by
  have r := P.connected a ha b hb
  clear ha hb
  induction r with
  | refl => exact .refl _
  | vertex hs =>
    obtain ⟨u,hu,hx,hy⟩ := hs
    exact .vertex ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩),
      List.mem_map.mpr ⟨_,hx,rfl⟩,List.mem_map.mpr ⟨_,hy,rfl⟩⟩
  | edge he => exact .edge (List.mem_append_left _ (List.mem_map.mpr ⟨_,he,rfl⟩))
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

theorem same_tile {x y} (hx : x ∈ (W.inside P.rows).flatten)
    (hy : y ∈ (W.inside P.rows).flatten) (he : W.location x = W.location y) : SameWord P.vs x y := by
  obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨v,hv,hy⟩ := List.mem_flatten.mp hy
  obtain ⟨r,_,i,j,_,rfl⟩ := W.inner_record hu
  obtain ⟨s,_,k,l,_,rfl⟩ := W.inner_record hv
  have ht : Sum.inr (α:=K) (⟨r,i,j⟩ : W.Patch) = .inr ⟨s,k,l⟩ :=
    ((W.stock r).tile_loc hx).symm.trans (he.trans ((W.stock s).tile_loc hy))
  obtain ⟨rfl,h⟩ := Sigma.mk.inj (Sum.inr.inj ht)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq h)
  exact ⟨_,List.mem_append_right _ hu,hx,hy⟩

theorem level_path {x y} (hx : x ∈ P.vs.flatten)
    (hy : y ∈ P.vs.flatten) (he : W.location x = W.location y) : ForestReach P.vs P.ps x y := by
  rcases P.vs_iff.mp hx with ⟨a,ha,rfl⟩|hx <;> rcases P.vs_iff.mp hy with ⟨b,hb,rfl⟩|hy
  · exact P.old_path ha hb
  · obtain ⟨r,_,h⟩ := W.inside_iff.mp hy
    obtain ⟨_,_,hq⟩ := W.inner_tag r h
    cases he.trans hq
  · obtain ⟨r,_,h⟩ := W.inside_iff.mp hx
    obtain ⟨_,_,hq⟩ := W.inner_tag r h
    cases he.symm.trans hq
  · exact .vertex (P.same_tile hx hy he)

theorem accessible {d : α} (hd : d ∈ P.vertices.flatten) {x}
    (hx : x ∈ P.vs.flatten) : ForestReach P.vs P.ps (W.old d) x := by
  let U := fun k => ∃ a ∈ P.vs.flatten, W.location a = k ∧ ForestReach P.vs P.ps (W.old d) a
  have hU {a} (ha : a ∈ P.vs.flatten) : U (W.location a) ↔ ForestReach P.vs P.ps (W.old d) a := by
    constructor
    · rintro ⟨b,hb,he,hr⟩
      exact .trans hr (P.level_path hb ha he)
    · exact fun h => ⟨_,ha,rfl,h⟩
  rcases P.vs_iff.mp hx with ⟨a,ha,rfl⟩|hi
  · exact P.old_path hd ha
  obtain ⟨r,hr,hi⟩ := W.inside_iff.mp hi
  refine (hU hx).mp ((W.compiled r).attached U ?_ ?_ x hi)
  · intro p hp
    have hh : p ∈ P.ps := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,hp⟩)
    have h := P.endpoints p hh
    exact (hU h.1).trans ((Iff.intro (fun h => h.trans (.edge hh))
      (fun h => h.trans (.symm (.edge hh)))).trans (hU h.2.1).symm)
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact ⟨_,P.vs_iff.mpr (.inl ⟨_,P.slot hr hb,rfl⟩),rfl,P.old_path hd (P.slot hr hb)⟩

theorem connected_all : Connected P.vs P.ps := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ P.nontrivial
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (P.live u hu)
  have h := List.mem_flatten.mpr ⟨u,hu,hd⟩
  exact fun _ ha _ hb => .trans (.symm (P.accessible h ha)) (P.accessible h hb)

end Blueprint
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Blueprint.connected_all
