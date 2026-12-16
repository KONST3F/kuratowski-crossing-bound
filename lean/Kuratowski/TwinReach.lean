import Kuratowski.TwinMate

/-! Connectivity and incidence through every split row. A zero-cost
central ribbon is retained even at a bend. In particular no doubled
closed component becomes detached. -/
namespace Kuratowski.Twin
open Rotation SpanningExtraction Slot
open scoped Classical
noncomputable section

variable {α : Type} {δ : Flags α} {O : FaceBook α} {P : List (Plate α)} {R : List (α×α)}

theorem chord_reach {W : FaceBook α} {x y : α} (h : hasChord R x y) : ForestReach W R x y :=
  h.elim ForestReach.edge (fun h => (ForestReach.edge h).symm)

theorem quad_members {t : Plate α} (ht : t∈P) {q : Quad (Slot α)} (hq : q∈t.inflate δ) :
    q.word∈upRows δ O P := List.mem_append_right _ (List.mem_map.mpr
      ⟨_,List.mem_flatMap.mpr ⟨t,ht,hq⟩,rfl⟩)

theorem at_plate {t : Plate α} (ht : t∈P) (b : Slot α)
    (hb : b∈((t.inflate δ).map Quad.word).flatten) :
    ForestReach (upRows δ O P) (upPairs δ P R) (front t.x) b := by
  let y := (t.side.map (fun p => front p.1)).getD (gap t.x)
  let w := (t.side.map (fun p => front p.2)).getD (gap t.z)
  by_cases ha : δ.on t.x=true
  · let q₁ : Quad (Slot α) := ⟨front t.x,link t.x,back t.z,w⟩
    let q₂ : Quad (Slot α) := ⟨front t.z,link t.z,back t.x,y⟩
    have hh : t.inflate δ = [q₁,q₂] := by simp [Plate.inflate,ha,q₁,q₂,y,w]
    have h1 : q₁.word∈upRows δ O P := quad_members ht (by rw [hh]; exact List.mem_cons_self)
    have h2 : q₂.word∈upRows δ O P := quad_members ht (by rw [hh]; simp)
    rw [hh,List.map_cons,List.map_singleton,List.flatten_cons,List.flatten_cons,
      List.flatten_nil,List.append_nil] at hb
    rcases List.mem_append.mp hb with hb|hb
    · exact .vertex ⟨_,h1,List.mem_cons_self,hb⟩
    · have hL : hasChord (bars δ P) t.x t.z := Or.inl (plate_link ht ha)
      exact .trans (.vertex ⟨_,h1,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩)
        (.trans (chord_reach (bar_link hL))
          (.vertex ⟨_,h2,List.mem_cons_of_mem _ List.mem_cons_self,hb⟩))
  · let q : Quad (Slot α) := ⟨front t.x,y,front t.z,w⟩
    have hh : t.inflate δ = [q] := by simp [Plate.inflate,ha,q,y,w]
    rw [hh,List.map_singleton,List.flatten_cons,List.flatten_nil,List.append_nil] at hb
    exact .vertex ⟨_,quad_members ht (show q∈t.inflate δ by rw [hh]; simp),List.mem_cons_self,hb⟩

theorem one_link {t : Plate α} {q : Quad (Slot α)} (hq : q∈t.inflate δ)
    {x y : α} (hx : link x∈q.word) (hy : link y∈q.word) : x=y := by
  obtain ⟨a,b,_|⟨c,d⟩⟩ := t <;> cases h : δ.on a <;> simp [Plate.inflate,h] at hq
  all_goals first | subst q | rcases hq with rfl|rfl
  all_goals simp [Quad.word] at hx hy
  all_goals exact hx.trans hy.symm

variable [DecidableEq α]

theorem Layout.term_slab (H : Layout δ O P R) {x : α} (hx : x∈O.flatten) :
    slab δ x=firstPair δ x := by simp [slab,(H.terminals x hx).1,(H.terminals x hx).2]

theorem Layout.along (H : Layout δ O P R) {x y : α} (h : SameWord (rows O P) x y)
    {d e : Slot α} (hd : d∈slab δ x) (he : e∈slab δ y) :
    ForestReach (upRows δ O P) (upPairs δ P R) d e := by
  obtain ⟨w,hw,hx,hy⟩ := h
  rcases List.mem_append.mp hw with hv|ht
  · rw [H.term_slab (List.mem_flatten.mpr ⟨_,hv,hx⟩)] at hd
    rw [H.term_slab (List.mem_flatten.mpr ⟨_,hv,hy⟩)] at he
    exact .vertex ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,hv,rfl⟩),
      List.mem_flatMap.mpr ⟨_,hx,hd⟩, List.mem_flatMap.mpr ⟨_,hy,he⟩⟩
  · obtain ⟨t,hp,rfl⟩ := List.mem_map.mp ht
    have hP := plate_flat (H.regular t hp)
    exact (at_plate hp d (hP.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,hx,hd⟩))).symm.trans
      (at_plate hp e (hP.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,hy,he⟩)))

omit [DecidableEq α] in
theorem front_slab (δ : Flags α) (d : α) : front d∈slab δ d :=
  List.mem_append_left _ (List.mem_append_left _ (front_mem _ _))
omit [DecidableEq α] in
theorem last_slab (δ : Flags α) (d : α) : lastSlot δ d∈slab δ d :=
  List.mem_append_left _ (List.mem_append_left _ (last_mem _ _))

omit [DecidableEq α] in
theorem in_same {W : FaceBook α} {x : α} (hx : x∈W.flatten) : SameWord W x x := by
  obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp hx
  exact ⟨w,hw,hm,hm⟩

theorem Layout.connected (H : Layout δ O P R) : Connected (upRows δ O P) (upPairs δ P R) := by
  intro d hd e he
  obtain ⟨x,hx,hD⟩ := List.mem_flatMap.mp (H.flatten.mem_iff.mp hd)
  obtain ⟨y,hy,hE⟩ := List.mem_flatMap.mp (H.flatten.mem_iff.mp he)
  apply (H.along (in_same hx) hD (front_slab _ _)).trans
  refine ForestReach.trans ?_ (H.along (in_same hy) (front_slab _ _) hE)
  apply reach_map front _ _ (H.surface.conn x hx y hy)
  · exact fun _ _ h => H.along h (front_slab _ _) (front_slab _ _)
  · intro a b h
    exact (H.along (in_same (H.surface.valid _ h).1) (front_slab _ _) (last_slab _ _)).trans
      (chord_reach (H.cable (Or.inl h)))

theorem Layout.project (H : Layout δ O P R) {d e : Slot α} (h : SameWord (upRows δ O P) d e) :
    SameWord (rows O P) d.base e.base := by
  obtain ⟨w,hw,hd,he⟩ := h
  rcases List.mem_append.mp hw with ho|ht
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ho
    obtain ⟨x,hx,h1⟩ := List.mem_flatMap.mp hd
    obtain ⟨y,hy,h2⟩ := List.mem_flatMap.mp he
    rw [first_base h1,first_base h2]
    exact ⟨_,List.mem_append_left _ hv,hx,hy⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hq
    have hP := plate_flat (H.regular t ht)
    have part (a : Slot α) (ha : a∈q.word) : a.base∈t.word := by
      obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp (hP.mem_iff.mp
        (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,ha⟩))
      exact (slab_base hb).symm ▸ hx
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,ht,rfl⟩),part _ hd,part _ he⟩

omit [DecidableEq α] in
theorem link_unique {x y : α} (h : SameWord (upRows δ O P) (link x) (link y)) : x=y := by
  obtain ⟨w,hw,hx,hy⟩ := h
  rcases List.mem_append.mp hw with ho|ht
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp ho
    obtain ⟨a,_,hh⟩ := List.mem_flatMap.mp hx
    cases h : δ.on a <;> simp [firstPair,h] at hh
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hq
    exact one_link hm hx hy

theorem Layout.nonempty (H : Layout δ O P R) : upRows δ O P≠[] := by
  intro he
  have hh := up_length δ O P
  rw [he,List.length_nil] at hh
  exact H.surface.nonempty (List.eq_nil_of_length_eq_zero (by omega))

theorem Layout.words (H : Layout δ O P R) : ∀ w∈upRows δ O P,w≠[] := by
  intro w hw
  rcases List.mem_append.mp hw with ho|ht
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ho
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (H.surface.words _ (List.mem_append_left _ hv))
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨x,hx,front_mem _ _⟩)
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    simp [Quad.word]

#print axioms Layout.connected
end
end Kuratowski.Twin
