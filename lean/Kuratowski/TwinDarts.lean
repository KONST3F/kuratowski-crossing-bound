import Kuratowski.TwinLayout

/-! Exact enumeration of old, duplicate, central, and unpaired slots. -/
namespace Kuratowski.Twin
open Rotation Slot
open scoped Classical
noncomputable section

variable {α β : Type} {δ : Flags α} {O : FaceBook α} {P : List (Plate α)} {R : List (α×α)}

theorem front_mem (δ : Flags α) (d : α) : front d∈firstPair δ d := by
  cases h : δ.on d <;> simp [firstPair,h]
theorem last_mem (δ : Flags α) (d : α) : lastSlot δ d∈firstPair δ d := by
  cases h : δ.on d <;> simp [firstPair,lastSlot,h]
theorem first_base {d : α} {x : Slot α} (h : x∈firstPair δ d) : x.base=d := by
  cases hδ : δ.on d <;> simp [firstPair,hδ] at h
  · rw [h]; rfl
  · rcases h with rfl|rfl <;> rfl
theorem slab_base {d : α} {x : Slot α} (h : x∈slab δ d) : x.base=d := by
  simp only [slab,List.mem_append] at h
  rcases h with (h|h)|h
  · exact first_base h
  · split at h
    · rw [List.mem_singleton.mp h]; rfl
    · contradiction
  · split at h
    · rw [List.mem_singleton.mp h]; rfl
    · contradiction
theorem slab_nd (δ : Flags α) (d : α) : (slab δ d).Nodup := by
  cases h : δ.on d <;> cases hj : δ.joint d <;> cases hb : δ.bend d <;>
    simp [slab,firstPair,h,hj,hb]

theorem slab_list_nd (δ : Flags α) {L : List α} (h : L.Nodup) : (L.flatMap (slab δ)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun d _ => slab_nd _ _,h.imp ?_⟩
  intro d e hde x hx he
  exact hde ((slab_base hx).symm.trans (slab_base he))

theorem flat_map_flatten (f : α→List β) (W : FaceBook α) :
    (W.map (List.flatMap f)).flatten=W.flatten.flatMap f := by
  induction W with
  | nil => rfl
  | cons w W ih => rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons,List.flatMap_append]

theorem plate_flat {t : Plate α} (h : t.regular δ) :
    ((t.inflate δ).map Quad.word).flatten.Perm (t.word.flatMap (slab δ)) := by
  obtain ⟨x,z,_|⟨y,w⟩⟩ := t
  · obtain ⟨hz,_,hb⟩ := h
    simp [Plate.word] at hb
    cases h : δ.on x <;>
      simp only [Plate.inflate,Quad.word,Plate.word,Option.map_none,Option.getD_none,List.map_cons,
        List.map_nil,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,slab,firstPair,hz,h,hb.1.1,hb.1.2,hb.2.1,hb.2.2,Bool.and_self,
        Bool.false_and,Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.nil_append]
    · exact .refl _
    · apply List.perm_iff_count.mpr
      intro q
      simp only [List.count_cons,List.count_nil]
      omega
  · obtain ⟨hz,hy,hb⟩ := h
    obtain ⟨hy,hw⟩ := hy y w rfl
    simp [Plate.word] at hb
    cases h : δ.on x <;>
      simp only [Plate.inflate,Quad.word,Plate.word,Option.map_some,Option.getD_some,List.map_cons,
        List.map_nil,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        slab,firstPair,hz,hy,hw,h,hb.1.1,hb.1.2,hb.2.1.1,hb.2.1.2,hb.2.2.1.1,hb.2.2.1.2,
        hb.2.2.2.1,hb.2.2.2.2,Bool.and_self,Bool.false_and,Bool.false_eq_true,ite_true,ite_false,
        List.cons_append,List.nil_append]
    · exact .refl _
    · apply List.perm_iff_count.mpr
      intro q
      simp only [List.count_cons,List.count_nil]
      omega

theorem plates_flat (reg : ∀ t∈P,t.regular δ) :
    ((P.flatMap (Plate.inflate δ)).map Quad.word).flatten.Perm
      ((P.map Plate.word).flatten.flatMap (slab δ)) := by
  induction P with
  | nil => exact .refl _
  | cons t P ih =>
    rw [List.flatMap_cons,List.map_append,List.flatten_append,List.map_cons,List.flatten_cons,
      List.flatMap_append]
    exact (plate_flat (reg _ List.mem_cons_self)).append
      (ih (fun _ hm => reg _ (List.mem_cons_of_mem _ hm)))

theorem bars_flat (reg : ∀ t∈P,t.regular δ) :
    pairedDarts (bars δ P) =
      (P.map Plate.word).flatten.filter (fun d => δ.on d && δ.joint d) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rw [List.map_cons,List.flatten_cons,List.filter_append,
      ← ih (fun _ hm => reg _ (List.mem_cons_of_mem _ hm))]
    have h : pairedDarts (bars δ (t::P)) =
        pairedDarts (t.ports δ) ++ pairedDarts (bars δ P) := by
      simp only [pairedDarts,bars,List.flatMap_cons,List.flatMap_append]
    rw [h]
    congr 1
    obtain ⟨hz,hy,hb⟩ := reg _ List.mem_cons_self
    obtain ⟨x,z,_|⟨y,w⟩⟩ := t
    · simp [Plate.word] at hb
      cases h : δ.on x <;> simp [pairedDarts,Plate.ports,Plate.word,hz,h,hb]
    · obtain ⟨hy,hw⟩ := hy y w rfl
      simp [Plate.word] at hb
      cases h : δ.on x <;> simp [pairedDarts,Plate.ports,Plate.word,hz,hy,hw,h,hb]

theorem cables_flat (sync : ∀ p∈R,δ.on p.2=δ.on p.1) :
    (pairedDarts (cables δ R)).Perm ((pairedDarts R).flatMap (firstPair δ)) := by
  induction R with
  | nil => exact .refl _
  | cons p R ih =>
    obtain ⟨x,y⟩ := p
    have hh := sync _ List.mem_cons_self
    change δ.on y=δ.on x at hh
    specialize ih (fun _ h => sync _ (List.mem_cons_of_mem _ h))
    cases h : δ.on x
    · simpa only [pairedDarts,cables,List.flatMap_cons,hh,h,Bool.false_eq_true,ite_false,
        firstPair,List.cons_append,List.nil_append] using ih.cons (front y) |>.cons (front x)
    · apply (List.Perm.refl _).trans
      simp only [pairedDarts,cables,List.flatMap_cons,hh,h,ite_true,firstPair,List.cons_append,
        List.nil_append] at ih ⊢
      apply List.Perm.cons
      exact (List.perm_middle (a:=back x) (l₁:=[back y,front y])).trans
        (.cons _ (.swap' _ _ ih))

variable [DecidableEq α]

theorem Layout.flatten (H : Layout δ O P R) :
    (upRows δ O P).flatten.Perm ((rows O P).flatten.flatMap (slab δ)) := by
  rw [upRows,List.flatten_append,rows,List.flatten_append,List.flatMap_append,flat_map_flatten]
  apply List.Perm.append _ (plates_flat H.regular)
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro d hd
  simp [slab,(H.terminals d hd).1,(H.terminals d hd).2]

theorem Layout.nodup (H : Layout δ O P R) : (upRows δ O P).flatten.Nodup :=
  H.flatten.nodup_iff.mpr (slab_list_nd δ H.surface.nd)

theorem Layout.bar_mem (H : Layout δ O P R) (d : α) :
    d∈pairedDarts (bars δ P) ↔ d∈(rows O P).flatten ∧ δ.on d=true ∧ δ.joint d=true := by
  rw [bars_flat H.regular,List.mem_filter,Bool.and_eq_true,rows,List.flatten_append,List.mem_append]
  constructor
  · exact fun h => ⟨Or.inr h.1,h.2⟩
  · rintro ⟨h|h,ha,hj⟩
    · simp [(H.terminals d h).1] at hj
    · exact ⟨h,ha,hj⟩

theorem Layout.barsND (H : Layout δ O P R) : (pairedDarts (bars δ P)).Nodup := by
  rw [bars_flat H.regular]
  have hn := H.surface.nd
  rw [rows,List.flatten_append] at hn
  exact ((List.nodup_append.mp hn).2.1).filter _

theorem Layout.ribbon_flat (H : Layout δ O P R) :
    (pairedDarts (upPairs δ P R)).Perm
      ((pairedDarts R).flatMap (firstPair δ) ++ (pairedDarts (bars δ P)).map link) := by
  rw [upPairs,pairedDarts,List.flatMap_append]
  apply List.Perm.append (cables_flat H.sync)
  rw [List.flatMap_map,pairedDarts,List.map_flatMap]
  exact .refl _

theorem Layout.ribbon_nd (H : Layout δ O P R) : (pairedDarts (upPairs δ P R)).Nodup := by
  apply H.ribbon_flat.nodup_iff.mpr
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_,H.surface.unique.imp ?_⟩,
    H.barsND.map (fun _ _ h => Slot.link.inj h),?_⟩
  · intro d _
    cases h : δ.on d <;> simp [firstPair,h]
  · intro x y he d hd hy
    exact he ((first_base hd).symm.trans (first_base hy))
  · rintro x hx _ hy rfl
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨a,_,hh⟩ := List.mem_flatMap.mp hx
    cases h : δ.on a <;> simp [firstPair,h] at hh

#print axioms Layout.ribbon_nd
end
end Kuratowski.Twin
