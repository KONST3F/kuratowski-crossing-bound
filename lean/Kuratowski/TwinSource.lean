import Kuratowski.TwinFaces

/-! Extracting the lane to duplicate from the original paint. Each
internal row is put in a cyclic order in which only the axial pair
can be selected. -/
namespace Kuratowski.Twin
open Rotation Slot PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V E : Type} {F : Finset E} {W : FaceBook α} {R : List (α×α)}

def Plate.aux (φ : α → Option F) (t : Plate α) := t.side.bind (fun p => φ p.1)

def Plate.Aligned (φ : α → Option F) (a : F) (t : Plate α) : Prop :=
  φ t.z = φ t.x ∧
  (∀ y w,t.side=some (y,w) → φ w = φ y) ∧
  t.aux φ ≠ some a ∧
  (∀ e : F,φ t.x=some e → t.aux φ ≠ some e)

def Plate.price (φ : α → Option F) (w : E→ℕ) (t : Plate α) :=
  Pieces.ticket F w (φ t.x) * Pieces.ticket F w (t.aux φ)

theorem Plate.word_inj : Function.Injective (Plate.word (α:=α)) := by
  rintro ⟨x,z,_|⟨y,w⟩⟩ ⟨a,b,_|⟨c,d⟩⟩ he <;> simp [Plate.word] at he ⊢ <;> tauto

theorem mate_in_row [DecidableEq α] {O : FaceBook α} {P : List (Plate α)}
    (hn : (rows O P).flatten.Nodup) {t u : Plate α} (ht : t∈P) (hu : u∈P)
    {d : α} (hd : d∈t.word) (he : d∈u.word) : t=u := by
  apply Plate.word_inj
  exact shared_dart_same_face _ _ _ d hn (List.mem_append_right _ (List.mem_map.mpr ⟨_,ht,rfl⟩))
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,hu,rfl⟩)) hd he

def station (P : List (Plate α)) (d : α) : Option (Plate α) :=
  if h : ∃ t∈P,d∈t.word then some h.choose else none

def flags (P : List (Plate α)) (φ : α→Option F) (a : F) : Flags α where
  on d := decide (φ d=some a)
  joint d := (station P d).isSome
  bend d := ((station P d).map (fun t => t.side.isNone)).getD false

def dye (P : List (Plate α)) (φ : α→Option F) (d : α) :=
  (station P d).bind (Plate.aux φ)

variable [DecidableEq α] {O : FaceBook α} {P : List (Plate α)} {φ : α→Option F} {a : F}

theorem station_at (hn : (rows O P).flatten.Nodup) {t : Plate α} (ht : t∈P)
    {d : α} (hd : d∈t.word) : station P d=some t := by
  have hh : ∃ t∈P,d∈t.word := ⟨_,ht,hd⟩
  rw [station,dite_eq_left hh]
  exact congrArg some (mate_in_row hn hh.choose_spec.1 ht hh.choose_spec.2 hd)

omit [DecidableEq α] in
theorem station_terminal (hn : (rows O P).flatten.Nodup) {d : α} (hd : d∈O.flatten) :
    station P d=none := by
  rw [rows,List.flatten_append] at hn
  have h : ¬∃ t∈P,d∈t.word := by
    rintro ⟨t,ht,hm⟩
    exact (List.nodup_append.mp hn).2.2 d hd d
      (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,hm⟩) rfl
  simp [station,h]

structure Source (O : FaceBook α) (P : List (Plate α)) (R : List (α×α))
    (φ : α→Option F) (a : F) : Prop where
  surface : Surface (rows O P) R
  paint : ValidPaint (rows O P) R φ
  tiles : ∀ t∈P,t.Aligned φ a

theorem Source.mate_colour (H : Source O P R φ a) {d : α} (hd : d∈(rows O P).flatten) :
    φ (treeMate R d)=φ d := by
  by_cases hh : φ d=none
  · have hn := treeMate_mem H.surface.unique H.surface.valid hd
    by_contra hb
    have hc := (H.paint _ hn (fun h => hb (h.trans hh.symm))).2.1
    rw [treeMate_involutive H.surface.unique _] at hc
    exact hb hc.symm
  · exact (H.paint _ hd hh).2.1

theorem Source.layout (H : Source O P R φ a) : Layout (flags P φ a) O P R := by
  refine ⟨H.surface,?_,?_,?_,?_⟩
  · intro d hd
    simp [flags,station_terminal H.surface.nd hd]
  · intro t ht
    obtain ⟨he,hc,hs,_⟩ := H.tiles t ht
    refine ⟨by simp [flags,he],?_,?_⟩
    · intro y w h
      rw [Plate.aux,h] at hs
      change φ y≠some a at hs
      simp [flags,hc y w h,hs]
    · intro d hd
      simp [flags,station_at H.surface.nd ht hd]
  · rintro ⟨x,y⟩ h
    have hh := H.mate_colour (d:=x) (H.surface.valid _ h).1
    rw [treeMate_of_chord H.surface.unique (Or.inl h)] at hh
    simp [flags,hh]
  · intro d hd h
    by_contra he
    have hh : φ d=some a := of_decide_eq_true h
    exact (H.paint _ hd (by simp [hh])).1 (treeMate_fixed he)

theorem Source.bar_dye (H : Source O P R φ a) {x y : α}
    (h : (x,y)∈bars (flags P φ a) P) : dye P φ x=dye P φ y := by
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
  unfold Plate.ports at hm
  split at hm
  next =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    have hx : t.x∈t.word := by cases h : t.side <;> simp [Plate.word,h]
    have hz : t.z∈t.word := by cases h : t.side <;> simp [Plate.word,h]
    simp [dye,station_at H.surface.nd ht hx,station_at H.surface.nd ht hz]
  next => contradiction

theorem Source.orient (H : Source O P R φ a) :
    ∃ b : α→Bool,
      (∀ d,treeMate R d≠d → b (treeMate R d)= !b d) ∧
      (∀ t∈P, φ t.x=some a → b t.z= !b t.x) := by
  obtain ⟨b,h1,h2⟩ := Twin.orient _ _ (treeMate_involutive H.surface.unique)
    (treeMate_involutive H.layout.barsND)
  refine ⟨b,h1,?_⟩
  intro t ht ha
  have hp := plate_link (δ:=flags P φ a) ht (by simp [flags,ha])
  have he := treeMate_of_chord H.layout.barsND (Or.inl hp)
  rw [← he]
  exact h2 _ (he.symm ▸ Ne.symm (paired_neq H.layout.barsND hp))

#print axioms Source.orient
end
end Kuratowski.Twin
