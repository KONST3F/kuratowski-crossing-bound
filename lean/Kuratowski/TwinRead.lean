import Kuratowski.TwinAttach

/-! Reading the existing ledger, with the selected colour in the axial
positions of every turn that carries it. No ordering of the fragments
of a complete edge is required. -/
namespace Kuratowski.Twin
open Rotation Slot PlanarizationSeed SupportCuts PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V E : Type} {F : Finset E} {G : Graph V E} {φ : α → Option F}

theorem sourcePaint (D : Decorated G F) :
    let _ := D.deq
    ValidPaint D.fs (D.tree++D.chords) D.read.colour := by
  let _ := D.deq
  have H := ofBook D.book
  dsimp only
  intro d hd hc
  obtain ⟨e,he⟩ := D.read.covered d hd hc
  have hn : ¬ SameWord D.fs (D.darts.darts e).1 (D.darts.darts e).2 := by
    rintro ⟨q,hq,hx,hy⟩
    have hu := shared_dart_same_face _ _ _ _ H.nd (D.darts.word_mem _) hq (D.darts.left_mem e) hx
    have hv := shared_dart_same_face _ _ _ _ H.nd (D.darts.word_mem _) hq (D.darts.right_mem e) hy
    exact D.hH _ (D.darts.word_inj (hu.trans hv.symm))
  have hi : (D.darts.darts e).1 ≠ (D.darts.darts e).2 := by
    intro heq
    exact hn ⟨_,D.darts.word_mem _,D.darts.left_mem e,heq ▸ D.darts.left_mem e⟩
  have hm := treeMate_of_chord H.unique (D.darts.ribbon e)
  rcases he with rfl|rfl
  · rw [hm]
    exact ⟨hi.symm,(D.read.paired e).symm,hn⟩
  · have hm' := treeMate_involutive H.unique (D.darts.darts e).1
    rw [hm] at hm'
    rw [hm']
    refine ⟨hi,D.read.paired e,?_⟩
    rintro ⟨q,hq,hv,hu⟩
    exact hn ⟨q,hq,hu,hv⟩

theorem bend_plate (a : F) {q : List α} {x : Option F} (h : q.map φ=[x,x]) :
    ∃ t : Plate α, q.IsRotated t.word ∧ t.Aligned φ a ∧ ∀w,t.price φ w=0 := by
  obtain ⟨d,l,rfl,hd,hl⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨e,l',rfl,he,hl'⟩ := List.map_eq_cons_iff.mp hl
  obtain rfl := List.map_eq_nil_iff.mp hl'
  exact ⟨⟨d,e,none⟩,.refl _,by simp [Plate.Aligned,Plate.aux,hd,he],
    by simp [Plate.price,Plate.aux,Pieces.ticket]⟩

theorem turn_plate (a : F) {q : List α} {x y : Option F} (h : q.map φ=[x,y,x,y])
    (hd : ∀ e : F,x=some e → y≠some e) :
    ∃ t : Plate α, q.IsRotated t.word ∧ t.Aligned φ a ∧
      ∀w,t.price φ w=Pieces.ticket F w x * Pieces.ticket F w y := by
  obtain ⟨d,l,rfl,hh,hl⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨e,l',rfl,he,hl'⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨f,l'',rfl,hf,hl''⟩ := List.map_eq_cons_iff.mp hl'
  obtain ⟨g,l''',rfl,hg,hl'''⟩ := List.map_eq_cons_iff.mp hl''
  obtain rfl := List.map_eq_nil_iff.mp hl'''
  by_cases hy : y=some a
  · have hx : x≠some a := fun h' => hd a h' hy
    have hr : ∀ e : F, y=some e → x≠some e := fun e heq h' => hd e h' heq
    exact ⟨⟨e,g,some (f,d)⟩,List.IsRotated.cons_append_singleton (l:=[e,f,g]),
      by simp [Plate.Aligned,Plate.aux,hh,he,hf,hg,hx]; exact fun e h => hr ⟨e,h⟩,
      by simp [Plate.price,Plate.aux,he,hf,Nat.mul_comm]⟩
  · exact ⟨⟨d,f,some (e,g)⟩,.refl _,
      by simp [Plate.Aligned,Plate.aux,hh,he,hf,hg,hy]; exact fun e h => hd ⟨e,h⟩,
      by simp [Plate.price,Plate.aux,hh,he]⟩

theorem word_unique {W : FaceBook α} (hn : W.flatten.Nodup)
    (hw : ∀w∈W,w≠[]) : W.Nodup := by
  induction W with
  | nil => exact .nil
  | cons w W ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    refine List.nodup_cons.mpr ⟨?_,ih hn.2.1 (fun t ht => hw t (by simp [ht]))⟩
    intro hh
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil w (hw w (by simp))
    exact hn.2.2 x hx x (List.mem_flatten.mpr ⟨_,hh,hx⟩) rfl

theorem rot_append {L M N K : FaceBook α} (h : List.Forall₂ List.IsRotated L M)
    (g : List.Forall₂ List.IsRotated N K) :
    List.Forall₂ List.IsRotated (L++N) (M++K) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem rot_map {β : Type} (L : List β) (f g : β→List α)
    (h : ∀ b, (f b).IsRotated (g b)) : List.Forall₂ List.IsRotated (L.map f) (L.map g) := by
  induction L with
  | nil => exact .nil
  | cons b L ih => exact .cons (h b) ih

#print axioms sourcePaint
#print axioms turn_plate
end
end Kuratowski.Twin
