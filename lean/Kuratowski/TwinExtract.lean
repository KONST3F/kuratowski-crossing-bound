import Kuratowski.TwinRead

/-! Divide the initial surface into ordinary vertices, bends, and
turns, permuting rows and rotating cyclic words. -/
namespace Kuratowski.Twin
open Rotation Slot PlanarizationSeed SupportCuts PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V V' E E' : Type} {F : Finset E} {F' : Finset E'}
    {G : Graph V E} {G' : Graph V' E'}

def ordered (A B C : Type) [Fintype A] [Fintype B] [Fintype C] : List ((A ⊕ B) ⊕ C) :=
  Finset.univ.toList.map (fun x => Sum.inl (Sum.inl x)) ++
    (Finset.univ.toList.map (fun x => Sum.inl (Sum.inr x)) ++ Finset.univ.toList.map Sum.inr)

theorem ordered_unique (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
    (ordered A B C).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map (fun x y h => Sum.inl.inj (Sum.inl.inj h)) (Finset.nodup_toList _),?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.Nodup.map (fun x y h => Sum.inr.inj (Sum.inl.inj h)) (Finset.nodup_toList _),
      List.Nodup.map Sum.inr_injective (Finset.nodup_toList _),?_⟩
    simp
  · simp

theorem ordered_mem {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (x : (A ⊕ B) ⊕ C) :
    x ∈ ordered A B C := by
  rcases x with (a|b)|c <;> simp [ordered]

theorem raw_perm [Fintype V] (D : Decorated G F) [Fintype D.B] :
    D.fs.Perm
      (Finset.univ.toList.map (fun x => D.darts.word (D.tags.normal (.inl x))) ++
       (Finset.univ.toList.map (fun x => D.darts.word (D.tags.normal (.inr x))) ++
        Finset.univ.toList.map (fun x => D.darts.word (D.tags.crossing x)))) := by
  let _ := D.deq
  have H := ofBook D.book
  let f := D.darts.word ∘ D.tags.tag.symm
  have hp : D.fs.Perm ((ordered V D.B (Fin D.m)).map f) := by
    apply (List.perm_ext_iff_of_nodup (word_unique H.nd H.words)
      (List.Nodup.map (D.darts.word_inj.comp D.tags.tag.symm.injective) (ordered_unique _ _ _))).mpr
    intro w
    constructor
    · intro hw
      obtain ⟨v,rfl⟩ := D.read.exhaustive _ hw
      exact List.mem_map.mpr ⟨D.tags.tag v,ordered_mem _,by simp⟩
    · intro hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
      exact D.darts.word_mem _
  simp only [ordered,List.map_append,List.map_map,Function.comp_def] at hp
  exact hp

theorem extract [Fintype V] (D : Decorated G F) (a : F) :
    let _ := D.deq
    ∃ (vertex : V→List D.α) (P : List (Plate D.α)),
      Source (Finset.univ.toList.map vertex) P (D.tree++D.chords) D.read.colour a ∧
      Ends G F D.read.colour vertex ∧
      ∀ w : E→ℕ, (P.map (Plate.price D.read.colour w)).sum=D.bill w := by
  let _ := D.deq
  let _ := D.finiteB
  let vertex := fun x => D.darts.word (D.tags.normal (.inl x))
  let bends := fun x => D.darts.word (D.tags.normal (.inr x))
  let turns := fun x => D.darts.word (D.tags.crossing x)
  let O := Finset.univ.toList.map vertex
  have hb : ∀ i : D.B, ∃ t : Plate D.α, (bends i).IsRotated t.word ∧
      t.Aligned D.read.colour a ∧ ∀w,t.price D.read.colour w=0 := by
    intro i
    obtain ⟨x,hx⟩ := D.read.bend i
    exact bend_plate a hx
  have ht := fun i : Fin D.m => turn_plate a (D.read.turns i) (D.read.distinct i)
  choose b hb₁ hb₂ hb₃ using hb
  choose c hc₁ hc₂ hc₃ using ht
  let P := Finset.univ.toList.map b ++ Finset.univ.toList.map c
  have ha : Align D.fs (rows O P) := by
    refine ⟨_,raw_perm D,?_⟩
    rw [rows,List.map_append]
    refine rot_append (rot_map _ vertex vertex (fun u => .refl _)) (rot_append ?_ ?_)
    · rw [List.map_map]; exact rot_map _ bends _ hb₁
    · rw [List.map_map]; exact rot_map _ turns _ hc₁
  refine ⟨vertex,P,⟨(ofBook D.book).align ha,?_,?_⟩,D.read.original,?_⟩
  · intro d hd hp
    obtain ⟨hn,hs,hm⟩ := sourcePaint D d (ha.data.1.mem_iff.mpr hd) hp
    exact ⟨hn,hs,fun h => hm (ha.symm_same h)⟩
  · intro t h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact hb₂ x
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact hc₂ x
  · intro w
    simp [P,List.sum_append,Function.comp_def,hb₃,hc₃,Finset.sum_map_toList,Decorated.bill]

theorem expand_book [Fintype V] [Fintype V'] (h : Render)
    {a : F} (L : Extension F F' a) {ρ : V ≃ V'} (hG : Corresponds G G' L ρ)
    (D : Decorated G F) :
    ∃ B : Decorated G' F', ∀ w v, L.Balance w v → B.bill v=D.bill w := by
  let _ := D.deq
  obtain ⟨r,P,H,hV,hC⟩ := extract D a
  obtain ⟨B,hB⟩ := H.expand h hG r (.refl _) hV
  exact ⟨B,fun w v hv => (hB w v hv).trans (hC w)⟩

#print axioms expand_book
end
end Kuratowski.Twin
