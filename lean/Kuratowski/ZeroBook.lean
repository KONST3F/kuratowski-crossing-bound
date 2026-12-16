import Kuratowski.ZeroDrawing
import Kuratowski.SupportBook

/-! The exact interface to weighted block induction. Every native edge
has a single colour on both of its darts; the two extra vertex types
(bends and crossings) are empty. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity PlanarizationSeed SupportCuts
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {F : Finset E}

private theorem dart_hits (e : F) (L : List (Dart F)) :
    TaggedVertices.hits F (fun d : Dart F => some d.1) e L =
      L.count (e,false) + L.count (e,true) := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨f,b⟩ := d
    unfold TaggedVertices.hits at *
    rw [List.map_cons,List.sum_cons,ih,List.count_cons,List.count_cons]
    by_cases h : f=e <;> cases b <;> simp [h] <;> omega

private theorem slot_count (d : Dart F) (L : List (Dart F)) (h : L.Nodup) :
    L.count d=if d∈L then 1 else 0 := by
  split
  next hd => exact List.count_eq_one_of_mem h hd
  next hd => exact List.count_eq_zero.mpr hd

variable [Fintype V] (D : DartRotation G F) (ts cs : List F) (ha : ∀ e,e∈ts++cs)

private def trivialTags : TaggedVertices (D.graphDarts ts cs ha) V Empty 0 where
  tag := (Equiv.sumEmpty V Empty).symm.trans (Equiv.sumEmpty (Ordinary V Empty) (Fin 0)).symm
  crossing_degree_four := fun k => Fin.elim0 k

private def identityLedger : (trivialTags D ts cs ha).Ledger G F where
  exhaustive := by
    intro w hw
    obtain ⟨x,_,he⟩ := List.mem_map.mp hw
    exact ⟨x,he⟩
  colour d := some d.1
  paired _ := rfl
  covered := by
    rintro ⟨e,b⟩ _ _
    exact ⟨e,by cases b; exact Or.inl rfl; exact Or.inr rfl⟩
  original := by
    intro v e
    change TaggedVertices.hits F (fun d : Dart F => some d.1) e (D.word v) = _
    rw [dart_hits,slot_count _ _ (D.nodup v),slot_count _ _ (D.nodup v)]
    simp [D.contents,dartVertex]
  bend := fun k => Empty.elim k
  a := Fin.elim0
  b := Fin.elim0
  turns := fun k => Fin.elim0 k
  distinct := fun k => Fin.elim0 k

theorem Sphere.decorated [Fintype E] [Nonempty V] (S : Sphere G)
    (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G) :
    ∃ B : Decorated G Finset.univ, B.m=0 := by
  let : DecidableEq E := fun x y => Classical.propDecidable (x=y)
  obtain ⟨t,c,h,Q,_⟩ := S.book hc
  exact ⟨{
    α := DType E
    deq := inferInstance
    V₁ := V
    E₁ := E
    B := Empty
    finiteB := inferInstance
    m := 0
    H := G
    hH := hG
    F₁ := Finset.univ
    fs := S.rot.initial
    tree := ribbons t
    chords := ribbons c
    book := Q
    darts := S.rot.graphDarts t c h
    tags := trivialTags S.rot t c h
    read := identityLedger S.rot t c h
  },rfl⟩

theorem zeroBook : SupportCuts.ZeroBook := by
  intro V E _ _ G hG hC h2 hNo
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hc := three_of_two hG.1 hC
  obtain ⟨S⟩ := spherical G hG hc h2 hNo
  exact S.decorated hG.1 hc

#print axioms zeroBook
end
end Kuratowski.Zero
