import Kuratowski.TwinReach

/-! Splitting the new cyclic successor relation into the old exterior
and the interior of a narrow strip. -/
namespace Kuratowski.Twin
open Rotation Slot
open scoped Classical
noncomputable section

variable {α : Type} {δ : Flags α} {O : FaceBook α} {P : List (Plate α)} {R : List (α×α)}

def outerArcs (δ : Flags α) (p : α×α) : List (Slot α × Slot α) :=
  pathArcs (lastSlot δ p.1) (if δ.bend p.1 then [gap p.1] else []) (front p.2)

def stripArcs (δ : Flags α) (K : α→α) (d : α) : List (Slot α × Slot α) :=
  if δ.on d then
    if δ.joint d then [(front d,link d),(link (K d),back d)]
    else [(front d,back d)]
  else []

private theorem path_source (a b : α) (L : List α) :
    (pathArcs a L b).map Prod.fst = a::L := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih => rw [pathArcs,List.map_cons,ih]

theorem cycle_source (L : List α) : (cycleArcs L).map Prod.fst=L := by
  cases L with
  | nil => rfl
  | cons a L => exact path_source a a L

theorem terminal_arcs (w : List α) (K : α→α)
    (ht : ∀ d ∈ w,δ.joint d=false ∧ δ.bend d=false) :
    (cycleArcs (w.flatMap (firstPair δ))).Perm
      ((cycleArcs w).flatMap (outerArcs δ) ++ w.flatMap (stripArcs δ K)) := by
  let s := fun d => if δ.on d then [back d] else []
  have h : firstPair δ = fun d => front d::s d := by
    funext d
    cases hm : δ.on d <;> simp [firstPair,hm,s]
  rw [h,spread_cycle]
  have he : w.flatMap (stripArcs δ K) = (cycleArcs w).flatMap (fun p => stripArcs δ K p.1) := by
    conv_lhs => rw [← cycle_source w]
    rw [List.flatMap_map]
  rw [he]
  apply List.Perm.trans _ (flat_join _ _ _)
  apply List.Perm.flatMap_left
  rintro ⟨d,e⟩ hd
  obtain ⟨hj,hb⟩ := ht d (mem_cycleArcs hd).1
  cases hm : δ.on d <;> simp [outerArcs,stripArcs,lastSlot,hm,hj,hb,s,pathArcs]
  exact List.Perm.swap _ _ _

theorem terminals_arcs (K : α→α)
    (ht : ∀ d ∈ O.flatten,δ.joint d=false ∧ δ.bend d=false) :
    (faceArcs (O.map (List.flatMap (firstPair δ)))).Perm
      ((faceArcs O).flatMap (outerArcs δ) ++ O.flatten.flatMap (stripArcs δ K)) := by
  induction O with
  | nil => exact .refl _
  | cons w O ih =>
    have hh := terminal_arcs (δ:=δ) w K (fun d hd => ht d (List.mem_append_left _ hd))
    specialize ih (fun d hd => ht d (List.mem_append_right _ hd))
    simp only [faceArcs,List.map_cons,List.flatMap_cons,List.flatten_cons,List.flatMap_append]
    exact (hh.append ih).trans (interleave _ _ _ _)

theorem plate_arcs {t : Plate α} (K : α→α) (hk : δ.on t.x=true → K t.x=t.z ∧ K t.z=t.x)
    (h : t.regular δ) :
    (faceArcs ((t.inflate δ).map Quad.word)).Perm
      ((cycleArcs t.word).flatMap (outerArcs δ) ++ t.word.flatMap (stripArcs δ K)) := by
  obtain ⟨x,z,_|⟨y,w⟩⟩ := t
  · obtain ⟨hz,_,hb⟩ := h
    simp [Plate.word] at hb
    change δ.on x=true → K x=z ∧ K z=x at hk
    cases h : δ.on x
    · simp [Plate.inflate,Quad.word,Plate.word,faceArcs,cycleArcs,pathArcs,hz,h,hb,
        outerArcs,stripArcs,lastSlot]
    · obtain ⟨hk1,hk2⟩ := hk h
      simp only [Plate.inflate,Quad.word,Plate.word,faceArcs,cycleArcs,outerArcs,stripArcs,lastSlot,
        hz,h,hb.1.1,hb.1.2,hb.2.1,hb.2.2,hk1,hk2,Option.map_none,Option.getD_none,List.map_cons,
        List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,ite_true,List.cons_append,
        List.nil_append,pathArcs]
      apply List.perm_iff_count.mpr
      intro q
      simp only [List.count_cons,List.count_nil]
      omega
  · obtain ⟨hz,hy,hb⟩ := h
    obtain ⟨hy,hw⟩ := hy y w rfl
    simp [Plate.word] at hb
    change δ.on x=true → K x=z ∧ K z=x at hk
    cases h : δ.on x
    · simp [Plate.inflate,Quad.word,Plate.word,faceArcs,cycleArcs,pathArcs,hz,h,hy,hw,hb,
        outerArcs,stripArcs,lastSlot]
    · obtain ⟨hk1,hk2⟩ := hk h
      simp only [Plate.inflate,Quad.word,Plate.word,faceArcs,cycleArcs,outerArcs,stripArcs,lastSlot,
        hz,h,hy,hw,hb.1.1,hb.1.2,hb.2.1.2,hb.2.2.1.1,hb.2.2.1.2,hb.2.2.2.2,hk1,hk2,
        Option.map_some,Option.getD_some,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,pathArcs]
      apply List.perm_iff_count.mpr
      intro q
      simp only [List.count_cons,List.count_nil]
      omega

theorem plates_arcs (K : α→α)
    (hk : ∀ t∈P,δ.on t.x=true → K t.x=t.z ∧ K t.z=t.x)
    (h : ∀ t∈P,t.regular δ) :
    (faceArcs ((P.flatMap (Plate.inflate δ)).map Quad.word)).Perm
      ((faceArcs (P.map Plate.word)).flatMap (outerArcs δ) ++
        (P.map Plate.word).flatten.flatMap (stripArcs δ K)) := by
  induction P with
  | nil => exact .refl _
  | cons t P ih =>
    have hh := plate_arcs K (hk _ List.mem_cons_self) (h _ List.mem_cons_self)
    specialize ih (fun t ht => hk t (List.mem_cons_of_mem _ ht)) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.flatMap_cons,List.map_append,faceArcs,List.flatMap_append,List.map_cons,List.flatten_cons]
    exact (hh.append ih).trans (interleave _ _ _ _)

variable [DecidableEq α]

theorem Layout.row_arcs (H : Layout δ O P R) :
    (faceArcs (upRows δ O P)).Perm
      ((faceArcs (rows O P)).flatMap (outerArcs δ) ++
        (rows O P).flatten.flatMap (stripArcs δ (treeMate (bars δ P)))) := by
  have hh (t) (ht : t∈P) (hd : δ.on t.x=true) :
      treeMate (bars δ P) t.x=t.z ∧ treeMate (bars δ P) t.z=t.x :=
    ⟨treeMate_of_chord H.barsND (Or.inl (plate_link ht hd)),
     treeMate_of_chord H.barsND (Or.inr (plate_link ht hd))⟩
  simp only [upRows,rows,List.flatten_append,faceArcs,List.flatMap_append]
  exact ((terminals_arcs _ H.terminals).append (plates_arcs _ hh H.regular)).trans (interleave _ _ _ _)

#print axioms Layout.row_arcs
end
end Kuratowski.Twin
