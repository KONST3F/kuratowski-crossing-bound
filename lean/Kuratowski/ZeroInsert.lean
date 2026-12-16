import Kuratowski.ZeroBands

/-! Inserting an arbitrary list of additional slots in a corner. The new
slots are initially inactive and can then be paired simultaneously. -/
namespace Kuratowski.Zero
open Rotation
variable {A : Type}

def expand (s : A→List A) (L : List A) := L.flatMap (fun x => s x ++ [x])
def expanded (s : A→List A) (W : FaceBook A) := W.map (expand s)
def stretched (s : A→List A) (p : A×A) := pathArcs p.1 (s p.2) p.2

@[simp] theorem expand_nil (s : A→List A) : expand s [] = [] := rfl
@[simp] theorem expand_cons (s : A→List A) (x : A) (L : List A) :
    expand s (x::L) = s x ++ x::expand s L := by
  simp [expand]
theorem expand_flatten (s : A→List A) (W : FaceBook A) :
    (expanded s W).flatten=expand s W.flatten := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    change expand s w ++ (expanded s W).flatten=expand s (w++W.flatten)
    rw [ih]
    simp [expand]
theorem expand_perm (s : A→List A) (L : List A) :
    (expand s L).Perm (L ++ L.flatMap s) := by
  induction L with
  | nil => exact .refl _
  | cons x L ih =>
    rw [expand_cons,List.cons_append,List.flatMap_cons]
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply (ih.append_left (s x)).trans
    exact List.perm_append_comm_assoc _ _ _
theorem expand_fixed (s : A→List A) (L : List A) (h : ∀ a∈L,s a=[]) :
    expand s L=L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [expand_cons,h x List.mem_cons_self,List.nil_append]
    exact congrArg (List.cons x) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem expand_filter (s : A→List A) (L : List A) (m : A→Bool)
    (hL : ∀ a∈L,m a=false) (hS : ∀ a∈L,∀ b∈s a,m b=true) :
    (expand s L).filter m=L.flatMap s := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [expand_cons,List.filter_append,List.filter_cons,hL a List.mem_cons_self,
      List.filter_eq_self.mpr (hS a List.mem_cons_self),
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (fun x hx => hS x (List.mem_cons_of_mem _ hx))]
    rfl

theorem path_stretch (a b : A) (L : List A) (s : A→List A) :
    (pathArcs a L b).flatMap (stretched s)=pathArcs a (expand s L++s b) b := by
  induction L generalizing a with
  | nil => simp [pathArcs,stretched]
  | cons x L ih =>
    rw [pathArcs,List.flatMap_cons,ih,expand_cons,List.append_assoc,List.cons_append,pathArcs_break]
    rfl

theorem cycle_stretch (L : List A) (s : A→List A) :
    ((cycleArcs L).flatMap (stretched s)).Perm (cycleArcs (expand s L)) := by
  cases L with
  | nil => exact .refl _
  | cons x L =>
    rw [expand_cons]
    change ((pathArcs x L x).flatMap _).Perm _
    rw [path_stretch]
    exact (rotate_prefix_arcs _ _ _).symm

theorem face_stretch (W : FaceBook A) (s : A→List A) :
    ((faceArcs W).flatMap (stretched s)).Perm (faceArcs (expanded s W)) := by
  induction W with
  | nil => exact .refl _
  | cons x W ih =>
    change ((cycleArcs x ++ faceArcs W).flatMap _).Perm (cycleArcs (expand s x) ++ faceArcs (expanded s W))
    rw [List.flatMap_append]
    exact (cycle_stretch _ _).append ih

private theorem partial_flip_stretch (a b : A) (s : A→List A)
    (m : A→Bool) (t : A→A) (hA : m (t a)=false) (hS : ∀ d∈s b,m d=true) :
    (stretched s (a,b)).map (mapSource t) =
      (stretched s (mapSource t (a,b))).map (mapSource (markedFlip m t)) := by
  change (pathArcs a (s b) b).map (mapSource t) =
    (pathArcs (t a) (s b) b).map (mapSource (markedFlip m t))
  generalize hs : s b=X at *
  induction X generalizing a with
  | nil => simp [pathArcs,mapSource,markedFlip,hA]
  | cons x X ih =>
    have H (p : A) (hg : m p=true) (Y : List A) (hY : ∀ d∈Y,m d=true) :
        (pathArcs p Y b).map (mapSource t) =
          (pathArcs p Y b).map (mapSource (markedFlip m t)) := by
      induction Y generalizing p with
      | nil => simp [pathArcs,mapSource,markedFlip,hg]
      | cons q Y ihY =>
        have ht := ihY q (hY q List.mem_cons_self) (fun d hd => hY d (List.mem_cons_of_mem _ hd))
        rw [pathArcs,List.map_cons,List.map_cons,ht]
        simp [mapSource,markedFlip,hg]
    rw [pathArcs,pathArcs,List.map_cons,List.map_cons,
      H x (hS _ List.mem_cons_self) X (fun d hd => hS d (List.mem_cons_of_mem _ hd))]
    simp [mapSource,markedFlip,hA]

/-- The newly inserted slots are exactly the additional outward marks on
the face side of the successor relation. -/
theorem insert_arcs (W F : FaceBook A) (s : A→List A)
    (m : A→Bool) (t : A→A) (h : ((faceArcs W).map (mapSource t)).Perm (faceArcs F))
    (hM : ∀ d∈W.flatten,m (t d)=false)
    (hS : ∀ d∈W.flatten,∀ x∈s d,m x=true) :
    ((faceArcs (expanded s W)).map (mapSource t)).Perm
      ((faceArcs (expanded s F)).map (mapSource (markedFlip m t))) := by
  apply ((face_stretch W s).symm.map _).trans
  apply List.Perm.trans _ (((h.flatMap_right (stretched s)).trans (face_stretch F s)).map _)
  rw [List.map_flatMap,List.flatMap_map,List.map_flatMap]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  rintro ⟨a,b⟩ hL
  obtain ⟨w,hw,hA⟩ := List.mem_flatMap.mp hL
  obtain ⟨ha,hb⟩ := mem_cycleArcs hA
  exact partial_flip_stretch a b s m t (hM _ (List.mem_flatten.mpr ⟨w,hw,ha⟩))
    (hS _ (List.mem_flatten.mpr ⟨w,hw,hb⟩))

theorem untouched_arcs (F : FaceBook A) (m : A→Bool) (t : A→A)
    (hM : ∀ d∈F.flatten,m d=false) :
    (faceArcs F).map (mapSource (markedFlip m t)) = faceArcs F := by
  conv_rhs => rw [← List.map_id (faceArcs F)]
  apply List.map_congr_left
  rintro ⟨a,b⟩ hL
  obtain ⟨w,hw,hA⟩ := List.mem_flatMap.mp hL
  have hh := hM a (List.mem_flatten.mpr ⟨w,hw,(mem_cycleArcs hA).1⟩)
  simp [mapSource,markedFlip,hh]

#print axioms insert_arcs
end Kuratowski.Zero
