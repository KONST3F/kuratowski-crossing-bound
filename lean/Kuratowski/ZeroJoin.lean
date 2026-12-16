import Kuratowski.ZeroInsert

/-! Reinsertion into one face: two new adjacent vertices may have arbitrarily
many spokes, in two successive blocks of the expanded boundary. -/
namespace Kuratowski.Zero
open Rotation

variable {A : Type}

def centers (t : A→A) (a : A) (L R : List A) : FaceBook A :=
  [a::(L.map t).reverse,t a::(R.map t).reverse]

def middle (t : A→A) (a : A) (L R : List A) : List A :=
  a::((R.map t).reverse ++ t a::(L.map t).reverse)

private theorem joinedPath (t : A→A) (m : A→Bool) (x y : A) (L : List A)
    (hx : m (t x)=false) (hL : ∀ d∈L,m d=true) :
    (pathArcs x L y).map (mapSource t) =
       (pathArcs (t x) L y).map (mapSource (markedFlip m t)) := by
  have hTail (q : A) (hq : m q=true) (T : List A) (hT : ∀ d∈T,m d=true) :
      (pathArcs q T y).map (mapSource t) =
       (pathArcs q T y).map (mapSource (markedFlip m t)) := by
    induction T generalizing q with
    | nil => simp [pathArcs,mapSource,markedFlip,hq]
    | cons w T ih =>
      rw [pathArcs,List.map_cons,List.map_cons,ih w (hT w List.mem_cons_self)
        (fun d hd => hT d (List.mem_cons_of_mem _ hd))]
      simp [mapSource,markedFlip,hq]
  cases L with
  | nil => simp [pathArcs,mapSource,markedFlip,hx]
  | cons w L =>
    rw [pathArcs,pathArcs,List.map_cons,List.map_cons,hTail w (hL w List.mem_cons_self) L
      (fun d hd => hL d (List.mem_cons_of_mem _ hd))]
    simp [mapSource,markedFlip,hx]

theorem joinCenters (t : A→A) (ht : Function.Involutive t) (m : A→Bool)
    (a : A) (L R : List A) (ha : m a=false) (hta : m (t a)=false)
    (hM : ∀ d∈L++R,m (t d)=true) :
    ((faceArcs (centers t a L R)).map (mapSource t)).Perm
      ((cycleArcs (middle t a L R)).map (mapSource (markedFlip m t))) ∧
    (middle t a L R).filter m=((L++R).map t).reverse := by
  have marked (X : List A) (hX : X⊆L++R) (d : A) (hd : d∈(X.map t).reverse) : m d=true := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact hM q (hX hq)
  have hL := marked L (List.subset_append_left _ _)
  have hR := marked R (List.subset_append_right _ _)
  constructor
  · simp only [centers,faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      middle,cycleArcs,pathArcs_break,List.map_append]
    rw [joinedPath t m a a _ hta hL,joinedPath t m (t a) (t a) _ (by rw [ht,ha]) hR, ht a]
    exact List.perm_append_comm
  · simp only [middle,List.filter_cons,ha,hta,Bool.false_eq_true,ite_false,List.filter_append,
      List.filter_eq_self.mpr hL,List.filter_eq_self.mpr hR,List.map_append,List.reverse_append]

/-- Exact face count and exact successor words of the extended rotation. -/
theorem joinInside (W : FaceBook A) (c : List A) (U : FaceBook A)
    (s : A→List A) (t : A→A) (ht : Function.Involutive t) (m : A→Bool)
    (a : A) (L R : List A)
    (h : ((faceArcs W).map (mapSource t)).Perm (faceArcs (c::U)))
    (hNE : ∀ f∈U,f≠[]) (hU : ∀ d∈U.flatten,s d=[])
    (hOld : ∀ d∈W.flatten,m d=false ∧ m (t d)=false)
    (hS : ∀ d∈W.flatten,∀ x∈s d,m x=true ∧ m (t x)=true)
    (ha : m a=false) (hta : m (t a)=false)
    (hL : c.flatMap s ~r L++R) (hNN : L++R ≠ []) :
    ∃ F : FaceBook A,
      ((faceArcs (centers t a L R ++ expanded s W)).map (mapSource t)).Perm (faceArcs F) ∧
      F.length=(L++R).length+U.length ∧ (∀ f∈F,f≠[]) := by
  have hFirst := insert_arcs W (c::U) s m t h (fun d hd => (hOld d hd).2)
    (fun d hd x hx => (hS d hd x hx).1)
  have hPerm := same_darts_of_src_perm W (c::U) t h
  have hc : c⊆W.flatten := fun _ h => hPerm.mem_iff.mpr (List.mem_append_left _ h)
  have hu : U.flatten⊆W.flatten := fun _ h => hPerm.mem_iff.mpr (List.mem_append_right _ h)
  have hEq : expanded s U=U := by
    conv_rhs => rw [← List.map_id U]
    apply List.map_congr_left
    intro w hw
    exact expand_fixed s w (fun x hx => hU x (List.mem_flatten.mpr ⟨w,hw,hx⟩))
  change ((faceArcs (expanded s W)).map (mapSource t)).Perm
    ((cycleArcs (expand s c) ++ faceArcs (expanded s U)).map (mapSource (markedFlip m t))) at hFirst
  rw [hEq,List.map_append,untouched_arcs U m t (fun d hd => (hOld d (hu hd)).1)] at hFirst
  have hM (d : A) (hd : d∈L++R) : m (t d)=true := by
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp (hL.mem_iff.mpr hd)
    exact (hS _ (hc hq) d hm).2
  obtain ⟨hSecond,hF⟩ := joinCenters t ht m a L R ha hta hM
  have hs : (expand s c).filter m ~r L++R := by
    rw [expand_filter s c m (fun d hd => (hOld d (hc hd)).1)
      (fun d hd x hx => (hS d (hc hd) x hx).1)]
    exact hL
  have hn : (expand s c).filter m≠[] := by
    intro hnil
    rw [hnil] at hs
    exact hNN (List.isRotated_nil_iff'.mp hs).symm
  have hrot : (middle t a L R).filter m ~r (((expand s c).filter m).map t).reverse := by
    rw [hF]
    exact (hs.symm.map t).reverse
  obtain ⟨B,hB,hCount,hBN⟩ := glueBands m t ht _ _ hn hrot
  rw [List.map_append] at hB
  refine ⟨B++U,?_,by rw [List.length_append,hCount,hs.perm.length_eq],?_⟩
  · simp only [faceArcs,List.flatMap_append,List.map_append]
    apply (hSecond.append hFirst).trans
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans hB).append_right _
  · intro f hf
    exact (List.mem_append.mp hf).elim (hBN _) (hNE _)

#print axioms joinInside
end Kuratowski.Zero
