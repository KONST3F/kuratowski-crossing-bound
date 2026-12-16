import Kuratowski.LiveCover

namespace Kuratowski.Rotation.PoleDeletion
open scoped Classical
open FaceSimplicity
noncomputable section
variable {V E : Type} [Fintype E] {G : Graph V E} (v : V)
def oldEdge (e : allEdges (E:=OutsideEdge G v)) : allEdges (E:=E) :=
  ⟨e.val.val,Finset.mem_univ _⟩

private theorem oldEdge_injective : Function.Injective (oldEdge (G:=G) v) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : allEdges (E:=E) => x.val) h))

def projectEdge (e : allEdges (E:=E)) : Option (allEdges (E:=OutsideEdge G v)) :=
  if h : ¬G.Incident e.val v then some ⟨⟨e.val,h⟩,Finset.mem_univ _⟩ else none

def projectEdges (es : List (allEdges (E:=E))) : List (allEdges (E:=OutsideEdge G v)) :=
  es.filterMap (projectEdge (G:=G) v)

theorem projectEdges_lift (es : List (allEdges (E:=E))) :
    (projectEdges (G:=G) v es).map (oldEdge v)=unstar es G v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (List.filterMap (projectEdge v) (e::es)).map (oldEdge v) =
      List.filter (fun e => decide (¬G.Incident e.val v)) (e::es)
    rw [List.filterMap_cons,List.filter_cons]
    by_cases h : ¬G.Incident e.val v
    · rw [projectEdge,dite_eq_left h,ite_eq_left (decide_eq_true h)]
      change e::(projectEdges v es).map (oldEdge v)=e::unstar es G v
      exact congrArg (List.cons e) ih
    · rw [projectEdge,dite_eq_right h,ite_eq_right (by simp [h])]
      exact ih

theorem projectEdges_nodup (es : List (allEdges (E:=E))) (h : es.Nodup) :
    (projectEdges (G:=G) v es).Nodup := by
  apply nodup_of_map_nodup (oldEdge v)
  rw [projectEdges_lift]
  exact List.filter_sublist.nodup h

theorem projectEdges_all (es : List (allEdges (E:=E))) (h : ∀ e : allEdges (E:=E),e∈es)
    (e : allEdges (E:=OutsideEdge G v)) : e∈projectEdges (G:=G) v es := by
  apply List.mem_filterMap.mpr
  refine ⟨oldEdge v e,h _,?_⟩
  rw [projectEdge,dite_eq_left (show ¬ G.Incident (oldEdge v e).val v from e.val.property)]
  rfl

def downBook (W : FaceBook (DType E)) : FaceBook (DType (OutsideEdge G v)) :=
  W.map (List.filterMap (project (G:=G) v))

def upBook (W : FaceBook (DType (OutsideEdge G v))) : FaceBook (DType E) :=
  W.map (List.map (oldDart v))

theorem up_down_book (W : FaceBook (DType E)) :
    upBook (G:=G) v (downBook v W)=liveBook (G:=G) v W := by
  rw [upBook,downBook,liveBook,List.map_map]
  apply List.map_congr_left
  intro w _
  exact project_filter_map v w

theorem up_flatten (W : FaceBook (DType (OutsideEdge G v))) :
    (upBook (G:=G) v W).flatten=W.flatten.map (oldDart v) := by
  induction W with
  | nil => rfl
  | cons w W ih => change w.map (oldDart v) ++ (upBook v W).flatten=(w++W.flatten).map (oldDart v)
                   rw [ih,List.map_append]

theorem downBook_nodup (W : FaceBook (DType E)) (h : (liveBook (G:=G) v W).flatten.Nodup) :
    (downBook (G:=G) v W).flatten.Nodup := by
  rw [← up_down_book] at h
  have H := h
  rw [up_flatten] at H
  exact nodup_of_map_nodup _ _ H

theorem downBook_nonempty (W : FaceBook (DType E))
    (h : ∀ f∈liveBook (G:=G) v W,f≠[]) :
    ∀ f∈downBook (G:=G) v W,f≠[] := by
  intro f hf he
  have hm : f.map (oldDart v) ∈ upBook v (downBook v W) := List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [up_down_book] at hm
  exact h _ hm (he ▸ rfl)

private theorem pair_injective {A B : Type} (f : A → B) (hf : Function.Injective f) :
    Function.Injective (Prod.map f f) := by
  intro a b h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))

private theorem pathArcs_lift {A B : Type} (f : A → B) (a b : A) (L : List A) :
    (pathArcs a L b).map (Prod.map f f) = pathArcs (f a) (L.map f) (f b) := by
  induction L generalizing a with
  | nil => rfl
  | cons p L ih =>
    change (f a,f p)::(pathArcs p L b).map (Prod.map f f) = (f a,f p)::pathArcs (f p) (L.map f) (f b)
    rw [ih]

private theorem faceArcs_lift {A B : Type} (f : A → B) (W : FaceBook A) :
    (faceArcs W).map (Prod.map f f) = faceArcs (W.map (List.map f)) := by
  have hc (L : List A) : (cycleArcs L).map (Prod.map f f)=cycleArcs (L.map f) := by
    cases L with
    | nil => rfl
    | cons a L => exact pathArcs_lift f a a L
  induction W with
  | nil => rfl
  | cons L W ih =>
    change (cycleArcs L ++ faceArcs W).map (Prod.map f f) =
      cycleArcs (L.map f) ++ faceArcs (W.map (List.map f))
    rw [List.map_append,hc,ih]

private theorem swap_lift {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (a b x : A) :
    f (swapDart a b x)=swapDart (f a) (f b) (f x) := by
  by_cases ha : x=a
  · rw [ha,swapDart_left,swapDart_left]
  · by_cases hb : x=b
    · rw [hb,swapDart_right,swapDart_right]
    · rw [swapDart_of_ne _ _ _ ha hb,swapDart_of_ne _ _ _
        (fun h => ha (hf h)) (fun h => hb (hf h))]

private theorem weave_lift {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (es arcs : List (A×A)) :
    (weave es arcs).map (Prod.map f f) =
      weave (es.map (Prod.map f f)) (arcs.map (Prod.map f f)) := by
  induction es generalizing arcs with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨a,b⟩
    change (weave es (arcs.map (mapSource (swapDart a b)))).map (Prod.map f f) =
      weave (es.map (Prod.map f f)) ((arcs.map (Prod.map f f)).map (mapSource (swapDart (f a) (f b))))
    rw [ih,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨x,y⟩ _
    exact Prod.ext (swap_lift f hf a b x) rfl

private theorem ribbons_lift (es : List (allEdges (E:=OutsideEdge G v))) :
    (ribbons es).map (Prod.map (oldDart v) (oldDart v)) = ribbons (es.map (oldEdge v)) := by
  simp only [ribbons,List.map_map]
  rfl

variable [Fintype V]
variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)
variable (hC : UnitRouting.Stage.DeletionThree G) (hV : 3≤Fintype.card V)

private theorem initial_permutation (W : FaceBook (DType E))
    (hW : D.initial.Perm (D.word v::W)) :
    (rotation v D hC hV).initial.Perm (downBook (G:=G) v W) := by
  let L : List (OutsideVertex v) := Finset.univ.toList
  let S := L.map (fun x => D.word x.val)
  have hDN : D.initial.Nodup := List.Nodup.map D.word_injective (Finset.nodup_toList _)
  have hN := List.nodup_cons.mp (hW.nodup_iff.mp hDN)
  have hS : S.Nodup := List.Nodup.map (fun a b h => Subtype.ext (D.word_injective h)) (Finset.nodup_toList _)
  have hPerm : S.Perm W := nodup_perm_same_members S W hS hN.2 (by
    intro w
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp (hW.mem_iff.mp (D.mem_initial_word x.val)) with h|h
      · exact (x.property (D.word_injective h)).elim
      · exact h
    · intro h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (hW.mem_iff.mpr (List.mem_cons_of_mem _ h))
      have hx : x≠v := fun he => hN.1 (he ▸ h)
      exact List.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
  have hDown := hPerm.map (List.filterMap (project (G:=G) v))
  change (rotation v D hC hV).initial.Perm (W.map (List.filterMap (project (G:=G) v)))
  change (L.map ((List.filterMap (project (G:=G) v)) ∘ (fun x : OutsideVertex v => D.word x.val))).Perm _
  simpa only [S,List.map_map,Function.comp_apply] using hDown

private theorem perm_of_injection {A B : Type} (f : A → B) (hf : Function.Injective f)
    {l r : List A} (h : (l.map f).Perm (r.map f)) : l.Perm r := by
  let inv (b : B) : Option A := if he : ∃ a,f a=b then some (Classical.choose he) else none
  have he : inv ∘ f=some := by
    funext a
    have H : ∃ x,f x=f a := ⟨a,rfl⟩
    change (if h : ∃ x,f x=f a then some (Classical.choose h) else none)=some a
    rw [dite_eq_left H,hf (Classical.choose_spec H)]
  simpa only [List.filterMap_map,he,List.filterMap_some] using h.filterMap inv

variable [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))]

include hC hV in
/-- Transport the exact ghost-free cyclic face relation back to
canonical edge IDs of the induced original graph. -/
theorem native_face_projection (W F : FaceBook (DType E))
    (hW : D.initial.Perm (D.word v::W))
    (hA : (weave (ribbons (unstar es G v)) (faceArcs (liveBook (G:=G) v W))).Perm
      (faceArcs (liveBook (G:=G) v F))) :
    (weave (ribbons (projectEdges (G:=G) v es))
      (faceArcs (rotation v D hC hV).initial)).Perm (faceArcs (downBook (G:=G) v F)) := by
  apply (weave_preserves_perm _ ((initial_permutation v D hC hV W hW).flatMap_right cycleArcs)).trans
  apply perm_of_injection (Prod.map (oldDart v) (oldDart v)) (pair_injective _ (oldDart_injective v))

  rw [weave_lift _ (oldDart_injective v),ribbons_lift,projectEdges_lift]
  let up := Prod.map (oldDart (G:=G) v) (oldDart (G:=G) v)
  change (weave (ribbons (unstar es G v)) ((faceArcs (downBook v W)).map up)).Perm
    ((faceArcs (downBook v F)).map up)
  dsimp only [up]
  rw [faceArcs_lift,faceArcs_lift]
  change (weave (ribbons (unstar es G v)) (faceArcs (upBook v (downBook v W)))).Perm
    (faceArcs (upBook v (downBook v F)))
  rwa [up_down_book,up_down_book]

private theorem partition_perm {A : Type} (p : A → Bool) (L : List A) :
    ((L.filter p)++(L.filter (fun x => !p x))).Perm L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases he : p x
    · simpa [he] using List.perm_middle.trans (ih.cons x)
    · simpa [he] using ih.cons x

include hEs hAll in
omit [Fintype V] [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))] in
theorem incident_word_count (hG : G.Loopless) :
    (D.word v).length+(unstar es G v).length = es.length := by
  let incident : List (allEdges (E:=E)) := es.filter (fun e => decide (G.Incident e.val v))
  have ih : (incident++unstar es G v).Perm es := by
    have H := partition_perm (fun e => decide (G.Incident e.val v)) es
    change (incident ++ List.filter (fun e => !decide (G.Incident e.val v)) es).Perm es at H
    simpa only [unstar,decide_not] using H
  have hID : ((D.word v).map Prod.fst).Nodup := (D.nodup v).map_on (by
    intro a ha b hb he
    obtain ⟨e,s⟩ := a
    obtain ⟨e',s'⟩ := b
    change e=e' at he
    subst e'
    cases s <;> cases s'
    · rfl
    · exact (hG e.val (((D.contents v _).mp ha).trans ((D.contents v _).mp hb).symm)).elim
    · exact (hG e.val (((D.contents v _).mp hb).trans ((D.contents v _).mp ha).symm)).elim
    · rfl)
  have hm : ((D.word v).map Prod.fst).Perm incident := by
    apply nodup_perm_same_members _ _ hID (List.filter_sublist.nodup hEs)
    intro e
    rw [List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨⟨e',b⟩,hd,hEq⟩
      change e'=e at hEq
      subst e'
      refine ⟨hAll e,decide_eq_true ?_⟩
      have hh := (D.contents v _).mp hd
      cases b
      · exact Or.inl hh
      · exact Or.inr hh
    · rintro ⟨_,h⟩
      rcases of_decide_eq_true h with ha|hb
      · exact ⟨(e,false),(D.contents v _).mpr ha,rfl⟩
      · exact ⟨(e,true),(D.contents v _).mpr hb,rfl⟩
  have hA := (hm.append_right (unstar es G v)).trans ih
  simpa only [List.length_append,List.length_map] using hA.length_eq

include hEs hAll hC hV in
omit [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))] in
theorem native_euler_deletion (W F resto : FaceBook (DType E)) (cover : List (DType E))
    (hG : G.Loopless) (hW : D.initial.Perm (D.word v::W))
    (hL : F.length=(D.word v).length+resto.length)
    (hEuler : F.length+D.initial.length=(ribbons es).length+2) :
    (downBook (G:=G) v (cover::resto)).length + (rotation v D hC hV).initial.length =
      (ribbons (projectEdges (G:=G) v es)).length+2 := by
  have hV' := (initial_permutation v D hC hV W hW).length_eq
  have hW' := hW.length_eq
  have hE := congrArg List.length (projectEdges_lift (G:=G) v es)
  have hN := incident_word_count v D es hEs hAll hG
  simp only [downBook,List.length_map,List.length_cons,ribbons] at *
  omega

#print axioms native_face_projection
#print axioms native_euler_deletion

end
end Kuratowski.Rotation.PoleDeletion

