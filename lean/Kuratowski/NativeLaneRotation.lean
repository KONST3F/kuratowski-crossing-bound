import Kuratowski.NativeLanes

namespace Kuratowski.Rotation.NativeLanes
open LaneSubdivision
noncomputable section

def mapPair {α β : Type} (f : α→β) (p : α×α) : β×β := (f p.1,f p.2)

private theorem weave_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α→β) (hf : Function.Injective f) (ps as : List (α×α)) :
    weave (ps.map (mapPair f)) (as.map (mapPair f)) = (weave ps as).map (mapPair f) := by
  induction ps generalizing as with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have H (x : α) : swapDart (f a) (f b) (f x)=f (swapDart a b x) := by
      by_cases ha : x=a
      · simp [ha]
      · by_cases hb : x=b
        · simp [hb]
        · have ha' : f x≠f a := fun h => ha (hf h)
          have hb' : f x≠f b := fun h => hb (hf h)
          simp [swapDart,ha,hb,ha',hb']
    change weave (ps.map (mapPair f))
      ((as.map (mapPair f)).map (mapSource (swapDart (f a) (f b)))) =
      (weave ps (as.map (mapSource (swapDart a b)))).map (mapPair f)
    rw [← ih]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact Prod.ext (H p.1) rfl

private theorem faceArcs_mapPair {α β : Type} (f : α→β) (B : FaceBook α) :
    faceArcs (B.map (List.map f))=(faceArcs B).map (mapPair f) := faceArcs_map f B

private theorem flatten_map {α β : Type} (f : α→β) (B : FaceBook α) :
    (B.map (List.map f)).flatten=B.flatten.map f := by
  induction B with
  | nil => rfl
  | cons w B ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

private theorem source_book {α : Type} (B : FaceBook α) :
    (faceArcs B).map Prod.fst=B.flatten := by
  simp [faceArcs,List.map_flatMap,map_src_cycleArcs]

private theorem source_unique {α : Type} (l : List (α × α)) (h : (l.map Prod.fst).Nodup)
    {a b c : α} (hb : (a,b) ∈ l) (hc : (a,c) ∈ l) : b=c := by
  induction l with
  | nil => cases hb
  | cons p l ih =>
    obtain ⟨hd,hrest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hb with (hb|hb) <;> rcases List.mem_cons.mp hc with (hc|hc)
    · exact congrArg Prod.snd (hb.trans hc.symm)
    · exact (hd (List.mem_map.mpr ⟨(a,c),hc,by change a=p.1; exact congrArg Prod.fst hb⟩)).elim
    · exact (hd (List.mem_map.mpr ⟨(a,b),hb,by change a=p.1; exact congrArg Prod.fst hc⟩)).elim
    · exact ih hrest hb hc

def bookNext {α : Type} [DecidableEq α] (B : FaceBook α) (a : α) : α :=
  ((faceArcs B).find? fun p => decide (p.1=a)).elim a Prod.snd

theorem bookNext_spec {α : Type} [DecidableEq α] (B : FaceBook α) (hN : B.flatten.Nodup)
    {a b : α} (h : (a,b)∈faceArcs B) : b=bookNext B a := by
  unfold bookNext
  cases hp : (faceArcs B).find? (fun p => decide (p.1=a)) with
  | none => exact ((List.find?_eq_none.mp hp) (a,b) h (decide_eq_true rfl)).elim
  | some p =>
    have he : p.1=a := of_decide_eq_true (List.find?_some (p:=fun q : α×α => decide (q.1=a)) hp)
    have hpM : p∈faceArcs B := List.mem_of_find?_eq_some hp
    have hP : (a,p.2)∈faceArcs B := he ▸ (show (p.1,p.2)∈faceArcs B from hpM)
    change b=p.2
    exact source_unique _ ((source_book B).symm ▸ hN) h hP

variable {E : Type} [DecidableEq E]

omit [DecidableEq E] in
private theorem old_ribbon_darts (es : List E) :
    pairedDarts (oldPairs es)=es.flatMap (fun e => [(e,false),(e,true)]) := by
  simp [oldPairs,pairedDarts,List.flatMap_map]

omit [DecidableEq E] in
private theorem old_ribbons_nodup (es : List E) (hN : es.Nodup) :
    (pairedDarts (oldPairs es)).Nodup := by
  rw [old_ribbon_darts,List.nodup_flatMap]
  refine ⟨fun e _ => by simp,hN.imp ?_⟩
  intro e f hef x he hf
  have H (q : E) (h : x ∈ [(q,false),(q,true)]) : x.1=q := by
    rcases List.mem_cons.mp h with (rfl|h)
    · rfl
    · rw [List.mem_singleton.mp h]
  exact hef ((H _ he).symm.trans (H _ hf))

theorem mate_oldPairs (es : List E) (hN : es.Nodup) (hE : ∀ e : E,e∈es) (a : OldDart E) :
    treeMate (oldPairs es) a=oldFlip a := by
  have h (e : E) : ((e,false),(e,true))∈oldPairs es := List.mem_map.mpr ⟨e,hE e,rfl⟩
  rcases a with ⟨e,(_|_)⟩
  · exact treeMate_left_of_mem (old_ribbons_nodup es hN) (h e)
  · exact treeMate_right_of_mem (old_ribbons_nodup es hN) (h e)

/-- Raw supplier with no unexplained successor function: the only old
turn premise is the actual base weave relation. -/
theorem splice_from_book (lanes : E→ℕ) (vs fs : FaceBook (OldDart E)) (es : List E)
    (hVN : vs.flatten.Nodup) (hEN : es.Nodup)
    (hV : ∀ a : OldDart E, a∈vs.flatten) (hE : ∀ e : E, e∈es)
    (hBase : (weave (oldPairs es) (faceArcs vs)).Perm (faceArcs fs))
    (hEuler : fs.length+vs.length=(oldPairs es).length+2) :
    (weave (pairs lanes es) (faceArcs (promoted lanes vs es))).Perm (faceArcs (spliced lanes fs)) ∧
      (spliced lanes fs).length+(promoted lanes vs es).length=(pairs lanes es).length+2 := by
  have hBase' := hBase
  rw [weave_is_treeMate] at hBase'
  have same := same_darts_of_src_perm vs fs _ hBase'
  have hNext {a b : OldDart E} (h : (a,b)∈faceArcs vs) := bookNext_spec vs hVN h
  refine splice_preserves_rotation lanes vs fs es (bookNext vs) hVN
    (same.nodup_iff.mp hVN) hEN hV (fun d => same.mem_iff.mp (hV d)) hE ?_ ?_ hEuler
  · intro a b h
    exact hNext h
  · intro a b h
    obtain ⟨⟨c,d⟩,hd,hEq⟩ := List.mem_map.mp (hBase'.mem_iff.mpr h)
    change (treeMate (oldPairs es) c,d)=(a,b) at hEq
    obtain ⟨ha,hb⟩ := Prod.mk.inj hEq
    rw [mate_oldPairs es hEN hE] at ha
    rw [← ha,oldFlip_twice,← hb]
    exact hNext hd

section Actual
variable {V : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable (lanes : E→ℕ) (D : Rotation.DartRotation G Finset.univ)

def oldEdgeList (es : List E) : List (Finset.univ : Finset E) :=
  es.map (fun e => ⟨e,Finset.mem_univ _⟩)

def newEdgeList (es : List E) : List (Finset.univ : Finset (Piece lanes)) :=
  es.flatMap (fun e => List.ofFn (fun (i : Fin (lanes e+1)) =>
    ⟨⟨e,i⟩,Finset.mem_univ _⟩))

variable (es : List E)

omit [DecidableEq E] [Fintype V] in
theorem erase_old_ribbons :
    (ribbons (oldEdgeList es)).map (mapPair oldDartEquiv.symm)=oldPairs es := by
  simp only [oldEdgeList,oldPairs,ribbons,List.map_map,mapPair,oldDartEquiv,dartPair,Function.comp_def,Equiv.coe_fn_symm_mk]

omit [DecidableEq E] [Fintype V] in
theorem lift_new_ribbons :
    ribbons (newEdgeList lanes es)=(pairs lanes es).map (mapPair (newDartEquiv lanes)) := by
  simp only [newEdgeList,ribbons,pairs,List.map_flatMap,List.map_ofFn,mapPair,newDartEquiv,
    dartPair,segmentPair,Function.comp_def,Equiv.coe_fn_mk]

def refinedFaces (F : FaceBook (Rotation.Dart (Finset.univ : Finset E))) :
    FaceBook (Rotation.Dart (Finset.univ : Finset (Piece lanes))) :=
  (spliced lanes (F.map (List.map oldDartEquiv.symm))).map (List.map (newDartEquiv lanes))

/-- The order on the definite native rotation and face books is checked
after physically subdividing the original multigraph. This preserves the
face count and the Euler equality, using no drawing existence premise.
The input rotation book can, for example, be the exact verified K3,3
base certificate; it cannot be merely a collection of event counts. -/
theorem native_splice_certificate (F : FaceBook (Rotation.Dart (Finset.univ : Finset E)))
    (hEN : es.Nodup) (hE : ∀ e : E,e∈es)
    (hBase : (weave (ribbons (oldEdgeList es)) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons (oldEdgeList es)).length+2) :
    let D' := DartRotation.subdivide lanes D
    let F' := refinedFaces lanes F
    let ps' := ribbons (newEdgeList lanes es)
    (weave ps' (faceArcs D'.initial)).Perm (faceArcs F') ∧
      F'.length + D'.initial.length=ps'.length+2 ∧ F'.length=F.length := by
  let f := (oldDartEquiv (E:=E)).symm
  let g := newDartEquiv lanes
  let Fr := F.map (List.map f)
  let Vr := DartRotation.oldInitial D
  have H := hBase.map (mapPair f)
  rw [← weave_map f f.injective,erase_old_ribbons] at H
  have HB : (weave (oldPairs es) (faceArcs Vr)).Perm (faceArcs Fr) := by
    change (weave (oldPairs es) (faceArcs (D.initial.map (List.map f)))).Perm
      (faceArcs (F.map (List.map f)))
    rw [faceArcs_mapPair,faceArcs_mapPair]
    exact H
  have hVrN : Vr.flatten.Nodup := by
    simp only [Vr,DartRotation.oldInitial,flatten_map]
    exact D.initial_nodup.map f.injective
  have hVr (d : OldDart E) : d∈Vr.flatten := by
    simp only [Vr,DartRotation.oldInitial,flatten_map]
    exact List.mem_map.mpr ⟨oldDartEquiv d,D.dart_mem_initial _,oldDartEquiv.left_inv d⟩
  have hEul : Fr.length+Vr.length=(oldPairs es).length+2 := by
    simpa only [Vr,DartRotation.oldInitial,Fr,oldPairs,ribbons,oldEdgeList,List.length_map] using hEuler
  obtain ⟨hS,hEc⟩ := splice_from_book lanes Vr Fr es hVrN hEN hVr hE HB hEul
  have hNative := DartRotation.native_initial lanes D es hEN hE
  have hT := hS.map (mapPair g)
  rw [← weave_map g g.injective,← lift_new_ribbons] at hT
  refine ⟨?_,?_,?_⟩
  · have H' := weave_preserves_perm (ribbons (newEdgeList lanes es)) (hNative.flatMap_right cycleArcs)
    have hT' :
        (weave (ribbons (newEdgeList lanes es))
          (faceArcs ((promoted lanes Vr es).map (List.map g)))).Perm
          (faceArcs (refinedFaces lanes F)) := by
      change (weave (ribbons (newEdgeList lanes es))
        (faceArcs ((promoted lanes Vr es).map (List.map g)))).Perm
        (faceArcs ((spliced lanes Fr).map (List.map g)))
      rw [faceArcs_mapPair,faceArcs_mapPair]
      exact hT
    exact H'.trans hT'
  · rw [hNative.length_eq,lift_new_ribbons]
    simpa only [refinedFaces,Fr,List.length_map] using hEc
  · simp [refinedFaces,spliced_count]

end Actual
end
end Kuratowski.Rotation.NativeLanes

#print axioms Kuratowski.Rotation.NativeLanes.splice_from_book
#print axioms Kuratowski.Rotation.NativeLanes.native_splice_certificate

