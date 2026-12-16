import RoomSplice
import RoomRotation

/-! Ordered lane subdivision shared by the two oriented face occurrences
of one physical edge. Expanded darts retain an actual segment identity;
changing side reverses the slot order, rather than duplicating lanes. -/
namespace Kuratowski.Rotation.LaneSubdivision
open RoomSplice
open Classical
noncomputable section

variable {E : Type} (lanes : E→ℕ)
abbrev OldDart (E : Type) := E×Bool
abbrev Piece := (e : E) × Fin (lanes e+1)
abbrev Dart := Piece lanes×Bool

def forward (e : E) (i : Fin (lanes e+1)) : Dart lanes := (⟨e,i⟩,false)
def backward (e : E) (i : Fin (lanes e+1)) : Dart lanes := (⟨e,i⟩,true)

def flip (d : Dart lanes) : Dart lanes := (d.1,!d.2)
def oldFlip (d : OldDart E) : OldDart E := (d.1,!d.2)

@[simp] theorem flip_twice (d : Dart lanes) : flip lanes (flip lanes d)=d := by
  rcases d with ⟨p,(_|_)⟩ <;> rfl
@[simp] theorem oldFlip_twice (d : OldDart E) : oldFlip (oldFlip d)=d := by
  rcases d with ⟨p,(_|_)⟩ <;> rfl

def traverse (e : E) (b : Bool) (i : Fin (lanes e+1)) : Dart lanes :=
  (⟨e,if b then i.rev else i⟩,b)

def lift (d : OldDart E) : Dart lanes := traverse lanes d.1 d.2 0

def laneBack (e : E) (i : Fin (lanes e)) : Dart lanes := backward lanes e i.castSucc
def laneFwd (e : E) (i : Fin (lanes e)) : Dart lanes := forward lanes e i.succ

def segmentPair (p : Piece lanes) : Dart lanes × Dart lanes := ((p,false),(p,true))

def laneBook (es : List E) : FaceBook (Dart lanes) :=
  es.flatMap fun e => List.ofFn (fun i : Fin (lanes e) => [laneBack lanes e i,laneFwd lanes e i])

def pairs (es : List E) : List (Dart lanes × Dart lanes) :=
  es.flatMap fun e => List.ofFn (fun i : Fin (lanes e+1) => segmentPair lanes ⟨e,i⟩)

def oldPairs (es : List E) : List (OldDart E × OldDart E) :=
  es.map fun e => ((e,false),(e,true))

def promoted (vs : FaceBook (OldDart E)) (es : List E) : FaceBook (Dart lanes) :=
  (vs.map (List.map (lift lanes))) ++ laneBook lanes es

def slotList (e : E) (b : Bool) : List (Fin (lanes e)) :=
  if b then (List.finRange (lanes e)).reverse else List.finRange (lanes e)

@[simp] theorem opposite_slots (e : E) :
    slotList lanes e true=(slotList lanes e false).reverse := rfl

theorem slotList_same_lane (e : E) (b : Bool) (i : Fin (lanes e)) :
    i∈slotList lanes e b := by cases b <;> simp [slotList]

def pads (d : Dart lanes) : List (Dart lanes) :=
  let e := d.1.1
  let i := d.1.2
  if d.2 then
    if i=Fin.last (lanes e) then List.ofFn (fun j : Fin (lanes e) => traverse lanes e true j.succ)
    else []
  else
    if i=0 then List.ofFn (fun j : Fin (lanes e) => traverse lanes e false j.succ)
    else []

@[simp] theorem pads_lift (d : OldDart E) :
    pads lanes (lift lanes d) = List.ofFn (fun j : Fin (lanes d.1) => traverse lanes d.1 d.2 j.succ) := by
  rcases d with ⟨e,(_|_)⟩
  · change (if (0 : Fin (lanes e+1))=0 then
        List.ofFn (fun j : Fin (lanes e) => traverse lanes e false j.succ) else []) = _
    exact ite_eq_left rfl
  · simp [pads,lift,traverse,Fin.rev_zero]

/-- On the reverse face occurrence, the slots are read in reverse. The
new dart at a slot is different on the two sides, and identifies the same
native carrier segment as declared by its index. -/
theorem pads_forward (e : E) :
    pads lanes (lift lanes (e,false)) = (slotList lanes e false).map (laneFwd lanes e) := by
  rw [pads_lift]
  change _ = (List.finRange (lanes e)).map _
  rw [List.finRange,List.map_ofFn]
  rfl

theorem pads_backward (e : E) :
    pads lanes (lift lanes (e,true)) = (slotList lanes e true).map (laneBack lanes e) := by
  rw [pads_lift]
  change _ = (List.finRange (lanes e)).reverse.map _
  rw [List.finRange_reverse,List.finRange,List.map_ofFn,List.map_ofFn]
  congr 1
  funext j
  simp [Function.comp_def,traverse,Fin.rev_succ,laneBack,backward]

def spliced (fs : FaceBook (OldDart E)) : FaceBook (Dart lanes) :=
  expandBook (pads lanes) (fs.map (List.map (lift lanes)))

theorem spliced_count (fs : FaceBook (OldDart E)) : (spliced lanes fs).length=fs.length := by
  simp [spliced,expandBook]

theorem band_count (es : List E) : (pairs lanes es).length=es.length+(laneBook lanes es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [pairs,laneBook,List.length_ofFn,List.length_flatMap] at *
    omega

/-- Subdivision of the physical edge rectangles preserves Euler exactly.
A zero-lane strip is covered without any special convention. -/
theorem euler_after_slots (vs fs : FaceBook (OldDart E)) (es : List E)
    (h : fs.length+vs.length=(oldPairs es).length+2) :
    (spliced lanes fs).length+(promoted lanes vs es).length=(pairs lanes es).length+2 := by
  rw [spliced_count,promoted,List.length_append,List.length_map,band_count]
  rw [oldPairs,List.length_map] at h
  omega

def faceNext (oldNext : OldDart E→OldDart E) (d : Dart lanes) : Dart lanes :=
  let e := d.1.1
  let i : Fin (lanes e+1) := d.1.2
  if d.2 then
    if h : 0 < i.val then backward lanes e ⟨i.val-1,by have := i.isLt; omega⟩
    else lift lanes (oldNext (e,false))
  else
    if h : i.val<lanes e then forward lanes e ⟨i.val+1,by omega⟩
    else lift lanes (oldNext (e,true))

def vertexNext (oldNext : OldDart E→OldDart E) (d : Dart lanes) : Dart lanes :=
  faceNext lanes oldNext (flip lanes d)

theorem faceNext_traverse (oldNext : OldDart E→OldDart E) (e : E) (b : Bool) (i : Fin (lanes e)) :
    faceNext lanes oldNext (traverse lanes e b i.castSucc)=traverse lanes e b i.succ := by
  cases b
  · have hi := i.isLt
    change (if h : i.val<lanes e then forward lanes e ⟨i.val+1,by omega⟩ else _) =
      forward lanes e i.succ
    rw [dite_eq_left hi]
    rfl
  · have hA := Fin.rev_castSucc i
    change (if h : 0 < i.castSucc.rev.val then backward lanes e ⟨i.castSucc.rev.val-1,by
        have := i.castSucc.rev.isLt; omega⟩ else _) = backward lanes e i.succ.rev
    have hp : (0 : ℕ) < ((i.castSucc).rev).val := by rw [hA,Fin.val_succ]; omega
    rw [dite_eq_left hp]
    congr 1

theorem faceNext_final (oldNext : OldDart E→OldDart E) (d : OldDart E) :
    faceNext lanes oldNext (traverse lanes d.1 d.2 (Fin.last (lanes d.1))) =
      lift lanes (oldNext (oldFlip d)) := by
  rcases d with ⟨e,(_|_)⟩
  · change (if h : lanes e<lanes e then forward lanes e ⟨lanes e+1,by omega⟩ else _) = _
    rw [dite_eq_right (lt_irrefl _)]
    rfl
  · change (if h : 0 < (Fin.last (lanes e)).rev.val then backward lanes e ⟨(Fin.last (lanes e)).rev.val-1,by
        have H := (Fin.last (lanes e)).rev.isLt; omega⟩ else _) = _
    have hp : ¬ 0<(Fin.last (lanes e)).rev.val := by rw [Fin.rev_last]; exact Nat.not_lt_zero _
    rw [dite_eq_right hp]
    rfl

theorem lift_flip_final (d : OldDart E) :
    flip lanes (lift lanes d) = traverse lanes d.1 (!d.2) (Fin.last (lanes d.1)) := by
  rcases d with ⟨e,(_|_)⟩
  · change backward lanes e 0 = backward lanes e (Fin.last (lanes e)).rev
    rw [Fin.rev_last]
  · change forward lanes e (Fin.rev 0) = forward lanes e (Fin.last (lanes e))
    rw [Fin.rev_zero]

theorem vertexNext_lift (oldNext : OldDart E→OldDart E) (d : OldDart E) :
    vertexNext lanes oldNext (lift lanes d)=lift lanes (oldNext d) := by
  unfold vertexNext
  rw [lift_flip_final]
  have H := faceNext_final lanes oldNext (oldFlip d)
  rw [oldFlip_twice] at H
  exact H

theorem vertexNext_laneBack (oldNext : OldDart E→OldDart E) (e : E) (i : Fin (lanes e)) :
    vertexNext lanes oldNext (laneBack lanes e i)=laneFwd lanes e i :=
  faceNext_traverse lanes oldNext e false i

theorem vertexNext_laneFwd (oldNext : OldDart E→OldDart E) (e : E) (i : Fin (lanes e)) :
    vertexNext lanes oldNext (laneFwd lanes e i)=laneBack lanes e i := by
  have H := faceNext_traverse lanes oldNext e true i.rev
  change faceNext lanes oldNext (backward lanes e i.rev.castSucc.rev) =
    backward lanes e i.rev.succ.rev at H
  rw [Fin.rev_castSucc,Fin.rev_succ,show i.rev.rev=i from Fin.rev_involutive i] at H
  exact H

private theorem path_ofFn {X : Type} (n : ℕ) (f : Fin (n+1)→X) (z : X) :
    pathArcs (f 0) (List.ofFn (fun j : Fin n => f j.succ)) z =
      (List.ofFn (fun j : Fin n => (f j.castSucc,f j.succ))) ++ [(f (Fin.last n),z)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [pathArcs,List.cons_append]
    congr 1
    have hL : (Fin.last n).succ=Fin.last (n+1) := Fin.ext rfl
    simpa only [Fin.succ_castSucc,hL] using ih (fun i : Fin (n+1) => f i.succ)
  
private theorem pathArcs_map {α β : Type} (f : α→β) (a b : α) (w : List α) :
    pathArcs (f a) (w.map f) (f b) = (pathArcs a w b).map (fun p => (f p.1,f p.2)) := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,pathArcs,ih]

theorem faceArcs_map {α β : Type} (f : α→β) (fs : FaceBook α) :
    faceArcs (fs.map (List.map f))=(faceArcs fs).map (fun p => (f p.1,f p.2)) := by
  induction fs with
  | nil => rfl
  | cons w rs ih =>
    cases w with
    | nil => simpa [faceArcs,cycleArcs] using ih
    | cons a xs =>
      simp only [faceArcs,List.map_cons,List.flatMap_cons,cycleArcs,List.map_append] at *
      rw [pathArcs_map,ih]

theorem path_turn (oldNext : OldDart E→OldDart E) (a b : OldDart E)
    (hb : b=oldNext (oldFlip a)) {x y : Dart lanes}
    (h : (x,y)∈pathArcs (lift lanes a) (pads lanes (lift lanes a)) (lift lanes b)) :
    y=faceNext lanes oldNext x := by
  rw [pads_lift,lift,path_ofFn] at h
  rcases List.mem_append.mp h with (hs|hs)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    have H₁ : traverse lanes a.1 a.2 i.castSucc=x := congrArg Prod.fst hi
    have H₂ : traverse lanes a.1 a.2 i.succ=y := congrArg Prod.snd hi
    rw [← H₁,← H₂,faceNext_traverse]
  · have hs := List.mem_singleton.mp hs
    obtain ⟨hx,hy⟩ := Prod.mk.inj hs
    rw [hx,hy,faceNext_final,hb]

theorem spliced_turn (oldNext : OldDart E→OldDart E) (fs : FaceBook (OldDart E))
    (hF : ∀ a b, (a,b)∈faceArcs fs → b=oldNext (oldFlip a)) :
    ∀ x y, (x,y)∈faceArcs (spliced lanes fs) → y=faceNext lanes oldNext x := by
  apply expanded_local_turn
  intro a b hab x y hp
  rw [faceArcs_map] at hab
  obtain ⟨⟨a',b'⟩,hM,hAB⟩ := List.mem_map.mp hab
  obtain ⟨ha,hb⟩ := Prod.mk.inj hAB
  subst a b
  exact path_turn lanes oldNext a' b' (hF _ _ hM) hp

theorem promoted_turn (oldNext : OldDart E→OldDart E) (vs : FaceBook (OldDart E)) (es : List E)
    (hV : ∀ a b, (a,b)∈faceArcs vs → b=oldNext a) :
    ∀ x y, (x,y)∈faceArcs (promoted lanes vs es) → y=vertexNext lanes oldNext x := by
  intro x y hXY
  unfold promoted faceArcs at hXY
  rw [List.flatMap_append,← faceArcs,← faceArcs] at hXY
  rcases List.mem_append.mp hXY with (ho|hh)
  · rw [faceArcs_map] at ho
    obtain ⟨⟨u,v⟩,huv,H⟩ := List.mem_map.mp ho
    obtain ⟨hx,hy⟩ := Prod.mk.inj H
    rw [← hx,← hy,vertexNext_lift,hV u v huv]
  · obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨e,he,hW⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hW
    simp only [cycleArcs,pathArcs,List.mem_cons,List.mem_nil_iff,or_false] at hh
    rcases hh with (h|h)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (vertexNext_laneBack lanes oldNext e i).symm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (vertexNext_laneFwd lanes oldNext e i).symm

def root (d : Dart lanes) : OldDart E := (d.1.1,d.2)

theorem lift_root (d : OldDart E) : root lanes (lift lanes d)=d :=
  Prod.eta _

theorem lift_inj : Function.Injective (lift lanes) :=
  fun _ _ h => (lift_root lanes _).symm.trans ((congrArg (root lanes) h).trans (lift_root lanes _))

theorem traverse_inj (e : E) (b : Bool) : Function.Injective (traverse lanes e b) := by
  intro i j h
  have H := congrArg (fun d : Dart lanes => d.1.2.val) h
  cases b
  · exact Fin.ext H
  · exact Fin.rev_involutive.injective (Fin.ext H)

def block (d : OldDart E) : List (Dart lanes) :=
  List.ofFn (traverse lanes d.1 d.2)

theorem lift_pads_eq_block (d : OldDart E) :
    lift lanes d :: pads lanes (lift lanes d)=block lanes d := by
  rw [pads_lift,block,List.ofFn_succ]
  rfl

theorem block_root {d : OldDart E} {s : Dart lanes} (h : s ∈ block lanes d) :
    root lanes s=d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact Prod.eta _

theorem block_mem (d : Dart lanes) : d∈block lanes (root lanes d) := by
  rcases d with ⟨⟨e,i⟩,(_|_)⟩
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · apply List.mem_ofFn.mpr
    refine ⟨i.rev,?_⟩
    change backward lanes e i.rev.rev = backward lanes e i
    exact congrArg (backward lanes e) (Fin.rev_involutive i)

private theorem flat_map_map {X Y : Type} (f : X→Y) (fs : List (List X)) :
    (fs.map (List.map f)).flatten = fs.flatten.map f := by
  induction fs with
  | nil => rfl
  | cons w rs ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

theorem spliced_flatten (fs : FaceBook (OldDart E)) :
    (spliced lanes fs).flatten=fs.flatten.flatMap (block lanes) := by
  unfold spliced
  induction fs with
  | nil => rfl
  | cons w rs ih =>
    simp only [expandBook,List.map_cons,List.flatten_cons,List.flatMap_append] at *
    rw [ih]
    congr 1
    unfold expandWord
    rw [List.flatMap_map]
    congr 1
    funext d
    exact lift_pads_eq_block lanes d

theorem spliced_nodup {fs : FaceBook (OldDart E)} (hN : fs.flatten.Nodup) :
    (spliced lanes fs).flatten.Nodup := by
  rw [spliced_flatten,List.nodup_flatMap]
  refine ⟨fun d _ => List.nodup_ofFn.mpr (traverse_inj lanes d.1 d.2),?_⟩
  apply hN.imp
  intro a b hab d ha hb
  exact hab ((block_root lanes ha).symm.trans (block_root lanes hb))

theorem spliced_complete {fs : FaceBook (OldDart E)} (h : ∀ a : OldDart E, a ∈ fs.flatten) :
    ∀ d : Dart lanes, d∈(spliced lanes fs).flatten := by
  intro d
  rw [spliced_flatten]
  exact List.mem_flatMap.mpr ⟨root lanes d,h _,block_mem lanes d⟩

private theorem laneWords_flat (e : E) :
    (List.ofFn (fun i : Fin (lanes e) => [laneBack lanes e i,laneFwd lanes e i])).flatten =
      (List.finRange (lanes e)).flatMap (fun i => [laneBack lanes e i,laneFwd lanes e i]) := by
  rw [List.flatten_eq_flatMap,List.finRange]
  have H := List.map_ofFn (f:=(id : Fin (lanes e)→Fin (lanes e)))
    (g:=fun i => [laneBack lanes e i,laneFwd lanes e i])
  simp only [Function.comp_def,id_eq] at H
  rw [← H,List.flatMap_map]
  rfl

private theorem laneBook_flat (es : List E) :
    (laneBook lanes es).flatten =
      es.flatMap (fun e => (List.finRange (lanes e)).flatMap (fun i => [laneBack lanes e i,laneFwd lanes e i])) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [laneBook,List.flatMap_cons,List.flatten_append] at *
    rw [ih,laneWords_flat]

theorem laneEnds {e f : E} {i : Fin (lanes e)} {j : Fin (lanes f)}
    {s : Dart lanes} (h : s∈[laneBack lanes e i,laneFwd lanes e i])
    (h' : s∈[laneBack lanes f j,laneFwd lanes f j]) :
    e=f ∧ i.val=j.val := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h h'
  rcases h with (h|h) <;> rcases h' with (h'|h')
  · have H := h.symm.trans h'
    exact ⟨congrArg (fun d : Dart lanes => d.1.1) H,congrArg (fun d : Dart lanes => d.1.2.val) H⟩
  · exact Bool.noConfusion (congrArg Prod.snd (h.symm.trans h'))
  · exact Bool.noConfusion (congrArg Prod.snd (h.symm.trans h'))
  · have H := h.symm.trans h'
    have hV : i.val+1=j.val+1 := congrArg (fun d : Dart lanes => d.1.2.val) H
    exact ⟨congrArg (fun d : Dart lanes => d.1.1) H,by omega⟩

theorem laneBook_nodup {es : List E} (hN : es.Nodup) : (laneBook lanes es).flatten.Nodup := by
  rw [laneBook_flat,List.nodup_flatMap]
  refine ⟨fun e _ => ?_,hN.imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_,(List.nodup_finRange _).imp ?_⟩
    · simp [laneBack,laneFwd,backward,forward]
    · intro i j hne x hi hj
      exact hne (Fin.ext (laneEnds lanes hi hj).2)
  · intro e f hef x he hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hf
    exact hef (laneEnds lanes hi hj).1

theorem lift_not_lane (a : OldDart E) (e : E) (i : Fin (lanes e)) :
    lift lanes a ∉ [laneBack lanes e i,laneFwd lanes e i] := by
  intro h
  have H : a.1=e := by
    rcases List.mem_cons.mp h with (h|h)
    · exact congrArg (fun d : Dart lanes => d.1.1) h
    · exact congrArg (fun d : Dart lanes => d.1.1) (List.mem_singleton.mp h)
  rcases a with ⟨a,(_|_)⟩ <;> change a=e at H <;> subst a
  · rcases List.mem_cons.mp h with (h|h)
    · exact Bool.noConfusion (congrArg Prod.snd h)
    · have hJ : (0:ℕ)=i.val+1 := congrArg (fun d : Dart lanes => d.1.2.val) (List.mem_singleton.mp h)
      omega
  · rcases List.mem_cons.mp h with (h|h)
    · have hJ : (Fin.rev (0 : Fin (lanes e+1))).val=i.val :=
        congrArg (fun d : Dart lanes => d.1.2.val) h
      rw [Fin.rev_zero] at hJ
      exact (Nat.not_lt_of_ge hJ.le) i.isLt
    · exact Bool.noConfusion (congrArg Prod.snd (List.mem_singleton.mp h))

theorem promoted_flat (vs : FaceBook (OldDart E)) (es : List E) :
    (promoted lanes vs es).flatten=vs.flatten.map (lift lanes)++(laneBook lanes es).flatten := by
  rw [promoted,List.flatten_append,flat_map_map]

theorem promoted_nodup {vs : FaceBook (OldDart E)} {es : List E}
    (hN : vs.flatten.Nodup) (hE : es.Nodup) : (promoted lanes vs es).flatten.Nodup := by
  rw [promoted_flat,List.nodup_append]
  refine ⟨hN.map (lift_inj lanes),laneBook_nodup lanes hE,?_⟩
  intro a ha b hb H
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  subst b
  rw [laneBook_flat] at hb
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  exact lift_not_lane lanes x e i h

theorem dart_cases (x : Dart lanes) :
    (∃ o, x=lift lanes o) ∨ ∃ (e : E) (i : Fin (lanes e)), x=laneBack lanes e i ∨ x=laneFwd lanes e i := by
  rcases x with ⟨⟨e,i⟩,(_|_)⟩
  · by_cases h : i=0
    · exact Or.inl ⟨(e,false),by rw [h]; rfl⟩
    · exact Or.inr ⟨e,i.pred h,Or.inr (by unfold laneFwd forward; rw [Fin.succ_pred])⟩
  · by_cases h : i=Fin.last (lanes e)
    · exact Or.inl ⟨(e,true),by rw [h]; change _ = backward lanes e ((0 : Fin (lanes e+1)).rev); rw [Fin.rev_zero]; rfl⟩
    · have hi : i.val<lanes e := by
        have hI := i.isLt
        have hV : i.val≠lanes e := fun hh => h (Fin.ext hh)
        omega
      exact Or.inr ⟨e,⟨i.val,hi⟩,Or.inl rfl⟩

theorem promoted_complete {vs : FaceBook (OldDart E)} {es : List E}
    (hV : ∀ a : OldDart E, a∈vs.flatten) (hE : ∀ e : E, e∈es) :
    ∀ d : Dart lanes, d∈(promoted lanes vs es).flatten := by
  intro d
  rw [promoted_flat,List.mem_append,laneBook_flat]
  rcases dart_cases lanes d with (⟨x,rfl⟩|⟨e,i,H⟩)
  · exact Or.inl (List.mem_map.mpr ⟨x,hV x,rfl⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨e,hE e,List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_cons.mpr (H.imp_right fun h => List.mem_singleton.mpr h)⟩⟩)

private theorem pairedDarts_oneEdge (e : E) :
    pairedDarts (List.ofFn fun i : Fin (lanes e+1) => segmentPair lanes ⟨e,i⟩) =
      (List.finRange (lanes e+1)).flatMap (fun i => [forward lanes e i,backward lanes e i]) := by
  unfold pairedDarts
  rw [List.finRange]
  have H := List.map_ofFn (f:=(id : Fin (lanes e+1)→Fin (lanes e+1)))
    (g:=fun i => segmentPair lanes ⟨e,i⟩)
  simp only [Function.comp_def,id_eq] at H
  rw [← H,List.flatMap_map]
  rfl

theorem pairedDarts_pairs (es : List E) :
    pairedDarts (pairs lanes es) =
      es.flatMap (fun e => (List.finRange (lanes e+1)).flatMap (fun i => [forward lanes e i,backward lanes e i])) := by
  induction es with
  | nil => rfl
  | cons e rs ih =>
    simp only [pairs,List.flatMap_cons] at *
    rw [show ∀ xs ys, pairedDarts (xs++ys)=pairedDarts xs++pairedDarts ys from
      fun _ _ => List.flatMap_append,ih,pairedDarts_oneEdge]

private theorem pairDart_id {e f : E} {i : Fin (lanes e+1)} {j : Fin (lanes f+1)} {x : Dart lanes}
    (hi : x∈[forward lanes e i,backward lanes e i])
    (hj : x∈[forward lanes f j,backward lanes f j]) :
    e=f ∧ i.val=j.val := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi hj
  have H (b c : Bool) (h : ((⟨e,i⟩,b) : Dart lanes)=(⟨f,j⟩,c)) : e=f ∧ i.val=j.val :=
    ⟨congrArg (fun d : Dart lanes => d.1.1) h,congrArg (fun d : Dart lanes => d.1.2.val) h⟩
  rcases hi with (h|h) <;> rcases hj with (h'|h') <;> exact H _ _ (h.symm.trans h')

theorem pairs_nodup {es : List E} (hN : es.Nodup) : (pairedDarts (pairs lanes es)).Nodup := by
  rw [pairedDarts_pairs,List.nodup_flatMap]
  refine ⟨fun e _ => ?_,hN.imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp [forward,backward],(List.nodup_finRange _).imp ?_⟩
    intro i j h x hi hj
    exact h (Fin.ext (pairDart_id lanes hi hj).2)
  · intro e f hef x he hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hf
    exact hef (pairDart_id lanes hi hj).1

theorem pairs_complete {es : List E} (hE : ∀ e : E, e∈es) :
    ∀ d : Dart lanes, d∈pairedDarts (pairs lanes es) := by
  intro d
  rw [pairedDarts_pairs]
  rcases d with ⟨⟨e,i⟩,(_|_)⟩
  · exact List.mem_flatMap.mpr ⟨e,hE e,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self⟩⟩
  · exact List.mem_flatMap.mpr ⟨e,hE e,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp [backward]⟩⟩

theorem segmentPair_mem {es : List E} (hE : ∀ e : E, e∈es) (p : Piece lanes) :
    segmentPair lanes p ∈ pairs lanes es :=
  List.mem_flatMap.mpr ⟨p.1,hE p.1,List.mem_ofFn.mpr ⟨p.2,rfl⟩⟩

theorem pairs_admissible {vs : FaceBook (OldDart E)} {es : List E}
    (hV : ∀ a : OldDart E, a∈vs.flatten) (hE : ∀ e : E, e∈es) :
    admissiblePairs (promoted lanes vs es).flatten (pairs lanes es) := by
  intro p hp
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact ⟨promoted_complete lanes hV hE _,promoted_complete lanes hV hE _,
    fun h => Bool.noConfusion (show false=true from congrArg Prod.snd h)⟩

variable [DecidableEq E]

theorem mate_pairs (es : List E) (hN : es.Nodup) (hE : ∀ e : E, e∈es) (d : Dart lanes) :
    treeMate (pairs lanes es) d=flip lanes d := by
  rcases d with ⟨p,(_|_)⟩
  · exact treeMate_left_of_mem (pairs_nodup lanes hN) (segmentPair_mem lanes hE p)
  · exact treeMate_right_of_mem (pairs_nodup lanes hN) (segmentPair_mem lanes hE p)

omit [DecidableEq E] in
theorem promoted_spliced_perm (vs fs : FaceBook (OldDart E)) (es : List E)
    (hVN : vs.flatten.Nodup) (hFN : fs.flatten.Nodup) (hEN : es.Nodup)
    (hV : ∀ a : OldDart E, a∈vs.flatten) (hF : ∀ a : OldDart E, a∈fs.flatten)
    (hE : ∀ e : E, e∈es) :
    (promoted lanes vs es).flatten.Perm (spliced lanes fs).flatten :=
  nodup_perm_same_members _ _ (promoted_nodup lanes hVN hEN) (spliced_nodup lanes hFN)
    (fun d => ⟨fun _ => spliced_complete lanes hF d,fun _ => promoted_complete lanes hV hE d⟩)

/-- Exact assembled cyclic incidence and Euler after an arbitrary finite
number of ordered crossing lanes on each native edge. Each face book
has its original faces; both sides use the same physical lane order,
read with opposite traversal, with no geometric assumptions. -/
theorem splice_preserves_rotation (vs fs : FaceBook (OldDart E)) (es : List E)
    (oldNext : OldDart E→OldDart E)
    (hVN : vs.flatten.Nodup) (hFN : fs.flatten.Nodup) (hEN : es.Nodup)
    (hV : ∀ a : OldDart E, a∈vs.flatten) (hF : ∀ a : OldDart E, a∈fs.flatten)
    (hE : ∀ e : E, e∈es)
    (hVTurn : ∀ a b, (a,b)∈faceArcs vs → b=oldNext a)
    (hFTurn : ∀ a b, (a,b)∈faceArcs fs → b=oldNext (oldFlip a))
    (hEuler : fs.length+vs.length=(oldPairs es).length+2) :
    (weave (pairs lanes es) (faceArcs (promoted lanes vs es))).Perm (faceArcs (spliced lanes fs)) ∧
      (spliced lanes fs).length+(promoted lanes vs es).length=(pairs lanes es).length+2 := by
  refine ⟨?_,euler_after_slots lanes vs fs es hEuler⟩
  apply RoomRotation.rotation_book_of_oriented_cells _ _ _ (vertexNext lanes oldNext)
    (promoted_nodup lanes hVN hEN) (pairs_nodup lanes hEN) (pairs_admissible lanes hV hE)
    (promoted_spliced_perm lanes vs fs es hVN hFN hEN hV hF hE) (promoted_turn lanes oldNext vs es hVTurn)
  intro x y he
  rw [mate_pairs lanes es hEN hE,vertexNext,flip_twice]
  exact spliced_turn lanes oldNext fs hFTurn _ _ he

end
end Kuratowski.Rotation.LaneSubdivision

#print axioms Kuratowski.Rotation.LaneSubdivision.pads_backward
#print axioms Kuratowski.Rotation.LaneSubdivision.promoted_turn
#print axioms Kuratowski.Rotation.LaneSubdivision.spliced_turn
#print axioms Kuratowski.Rotation.LaneSubdivision.splice_preserves_rotation

