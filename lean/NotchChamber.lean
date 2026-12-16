import RootedNotchGeometry
import Kuratowski.RoomSeams

/-! Insert exactly one real anchor ribbon at a designated chamber side.
The protected tree is previously certified by its own rotation; new live
slots stay in that rooted order. -/
namespace Kuratowski.RootedNotch.ChamberInsert

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Rotation RoomSeams RootedNotch LabelContraction

variable {V E S A : Type} {G : Graph V E} (T : TreeData G)
variable {atStub : S → V} {root : V}
variable [Fintype V] [Fintype S]
variable (B : RootedBook T atStub root)

abbrev ChToken (T : TreeData G) (A S : Type) := A ⊕ (Unit ⊕ Token T (S:=S))

def old (x : A) : ChToken T A S := .inl x

def fresh (x : Token T (S:=S)) : ChToken T A S := .inr (.inr x)

def outsideAnchor : ChToken T A S := .inr (.inl ())

def insideAnchor : ChToken T A S := fresh T (rootPort T)

omit [Fintype V] [Fintype S] in
theorem old_inj : Function.Injective (old (S:=S) T (A:=A)) := fun _ _ h => Sum.inl.inj h

omit [Fintype V] [Fintype S] in
theorem fresh_inj : Function.Injective (fresh (S:=S) T (A:=A)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

def addAt (mark : A) (a : ChToken T A S) : List (ChToken T A S) :=
  if a=old T mark then [outsideAnchor T] else []

def splicedBoundary (mark : A) (tail : List A) : List (ChToken T A S) :=
  old T mark :: outsideAnchor T :: tail.map (old T)

omit [Fintype V] [Fintype S] in
theorem splice_existing_word (mark : A) (tail : List A) (h : mark∉tail) :
    RoomSplice.expandWord (addAt (S:=S) T mark) ((mark::tail).map (old T)) =
      splicedBoundary T mark tail := by
  have H (w : List A) (hw : mark∉w) :
      RoomSplice.expandWord (addAt (S:=S) T mark) (w.map (old T))=w.map (old T) := by
    induction w with
    | nil => rfl
    | cons x r IH =>
      have hn : x≠mark := fun he => hw (he ▸ List.mem_cons_self)
      have hd : old T (S:=S) x≠old T mark := fun he => hn (old_inj T he)
      have hr : mark∉r := fun hm => hw (List.mem_cons_of_mem _ hm)
      change (old T x :: addAt T mark (old T x)) ++ RoomSplice.expandWord _ (r.map (old T))=_
      rw [IH hr,addAt,ite_eq_right hd]
      rfl
  change (old T mark :: addAt T mark (old T mark)) ++ RoomSplice.expandWord _ (tail.map (old T))=_
  rw [H tail h,addAt,ite_eq_left rfl]
  rfl

def interior : FaceBook (ChToken T A S) := (initial T atStub root).map (List.map (fresh T))

def tagPair {X Y : Type} (f : X→Y) (p : X×X) : Y×Y := (f p.1,f p.2)

private theorem weave_tag {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X→Y) (hf : Function.Injective f) (ps as : List (X×X)) :
    weave (ps.map (tagPair f)) (as.map (tagPair f)) = (weave ps as).map (tagPair f) := by
  induction ps generalizing as with
  | nil => rfl
  | cons p ps IH =>
    obtain ⟨a,b⟩ := p
    have H (x : X) : swapDart (f a) (f b) (f x)=f (swapDart a b x) := by
      by_cases ha : x=a
      · simp [ha]
      · by_cases hb : x=b
        · simp [hb]
        · have ha' : f x≠f a := fun h => ha (hf h)
          have hb' : f x≠f b := fun h => hb (hf h)
          simp [swapDart,ha,hb,ha',hb']
    change weave (ps.map (tagPair f))
      ((as.map (tagPair f)).map (mapSource (swapDart (f a) (f b)))) =
      (weave ps (as.map (mapSource (swapDart a b)))).map (tagPair f)
    rw [← IH]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact Prod.ext (H p.1) rfl

private theorem flatten_tag {X Y : Type} (f : X→Y) (fs : FaceBook X) :
    (fs.map (List.map f)).flatten = fs.flatten.map f := by
  induction fs with
  | nil => rfl
  | cons w rs IH => simp only [List.map_cons,List.flatten_cons,List.map_append,IH]

def internalBands : List (ChToken T A S × ChToken T A S) :=
  (bands T (S:=S)).map (tagPair (fresh T))

def anchorPair : ChToken T A S × ChToken T A S := (outsideAnchor T,insideAnchor T)

def insertedBands : List (ChToken T A S × ChToken T A S) := internalBands T ++ [anchorPair T]

def notchWord (mark : A) (tail : List A) : List (ChToken T A S) :=
  outsideAnchor T :: (B.tail.map (fresh T) ++ insideAnchor T :: (tail.map (old T) ++ [old T mark]))

omit [Fintype V] [Fintype S] in
private theorem pairedBands :
    pairedDarts (internalBands T (A:=A) (S:=S)) =
      (pairedDarts (bands T (S:=S))).map (fresh T) := by
  simp [internalBands,pairedDarts,List.flatMap_map,List.map_flatMap,tagPair]

omit [Fintype V] [Fintype S] in
private theorem inner_anchor_not_tree : insideAnchor T (A:=A) (S:=S) ∉ pairedDarts (internalBands T) := by
  rw [pairedBands]
  intro hm
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
  have h := fresh_inj T he
  exact RootedBook.liveToken_not_band T (.inr ()) (h ▸ hd)

omit [Fintype V] [Fintype S] in
private theorem outer_not_tree : outsideAnchor T (A:=A) (S:=S) ∉ pairedDarts (internalBands T) := by
  rw [pairedBands]
  intro hm
  obtain ⟨a,_,h⟩ := List.mem_map.mp hm
  cases h

omit [Fintype V] [Fintype S] in
private theorem inserted_nodup : (pairedDarts (insertedBands T (A:=A) (S:=S))).Nodup := by
  unfold insertedBands
  rw [show ∀ x y, pairedDarts (x++y)=pairedDarts x++pairedDarts y from fun _ _ => List.flatMap_append]
  change ((pairedDarts (internalBands T)) ++ [outsideAnchor T,insideAnchor T]).Nodup
  have hD : (pairedDarts (internalBands T (A:=A) (S:=S))).Nodup := by
    rw [pairedBands]
    exact (bands_nodup T).map (fresh_inj T)
  refine List.nodup_append.mpr ⟨hD,by simp [outsideAnchor,insideAnchor,fresh],?_⟩
  intro x hx y hy hxy
  subst y
  rcases List.mem_cons.mp hy with rfl|h
  · exact outer_not_tree T hx
  · have H := List.mem_singleton.mp h
    exact inner_anchor_not_tree T (H ▸ hx)

private theorem eligible_interior : admissiblePairs (interior (A:=A) T (atStub:=atStub) (root:=root)).flatten
    (internalBands T (S:=S)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁,h₂,hn⟩ := bands_admissible T atStub root q hq
  unfold interior
  rw [flatten_tag]
  exact ⟨List.mem_map.mpr ⟨q.1,h₁,rfl⟩,List.mem_map.mpr ⟨q.2,h₂,rfl⟩,
    fun h => hn (fresh_inj T h)⟩

private theorem eligible_combined (mark : A) (tail : List A) :
    admissiblePairs (splicedBoundary T (S:=S) mark tail ++
      (interior (A:=A) T (atStub:=atStub) (root:=root)).flatten) (insertedBands T) := by
  intro p hp
  rcases List.mem_append.mp hp with hi|hr
  · obtain ⟨h₁,h₂,hn⟩ := eligible_interior T (atStub:=atStub) (root:=root) p hi
    exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂,hn⟩
  · have h := List.mem_singleton.mp hr
    subst p
    refine ⟨List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),List.mem_append_right _ ?_,?_⟩
    · unfold interior
      rw [flatten_tag]
      exact List.mem_map.mpr ⟨rootPort T,all_token T atStub root _,rfl⟩
    · simp [anchorPair,outsideAnchor,insideAnchor,fresh]

def anchor_join (mark : A) (tail : List A) :
    VertexJoin (outsideAnchor T) (insideAnchor T)
      [splicedBoundary T (S:=S) mark tail,B.boundary.map (fresh T)] [notchWord T B mark tail] where
  first :=
    { beforeA := [old T mark], afterA := tail.map (old T), rest := [B.boundary.map (fresh T)]
      extracted := List.Perm.refl _ }
  second :=
    { beforeA := [], afterA := B.tail.map (fresh T), rest := []
      extracted := List.Perm.refl _ }
  merged := by simp [notchWord,Front.tail]

private theorem join_input_nodup (mark : A) (tail : List A) (hN : (mark::tail).Nodup) :
    ([splicedBoundary T (S:=S) mark tail,B.boundary.map (fresh T)] : FaceBook _).flatten.Nodup := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,splicedBoundary]
  obtain ⟨hm,ht⟩ := List.nodup_cons.mp hN
  have hnew := B.nodup.map (fresh_inj (A:=A) T)
  apply List.nodup_append.mpr
  refine ⟨?_,hnew,?_⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,ht.map (old_inj T)⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h|h
      · cases h
      · obtain ⟨a,hm',he⟩ := List.mem_map.mp h
        exact hm (old_inj T he ▸ hm')
    · intro h
      obtain ⟨a,_,he⟩ := List.mem_map.mp h
      cases he
  · intro x hx y hy hxy
    subst y
    obtain ⟨q,_,h⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hx with rfl|hx
    · cases h
    rcases List.mem_cons.mp hx with rfl|hx
    · cases h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    cases h

theorem chamber_face (mark : A) (tail : List A) (hN : (mark::tail).Nodup) :
    (weave (insertedBands T (S:=S) (A:=A)) (cycleArcs (splicedBoundary T mark tail) ++
      faceArcs (interior (atStub:=atStub) (root:=root) T))).Perm (faceArcs [notchWord T B mark tail]) := by
  let ps := internalBands T (A:=A) (S:=S)
  let fs := interior (A:=A) T (atStub:=atStub) (root:=root)
  let ow := splicedBoundary T (S:=S) mark tail
  let nw := B.boundary.map (fresh T (A:=A))
  have hv : (weave ps (faceArcs fs)).Perm (cycleArcs nw) := by
    have hc : cycleArcs nw = (cycleArcs B.boundary).map (tagPair (fresh T (A:=A))) := by
      have hm := LaneSubdivision.faceArcs_map (fresh T (S:=S) (A:=A)) [B.boundary]
      change (faceArcs ([B.boundary].map (List.map (fresh T)))) =
        ((faceArcs [B.boundary]).map (tagPair (fresh T (A:=A)))) at hm
      simpa [nw,faceArcs] using hm
    unfold ps internalBands fs interior
    rw [LaneSubdivision.faceArcs_map,hc]
    change (weave ((bands T).map (tagPair (fresh T)))
      ((faceArcs (initial T atStub root)).map (tagPair (fresh T)))).Perm _
    rw [weave_tag (fresh T) (fresh_inj T)]
    exact B.arc_perm.map _
  have ho : weave ps (cycleArcs ow) = cycleArcs ow := by
    apply weave_fixes
    intro q hq hf
    have hs := (mem_cycleArcs hq).1
    unfold ps at hf
    rw [pairedBands] at hf
    obtain ⟨q,_,he⟩ := List.mem_map.mp hf
    rw [←he] at hs
    rcases List.mem_cons.mp hs with h|h
    · cases h
    rcases List.mem_cons.mp h with h|h
    · cases h
    obtain ⟨r,_,h⟩ := List.mem_map.mp h
    cases h
  change (weave (ps ++ [anchorPair T]) (cycleArcs ow ++ faceArcs fs)).Perm _
  rw [weave_append,weave_append_arcs,ho]
  have h₂ : (weave [anchorPair T] (faceArcs [ow,nw])).Perm (faceArcs [notchWord T B mark tail]) :=
    (anchor_join T B mark tail).arc_perm (join_input_nodup T B mark tail hN)
  exact (weave_preserves_perm [anchorPair T] (hv.append_left (cycleArcs ow))).trans
    (by simpa only [faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h₂)

def chamber (mark : A) (tail : List A) (hN : (mark::tail).Nodup) :
    Chamber (α:=ChToken T A S) where
  boundary := splicedBoundary T mark tail
  interior := interior (atStub:=atStub) (root:=root) T
  edges := insertedBands T
  faces := [notchWord T B mark tail]
  localDarts := inserted_nodup T
  eligible := eligible_combined T (atStub:=atStub) (root:=root) mark tail
  localBook := chamber_face T B mark tail hN
  disk_counts := by
    have h := B.span
    simp [interior,insertedBands,internalBands,h,Nat.add_comm]

theorem insertion_counts (mark : A) (tail : List A) (hN : (mark::tail).Nodup) :
    (chamber T B mark tail hN).faces.length=1 ∧
      (chamber T B mark tail hN).interior.length=(chamber T B mark tail hN).edges.length := by
  exact ⟨rfl,by simpa [chamber,interior,insertedBands,internalBands] using B.span⟩


abbrev RoomPort (A S : Type) := A ⊕ S

def visiblePort : ChToken T A S → Option (RoomPort A S)
  | .inl a => some (.inl a)
  | .inr (.inl _) => none
  | .inr (.inr t) => (readStub T t).map Sum.inr

def liveFace (mark : A) (tail : List A) : List (RoomPort A S) :=
  (notchWord T B mark tail).filterMap (visiblePort T)

omit [Fintype V] [Fintype S] in
private theorem fresh_decode (w : List (Token T (S:=S))) :
    (w.map (fresh T (A:=A))).filterMap (visiblePort T)=
      (exposed T w).map (fun s => (Sum.inr s : RoomPort A S)) := by
  unfold exposed
  rw [List.filterMap_map,List.map_filterMap]
  rfl

omit [Fintype V] [Fintype S] in
private theorem old_decode (w : List A) :
    (w.map (old T (S:=S))).filterMap (visiblePort T)=w.map (fun a => (Sum.inl a : RoomPort A S)) := by
  simp [List.filterMap_map,old,visiblePort]

/-- Erase inactive tree markers, the paired anchor darts and auxiliary
face bookkeeping. The still-live exits are one unshuffled initial block
of the chamber read starting at its chosen anchor sector. -/
theorem liveFace_exact (mark : A) (tail : List A) :
    liveFace T B mark tail =
      (B.endpointContour.leaves.map Sum.inr) ++ (tail.map Sum.inl) ++ [Sum.inl mark] := by
  have hO : visiblePort T (outsideAnchor T)= (none : Option (RoomPort A S)) := rfl
  have hI : visiblePort T (insideAnchor T)= (none : Option (RoomPort A S)) := rfl
  have hL : [old T mark].filterMap (visiblePort T) = ([Sum.inl mark] : List (RoomPort A S)) := rfl
  unfold liveFace notchWord
  rw [List.filterMap_cons,hO,List.filterMap_append,fresh_decode,List.filterMap_cons,hI,
    List.filterMap_append,old_decode,hL]
  rw [RootedBook.endpointContour,RootedBook.listContour_leaves]
  have he : exposed T B.boundary = exposed T B.tail := rfl
  rw [he,List.append_assoc]

theorem chamber_face_port_order (mark : A) (tail : List A) {s t : S} (hs : s∈B.endpointContour.leaves)
    (ht : t∈B.endpointContour.leaves) :
    EndpointSlots.rank (liveFace T B mark tail) (.inr s) <
      EndpointSlots.rank (liveFace T B mark tail) (.inr t) ↔
      EndpointSlots.rank B.endpointContour.leaves s < EndpointSlots.rank B.endpointContour.leaves t := by
  have H (w : List S) (x : S) :
      EndpointSlots.rank (w.map (fun s => (Sum.inr s : RoomPort A S))) (.inr x) =
        EndpointSlots.rank w x := by
    induction w with
    | nil => rfl
    | cons a w IH =>
      by_cases h : a=x
      · subst a
        simp [EndpointSlots.rank]
      · change List.idxOf (Sum.inr x : RoomPort A S) (Sum.inr a :: w.map Sum.inr) = List.idxOf x (a::w)
        have hn : (Sum.inr a : RoomPort A S)≠.inr x := fun g => h (Sum.inr.inj g)
        rw [List.idxOf_cons_ne _ hn,List.idxOf_cons_ne _ h]
        exact congrArg Nat.succ IH
  rw [liveFace_exact]
  let w := B.endpointContour.leaves
  have hs' : (.inr s : RoomPort A S)∈w.map Sum.inr := List.mem_map.mpr ⟨s,hs,rfl⟩
  have ht' : (.inr t : RoomPort A S)∈w.map Sum.inr := List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [List.append_assoc,EndpointSlots.rank_append_left _ _ _ hs',
    EndpointSlots.rank_append_left _ _ _ ht',H,H]

def localStubGraph : Graph (V ⊕ RootedBook.Live (S:=S)) (T.edges ⊕ RootedBook.Live (S:=S)) :=
  ⟨fun e => match e with
    | .inl e => (.inl (G.ends e.val).1,.inl (G.ends e.val).2)
    | .inr p => (.inl (RootedBook.liveOwner atStub root p),.inr p)⟩

omit [Fintype V] [Fintype S] in
theorem stub_leaf_unique_incidence (p : RootedBook.Live (S:=S)) (e : T.edges ⊕ RootedBook.Live (S:=S)) :
    (localStubGraph T (atStub:=atStub) (root:=root)).Incident e (.inr p) ↔ e=.inr p := by
  rcases e with e|q
  · simp [localStubGraph,Graph.Incident]
  · simp [localStubGraph,Graph.Incident]

omit [Fintype V] in
theorem stub_leaf_degree (p : RootedBook.Live (S:=S)) :
    (localStubGraph T (atStub:=atStub) (root:=root)).degreeOn Finset.univ (.inr p)=1 := by
  let G' := localStubGraph T (atStub:=atStub) (root:=root)
  have he : (Finset.univ.filter (fun e => G'.Incident e (.inr p)))=({Sum.inr p} : Finset _) := by
    ext e
    simp [G',stub_leaf_unique_incidence]
  unfold Graph.degreeOn
  have H (d d' : DecidablePred (fun e => G'.Incident e (.inr p))) :
      @Finset.filter _ (fun e => G'.Incident e (.inr p)) d Finset.univ =
        @Finset.filter _ (fun e => G'.Incident e (.inr p)) d' Finset.univ := by rw [Subsingleton.elim d d']
  calc
    _ = (Finset.univ.filter (fun e => G'.Incident e (.inr p))).card := congrArg Finset.card (H _ _)
    _ = 1 := by rw [he,Finset.card_singleton]




end
end Kuratowski.RootedNotch.ChamberInsert

