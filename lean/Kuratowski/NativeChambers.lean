import Kuratowski.NativeLaneRotation

/-! Native attachment of chamber wires. Attachments are labelled by
the boundary sector just traversed; at the incident vertex the same
list goes immediately after the reversed dart. -/
namespace Kuratowski.Rotation.NativeChambers
open LaneSubdivision NativeLanes RoomSplice RoomSeams
noncomputable section

variable {V E B H : Type} [Fintype V] [Fintype E] [Fintype B] [Fintype H]

abbrev FullDart (E : Type) [Fintype E] := Rotation.Dart (Finset.univ : Finset E)

def extendGraph (G : Graph V E) (C : Graph (V⊕B) H) : Graph (V⊕B) (E⊕H) :=
  ⟨Sum.elim (fun e => (Sum.inl (G.ends e).1,Sum.inl (G.ends e).2)) C.ends⟩

def oldInto (d : FullDart E) : FullDart (E⊕H) :=
  (⟨Sum.inl d.1.val,Finset.mem_univ _⟩,d.2)

def roomInto (d : FullDart H) : FullDart (E⊕H) :=
  (⟨Sum.inr d.1.val,Finset.mem_univ _⟩,d.2)

theorem oldInto_inj : Function.Injective (oldInto (E:=E) (H:=H)) := by
  intro a b h
  exact Prod.ext (Subtype.ext (Sum.inl.inj (congrArg (fun q : FullDart (E⊕H) => q.1.val) h)))
    (congrArg (fun q : FullDart (E⊕H) => q.2) h)

theorem roomInto_inj : Function.Injective (roomInto (E:=E) (H:=H)) := by
  intro a b h
  exact Prod.ext (Subtype.ext (Sum.inr.inj (congrArg (fun q : FullDart (E⊕H) => q.1.val) h)))
    (congrArg (fun q : FullDart (E⊕H) => q.2) h)

theorem old_not_room (a : FullDart E) (r : FullDart H) : oldInto a ≠ roomInto r := by
  intro h
  have H := congrArg (fun q : FullDart (E⊕H) => q.1.val) h
  cases H

theorem dart_cases (x : FullDart (E⊕H)) :
    (∃ o : FullDart E, x=oldInto o) ∨ ∃ r : FullDart H, x=roomInto r := by
  rcases x with ⟨⟨e|r,h⟩,b⟩
  · exact Or.inl ⟨(⟨e,Finset.mem_univ _⟩,b),rfl⟩
  · exact Or.inr ⟨(⟨r,Finset.mem_univ _⟩,b),rfl⟩

omit [Fintype V] [Fintype B] in
@[simp] theorem owner_old (G : Graph V E) (C : Graph (V⊕B) H) (o : FullDart E) :
    dartVertex (extendGraph G C) (oldInto o)=Sum.inl (dartVertex G o) := by
  rcases o with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype V] [Fintype B] in
@[simp] theorem owner_room (G : Graph V E) (C : Graph (V⊕B) H) (r : FullDart H) :
    dartVertex (extendGraph G C) (roomInto r)=dartVertex C r := rfl

def flipOld (d : FullDart E) : FullDart E := (d.1,!d.2)

@[simp] theorem flipOld_twice (d : FullDart E) : flipOld (flipOld d)=d := by
  rcases d with ⟨e,(_|_)⟩ <;> rfl

section Inputs
variable {G : Graph V E} (D : Rotation.DartRotation G Finset.univ)
variable (C : Graph (V⊕B) H)

structure Sections where
  sector : FullDart E→List (FullDart H)
  inner : B→List (FullDart H)
  sectors_unique : ∀ v, ((D.word v).flatMap (sector ∘ flipOld)).Nodup
  inner_unique : ∀ b, (inner b).Nodup
  inner_nonempty : ∀ b, inner b≠[]
  incident_on_seam : ∀ v r, r∈(D.word v).flatMap (sector ∘ flipOld) ↔ dartVertex C r=Sum.inl v
  incident_inside : ∀ b r, r∈inner b ↔ dartVertex C r=Sum.inr b

namespace Sections
variable {D C} (S : Sections D C)

def add (a : FullDart (E⊕H)) : List (FullDart (E⊕H)) :=
  match a.1.val with
  | .inl e => (S.sector (⟨e,Finset.mem_univ _⟩,a.2)).map roomInto
  | .inr _ => []

omit [Fintype V] [Fintype B] in
@[simp] theorem add_old (o : FullDart E) : S.add (oldInto o)=(S.sector o).map roomInto := rfl
omit [Fintype V] [Fintype B] in
@[simp] theorem add_room (r : FullDart H) : S.add (roomInto r)=[] := rfl

def seamWord (v : V) : List (FullDart (E⊕H)) :=
  (D.word v).flatMap (fun d => oldInto d :: (S.sector (flipOld d)).map roomInto)

def innerWord (b : B) : List (FullDart (E⊕H)) := (S.inner b).map roomInto

def fullWord (v : V⊕B) : List (FullDart (E⊕H)) :=
  Sum.elim S.seamWord S.innerWord v

omit [Fintype V] [Fintype B] in
private theorem mem_seam_old {o : FullDart E} {v : V} :
    oldInto o∈S.seamWord v ↔ o∈D.word v := by
  constructor
  · intro hm
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp h with (h|h)
    · exact (oldInto_inj h).symm ▸ hd
    · obtain ⟨r,hr,hEq⟩ := List.mem_map.mp h
      exact (old_not_room _ _ hEq.symm).elim
  · intro h
    exact List.mem_flatMap.mpr ⟨o,h,List.mem_cons_self⟩

omit [Fintype V] [Fintype B] in
private theorem mem_seam_room {r : FullDart H} {v : V} :
    roomInto r∈S.seamWord v ↔ r∈(D.word v).flatMap (S.sector ∘ flipOld) := by
  constructor
  · intro hm
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp h with (h|h)
    · exact (old_not_room _ _ h.symm).elim
    · obtain ⟨p,hp,hEq⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨d,hd,(roomInto_inj hEq) ▸ hp⟩
  · intro h
    obtain ⟨d,hd,hr⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨d,hd,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩

omit [Fintype V] [Fintype B] in
theorem fullWord_incidence (v : V⊕B) (d : FullDart (E⊕H)) :
    d∈S.fullWord v ↔ dartVertex (extendGraph G C) d=v := by
  rcases dart_cases d with (⟨o,rfl⟩|⟨r,rfl⟩)
  · rw [owner_old]
    cases v with
    | inl v =>
      change oldInto o∈S.seamWord v ↔ Sum.inl (dartVertex G o)=(Sum.inl v : V⊕B)
      rw [mem_seam_old,D.contents]
      simp
    | inr b =>
      change oldInto o∈S.innerWord b ↔ Sum.inl (dartVertex G o)=(Sum.inr b : V⊕B)
      constructor
      · intro h
        obtain ⟨r,_,hEq⟩ := List.mem_map.mp h
        exact (old_not_room _ _ hEq.symm).elim
      · intro h; cases h
  · rw [owner_room]
    cases v with
    | inl v => exact (mem_seam_room S).trans (S.incident_on_seam _ _)
    | inr b =>
      exact (show roomInto r∈S.innerWord b ↔ r∈S.inner b from
        ⟨fun h => by obtain ⟨q,hq,hEq⟩ := List.mem_map.mp h; exact (roomInto_inj hEq) ▸ hq,
          fun h => List.mem_map.mpr ⟨r,h,rfl⟩⟩).trans (S.incident_inside _ _)

omit [Fintype V] [Fintype B] in
private theorem add_seam_nd (w : List (FullDart E)) (hW : w.Nodup)
    (hS : (w.flatMap (S.sector ∘ flipOld)).Nodup) :
    (w.flatMap (fun d => oldInto (H:=H) d :: (S.sector (flipOld d)).map roomInto)).Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hW⟩ := List.nodup_cons.mp hW
    simp only [List.flatMap_cons] at hS ⊢
    obtain ⟨hA,hS,hX⟩ := List.nodup_append.mp hS
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,hA.map roomInto_inj⟩,ih hW hS,?_⟩
    · intro h
      obtain ⟨r,hr,he⟩ := List.mem_map.mp h
      exact old_not_room _ _ he.symm
    · intro x hx y hy he
      subst y
      obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
      rcases List.mem_cons.mp hx with (rfl|hx) <;> rcases List.mem_cons.mp hy with (h|h)
      · exact ha ((oldInto_inj h) ▸ hb)
      · obtain ⟨r,_,he⟩ := List.mem_map.mp h
        exact old_not_room _ _ he.symm
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hx
        exact old_not_room _ _ (h.symm.trans he.symm)
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
        obtain ⟨q,hq,hEq⟩ := List.mem_map.mp h
        exact hX r hr q (List.mem_flatMap.mpr ⟨b,hb,hq⟩) (roomInto_inj hEq).symm

omit [Fintype V] [Fintype B] in
theorem fullWord_nd (v : V⊕B) : (S.fullWord v).Nodup := by
  cases v with
  | inl v => exact add_seam_nd S _ (D.nodup v) (S.sectors_unique v)
  | inr b => exact (S.inner_unique b).map roomInto_inj

omit [Fintype V] [Fintype B] in
theorem fullWord_ne (v : V⊕B) : S.fullWord v≠[] := by
  cases v with
  | inl v =>
    cases hW : D.word v with
    | nil => exact (D.nonempty v hW).elim
    | cons a ds =>
      change (D.word v).flatMap _ ≠ []
      rw [hW,List.flatMap_cons,List.cons_append]
      exact List.cons_ne_nil _ _
  | inr b =>
    change (S.inner b).map roomInto≠[]
    simpa using S.inner_nonempty b

/-- All chambers can now be regarded as added native edges and vertices.
The only new incidence assumptions are finite occurrence/ownership data
for new darts, not a planarity condition. -/
def rotation : Rotation.DartRotation (extendGraph G C) Finset.univ where
  word := S.fullWord
  nodup := S.fullWord_nd
  nonempty := S.fullWord_ne
  contents := S.fullWord_incidence

def leftEdge (e : (Finset.univ : Finset E)) : (Finset.univ : Finset (E⊕H)) :=
  ⟨Sum.inl e.val,Finset.mem_univ _⟩

def rightEdge (e : (Finset.univ : Finset H)) : (Finset.univ : Finset (E⊕H)) :=
  ⟨Sum.inr e.val,Finset.mem_univ _⟩

def baseRibbons (es : List (Finset.univ : Finset E)) : List (FullDart (E⊕H)×FullDart (E⊕H)) :=
  ribbons (es.map leftEdge)

def roomRibbons (hs : List (Finset.univ : Finset H)) : List (FullDart (E⊕H)×FullDart (E⊕H)) :=
  ribbons (hs.map rightEdge)

theorem leftEdge_inj : Function.Injective (leftEdge (E:=E) (H:=H)) :=
  fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))

theorem rightEdge_inj : Function.Injective (rightEdge (E:=E) (H:=H)) :=
  fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))

variable [DecidableEq E] [DecidableEq H]

omit [DecidableEq E] [DecidableEq H] in
theorem paired_base_old (es : List (Finset.univ : Finset E)) (r : FullDart H) :
    roomInto r∉pairedDarts (baseRibbons es) := by
  intro hm
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  rcases List.mem_cons.mp h with (h|h)
  · exact old_not_room (q,false) _ h.symm
  · exact old_not_room (q,true) _ (List.mem_singleton.mp h).symm

theorem mate_base (es : List (Finset.univ : Finset E)) (hN : es.Nodup) (hE : ∀ e,e∈es)
    (o : FullDart E) :
    treeMate (baseRibbons (H:=H) es) (oldInto o)=oldInto (flipOld o) := by
  have hD := Rotation.DartRotation.ribbons_nodup_darts (es.map (leftEdge (H:=H))) (hN.map leftEdge_inj)
  have he : dartPair (leftEdge (H:=H) o.1)∈baseRibbons (H:=H) es :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hE o.1,rfl⟩,rfl⟩
  rcases o with ⟨e,(_|_)⟩
  · exact treeMate_left_of_mem hD he
  · exact treeMate_right_of_mem hD he

def oldLift (W : FaceBook (FullDart E)) : FaceBook (FullDart (E⊕H)) :=
  W.map (List.map oldInto)

def innerBook : FaceBook (FullDart (E⊕H)) :=
  (Finset.univ.toList : List B).map S.innerWord

def baseExpanded (es : List (Finset.univ : Finset E)) :
    FaceBook (FullDart (E⊕H)) :=
  expandBook (S.add ∘ treeMate (baseRibbons es)) (oldLift D.initial)

omit [Fintype V] [Fintype B] in
theorem expand_one (es : List (Finset.univ : Finset E)) (hN : es.Nodup) (hE : ∀ e,e∈es) (v : V) :
    expandWord (S.add ∘ treeMate (baseRibbons es)) ((D.word v).map oldInto)=S.seamWord v := by
  simp only [expandWord,List.flatMap_map,Function.comp_def,mate_base es hN hE,add_old,seamWord]

omit [Fintype B] in
theorem baseExpanded_words (es : List (Finset.univ : Finset E)) (hN : es.Nodup) (hE : ∀ e,e∈es) :
    S.baseExpanded es=(Finset.univ.toList : List V).map S.seamWord := by
  simp only [baseExpanded,expandBook,oldLift,Rotation.DartRotation.initial,List.map_map]
  apply List.map_congr_left
  intro v _
  exact S.expand_one es hN hE v

theorem full_initial (es : List (Finset.univ : Finset E)) (hN : es.Nodup) (hE : ∀ e,e∈es) :
    S.rotation.initial.Perm (S.baseExpanded es ++ S.innerBook) := by
  let L : List (V⊕B) := Finset.univ.toList.map Sum.inl ++ Finset.univ.toList.map Sum.inr
  have hL : L.Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective,?_⟩
    intro x hx y hy h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    cases h
  have hBase : (Finset.univ.toList : List (V⊕B)).Perm L := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hL).mpr
    intro s
    constructor
    · intro _
      cases s <;> simp [L]
    · intro _; exact Finset.mem_toList.mpr (Finset.mem_univ _)
  rw [S.baseExpanded_words es hN hE]
  simpa only [Rotation.DartRotation.initial,rotation,L,List.map_append,List.map_map,
    Function.comp_def,fullWord,Sum.elim_inl,Sum.elim_inr,innerBook] using hBase.map S.fullWord

private theorem lifted_book (es : List (Finset.univ : Finset E)) (hN : es.Nodup) (hE : ∀ e,e∈es)
    (F : FaceBook (FullDart E))
    (hBase : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F)) :
    (weave (baseRibbons (H:=H) es) (faceArcs (oldLift (H:=H) D.initial))).Perm
      (faceArcs (oldLift F)) := by
  let f := oldInto (E:=E) (H:=H)
  have oldMate (d : FullDart E) : treeMate (ribbons es) d=flipOld d := by
    have H₁ := Rotation.DartRotation.ribbons_nodup_darts es hN
    have he : dartPair d.1∈ribbons es := List.mem_map.mpr ⟨_,hE d.1,rfl⟩
    rcases d with ⟨e,(_|_)⟩
    · exact treeMate_left_of_mem H₁ he
    · exact treeMate_right_of_mem H₁ he
  rw [weave_is_treeMate] at hBase
  have hMapped := hBase.map (mapPair f)
  rw [List.map_map] at hMapped
  have HH : (mapSource (treeMate (baseRibbons (H:=H) es)) ∘ mapPair f) =
      (mapPair f ∘ mapSource (treeMate (ribbons es))) := by
    funext p
    exact Prod.ext ((mate_base es hN hE p.1).trans (congrArg f (oldMate p.1).symm)) rfl
  change (weave (baseRibbons (H:=H) es) (faceArcs (D.initial.map (List.map f)))).Perm
    (faceArcs (F.map (List.map f)))
  have mapArcs (W : FaceBook (FullDart E)) :
      faceArcs (W.map (List.map f)) = (faceArcs W).map (mapPair f) := LaneSubdivision.faceArcs_map f W
  rw [mapArcs,mapArcs,weave_is_treeMate,List.map_map,HH]
  exact hMapped

private theorem allWork_perm {α : Type} [DecidableEq α] (rooms : List (Chamber (α:=α))) :
    (allWork rooms).Perm ((rooms.map Chamber.boundary).flatten ++ (allInterior rooms).flatten) := by
  induction rooms with
  | nil => rfl
  | cons R rs ih =>
    have H := ih.append_left R.work
    change (R.work++allWork rs).Perm
      ((R.boundary++(rs.map Chamber.boundary).flatten) ++ (R.interior++allInterior rs).flatten)
    refine H.trans ?_
    simp only [Chamber.work,List.flatten_append,List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=R.interior.flatten) (l₂:=(rs.map Chamber.boundary).flatten)).append_right
        (allInterior rs).flatten).append_left R.boundary

omit [DecidableEq E] [DecidableEq H] in
theorem extended_ids_nodup (es : List (Finset.univ : Finset E)) (hs : List (Finset.univ : Finset H))
    (he : es.Nodup) (hh : hs.Nodup) : ((es.map leftEdge) ++ (hs.map rightEdge)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨he.map leftEdge_inj,hh.map rightEdge_inj,?_⟩
  intro x hx y hy he
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
  have h := congrArg Subtype.val he
  cases h

/-- Global native chamber incidence. The only room inputs are
the actual boundary and interior lists, the common room-edge IDs,
and the finite local chamber certificates. Re-encoding them as
native endpoint words introduces neither an extra geometric premise
nor a global cut ordering. -/
theorem native_glue_room_books (es : List (Finset.univ : Finset E)) (hs : List (Finset.univ : Finset H))
    (hEN : es.Nodup) (hHN : hs.Nodup) (hE : ∀ e,e∈es) (F : FaceBook (FullDart E))
    (hBase : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons es).length+2)
    (rooms : List (Chamber (α:=FullDart (E⊕H))))
    (hBound : rooms.map Chamber.boundary=expandBook S.add (oldLift F))
    (hInside : (allInterior rooms).Perm S.innerBook)
    (hEdges : (allEdges rooms).Perm (roomRibbons hs)) :
    let P := ribbons ((es.map leftEdge) ++ (hs.map rightEdge))
    let W := allFaces rooms
    (weave P (faceArcs S.rotation.initial)).Perm (faceArcs W) ∧
      W.length+S.rotation.initial.length=P.length+2 := by
  have hB := lifted_book (D:=D) (H:=H) es hEN hE F hBase
  let base := baseRibbons (H:=H) es
  let vs := oldLift (H:=H) D.initial
  let fs := oldLift (H:=H) F
  have hFresh : ∀ a y,y∈S.add a → y∉pairedDarts base := by
    intro a y h
    rcases dart_cases a with ⟨q,rfl⟩|⟨q,rfl⟩
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact paired_base_old es r
    · cases h
  have hFreshI : ∀ x∈(allInterior rooms).flatten, x∉pairedDarts base := by
    intro x h
    have h := hInside.flatten.mem_iff.mp h
    obtain ⟨w,hw,hX⟩ := List.mem_flatten.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hX
    exact paired_base_old es r
  have hOrig := (S.full_initial es hEN hE).trans (hInside.symm.append_left _)
  have hW := insert_inactive_sectors vs fs base S.add hFresh hB
  rw [weave_is_treeMate] at hW
  have hBD := same_darts_of_src_perm _ _ _ hW
  have hAll := hOrig.flatten.trans (by
    simp only [baseExpanded,List.flatten_append]
    exact hBD.append (List.Perm.refl _))
  have hUsed : S.rotation.initial.flatten.Perm (allWork rooms) :=
    hAll.trans ((hBound ▸ allWork_perm rooms).symm)
  have hN : (allWork rooms).Nodup := hUsed.nodup_iff.mp S.rotation.initial_nodup
  have hEuler' : fs.length+vs.length=base.length+2 := by
    simpa only [fs,vs,oldLift,base,baseRibbons,ribbons,List.length_map] using hEuler
  obtain ⟨hC,hC'⟩ := glue_room_books vs fs base S.add rooms hFresh hFreshI hBound hN hB hEuler'
  have hI := extended_ids_nodup (es:=es) (hs:=hs) hEN hHN
  have hR : (ribbons ((es.map leftEdge) ++ (hs.map rightEdge))).Perm (base++allEdges rooms) := by
    rw [Rotation.DartRotation.ribbons_append]
    exact hEdges.symm.append_left _
  have hRND := Rotation.DartRotation.ribbons_nodup_darts _ hI
  refine ⟨?_,?_⟩
  · rw [weave_disjoint_perm hR hRND]
    exact (weave_preserves_perm _ (hOrig.flatMap_right cycleArcs)).trans hC
  · rw [hR.length_eq,hOrig.length_eq]
    exact hC'

end Sections
end Inputs
end
end Kuratowski.Rotation.NativeChambers

#print axioms Kuratowski.Rotation.NativeChambers.Sections.rotation
#print axioms Kuratowski.Rotation.NativeChambers.Sections.full_initial
#print axioms Kuratowski.Rotation.NativeChambers.Sections.native_glue_room_books

