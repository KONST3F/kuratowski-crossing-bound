
import SignedRoom

/-! Functional dart ownership, not a local existential annotation:
a newly used crossing dart inherits its old sign from its unique physical
splice parent, and acquires its new sign from its actual active orientation
or the independently evaluated midpoint. -/
namespace Kuratowski.DartOwnership

open Rotation RoomBoundary RoomSplice DartSignRun ParabolaCut SignCutAssembly SignedRoom
variable {D S : Type} [DecidableEq D]
variable {H : ℝ}

def ClipTags (e : Clip D S) : List (D×Bool) :=
  match e with
  | .keep _ _ _ => []
  | .cut _ a b _ _ _ _ => [(a,true),(b,false)]

def allTags (es : List (Clip D S)) : List (D×Bool) :=
  es.flatMap ClipTags

omit [DecidableEq D] in
theorem clipTag_iff (e : Clip D S) (d : D) (b : Bool) :
    (d,b)∈ClipTags e ↔ e.newOriented d b := by
  cases e <;> simp [ClipTags,Clip.newOriented]

omit [DecidableEq D] in
theorem clipTags_sublist (e : Clip D S) :
    ((ClipTags e).map Prod.fst).Sublist e.raw.before := by
  cases e with
  | keep s a l => exact List.nil_sublist _
  | cut s a b l ls r rs =>
    have H : ([b] : List D).Sublist ((l::ls) ++ (b :: r :: rs)) :=
      ((List.nil_sublist (r::rs)).cons_cons b).trans (List.sublist_append_right _ _)
    exact H.cons_cons a

omit [DecidableEq D] in
theorem allTags_sublist (es : List (Clip D S)) :
    ((allTags es).map Prod.fst).Sublist (words (inputSigned es)).flatten := by
  induction es with
  | nil => exact List.Sublist.refl _
  | cons e rs ih =>
    simp only [allTags,inputSigned,words,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,
      Function.comp_def,Clip.oldSigned,List.flatten_cons] at *
    exact (clipTags_sublist e).append ih

omit [DecidableEq D] in
theorem allTags_reserve_has_output (p : Chord H) (physical : D → Segment Plane)
    (es : List (Clip D S)) (d : D) (b : Bool) (h : (d,b)∈allTags es) :
    ∃ f∈outputSigned p physical es, d∈f.2 ∧ f.1.2=b := by
  obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp h
  have H := (clipTag_iff e d b).mp hb
  cases e with
  | keep s r rs => exact False.elim H
  | cut s a c l ls r rs =>
    obtain (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) := H
    · exact ⟨((s,true),d::r::rs),List.mem_flatMap.mpr ⟨_,he,List.mem_cons_self⟩,
        List.mem_cons_self,rfl⟩
    · exact ⟨((s,false),d::l::ls),List.mem_flatMap.mpr ⟨_,he,List.mem_cons_of_mem _ List.mem_cons_self⟩,
        List.mem_cons_self,rfl⟩

/-- Assign the new bit globally from the finite proper physical orientation
tags where present, and by actual segment midpoint everywhere else. -/
noncomputable def newBit (p : Chord H) (physical : D→Segment Plane)
    (es : List (Clip D S)) (d : D) : Bool :=
  match (allTags es).find? (fun q => q.1 == d) with
  | some (_,flag) => flag
  | none => (physical d).midSign p.line

omit [DecidableEq D] in
theorem owner_unique_face {L : Type} (fs : List (L×List D))
    (hN : (words fs).flatten.Nodup) {f g : L×List D}
    (hf : f∈fs) (hg : g∈fs) (d : D) (ha : d∈f.2) (hb : d∈g.2) : f=g := by
  induction fs with
  | nil => cases hf
  | cons t ts ih =>
    have hn : (t.2 ++ (words ts).flatten).Nodup := hN
    have H := List.nodup_append.mp hn
    obtain (hF | hf) := List.mem_cons.mp hf <;> obtain (hG | hg) := List.mem_cons.mp hg
    · exact hF.trans hG.symm
    · subst f
      exact (H.2.2 d ha d (List.mem_flatten.mpr ⟨g.2,List.mem_map.mpr ⟨g,hg,rfl⟩,hb⟩) rfl).elim
    · subst g
      exact (H.2.2 d hb d (List.mem_flatten.mpr ⟨f.2,List.mem_map.mpr ⟨f,hf,rfl⟩,ha⟩) rfl).elim
    · exact ih H.2.1 hf hg

/-- After a single chord cut, there is one literal owner function on the
*entire* updated dart book, including every reserved dart now activated.
It is the pair of its old immutable owner and the computed new bit. -/
theorem full_signed_owner (p : Chord H) (physical : D→Segment Plane)
    (es : List (Clip D S)) (oldLabel : D→S)
    (hOld : Owner oldLabel (inputSigned es))
    (hN : (words (inputSigned es)).flatten.Nodup)
    (hG : ∀ e∈es, e.geometric p physical) :
    Owner (fun d => (oldLabel d,newBit p physical es d)) (outputSigned p physical es) := by
  intro s w hw d hd
  have H := successor_signed_owner p physical es oldLabel hOld hG (s,w) hw d hd
  apply Prod.ext H.1
  change newBit p physical es d = s.2
  unfold newBit
  cases he : (allTags es).find? (fun q => q.1 == d) with
  | none =>
    rcases H.2 with ⟨e,he',_,hPart⟩ | he'
    · have hTag : (d,s.2)∈allTags es :=
        List.mem_flatMap.mpr ⟨e,he',(clipTag_iff _ _ _).mpr hPart⟩
      have hN := List.find?_eq_none.mp he (d,s.2) hTag
      exact (hN (beq_self_eq_true d)).elim
    · exact he'
  | some pair =>
    have I := List.find?_eq_some_iff_append.mp he
    have hp : pair.1=d := by simpa using I.1
    obtain ⟨l,r,hL,_⟩ := I.2
    have hMem : (d,pair.2)∈allTags es := by
      rw [hL]
      apply List.mem_append_right
      exact List.mem_cons.mpr (Or.inl (Prod.ext hp.symm rfl))
    obtain ⟨f,hf,hfd,hB⟩ := allTags_reserve_has_output p physical es d pair.2 hMem
    have hN' : (words (outputSigned p physical es)).flatten.Nodup := by
      rw [erase_input] at hN
      rw [erase_output]
      exact (book_darts (es.map Clip.raw)).nodup hN
    have HF : f=(s,w) := owner_unique_face _ hN' hf hw d hfd hd
    exact hB.symm.trans (congrArg (fun q => q.1.2) HF)

def findParent (add : D→List D) (oldDarts : List D) (d : D) : D :=
  ((oldDarts.find? (fun a => (a::add a).contains d)).getD d)

omit [DecidableEq D] in
theorem parent_unique (add : D→List D) (oldDarts : List D)
    (hN : (expandWord add oldDarts).Nodup) {a b d : D}
    (ha : a∈oldDarts) (hb : b∈oldDarts)
    (hA : d∈a::add a) (hB : d∈b::add b) : a=b := by
  induction oldDarts with
  | nil => cases ha
  | cons z zs ih =>
    have h : ((z::add z) ++ expandWord add zs).Nodup := hN
    have N := List.nodup_append.mp h
    obtain (hF | ha) := List.mem_cons.mp ha <;> obtain (hG | hb) := List.mem_cons.mp hb
    · exact hF.trans hG.symm
    · subst a
      exact (N.2.2 _ hA _ ((mem_expandWord _ _ _).mpr ⟨b,hb,List.mem_cons.mp hB⟩) rfl).elim
    · subst b
      exact (N.2.2 _ hB _ ((mem_expandWord _ _ _).mpr ⟨a,ha,List.mem_cons.mp hA⟩) rfl).elim
    · exact ih N.2.1 ha hb

theorem findParent_eq (add : D→List D) (oldDarts : List D)
    (hN : (expandWord add oldDarts).Nodup) {a d : D}
    (ha : a∈oldDarts) (hd : d∈ a::add a) :
    findParent add oldDarts d=a := by
  unfold findParent
  cases h : oldDarts.find? (fun z => (z::add z).contains d) with
  | none =>
    exact ((List.find?_eq_none.mp h a ha) (List.contains_iff_mem.mpr hd)).elim
  | some b =>
    have HB := List.find?_eq_some_iff_append.mp h
    obtain ⟨p,q,hL,_⟩ := HB.2
    have hB : b∈oldDarts := by rw [hL]; exact List.mem_append_right _ List.mem_cons_self
    exact parent_unique add oldDarts hN hB ha (List.contains_iff_mem.mp HB.1) hd

omit [DecidableEq D] in
theorem expand_flatten (add : D→List D) (fs : List (S×List D)) :
    (words (signedExpand add fs)).flatten = expandWord add (words fs).flatten := by
  rw [signedExpand_erase_keys]
  unfold expandBook expandWord
  induction words fs with
  | nil => rfl
  | cons w rs ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_append]
    rw [ih]

/-- Every new slot has its old owner computed via its unique original dart.
No input supplier is asked to assign an arbitrary extra owner to a placed
slot. The hypotheses constrain only the dart partition and old labels. -/
theorem splice_computed_owner
    (oldLabel : D→S) (add : D→List D) (faces : List (S×List D))
    (hOld : Owner oldLabel faces) (hN : (words (signedExpand add faces)).flatten.Nodup) :
    Owner (fun d => oldLabel (findParent add (words faces).flatten d))
      (signedExpand add faces) := by
  have hN' : (expandWord add (words faces).flatten).Nodup := by
    rwa [expand_flatten] at hN
  intro s w hw d hd
  obtain ⟨⟨t,old⟩,ho,e⟩ := List.mem_map.mp hw
  change (t,expandWord add old)=(s,w) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨a,hal,he⟩ := (mem_expandWord _ _ _).mp hd
  have ha : a∈(words faces).flatten := List.mem_flatten.mpr
    ⟨old,List.mem_map.mpr ⟨(t,old),ho,rfl⟩,hal⟩
  change oldLabel (findParent add (words faces).flatten d) = t
  rw [findParent_eq add _ hN' ha (List.mem_cons.mpr he)]
  exact hOld _ _ ho a hal

/-- Flatten the growing sign vectors to lists so successive chord cuts
have a uniform state type. Both original and newly computed bits survive. -/
def appendSigns (fs : List ((List Bool × Bool) × List D)) : List (List Bool × List D) :=
  fs.map fun f => (f.1.1 ++ [f.1.2],f.2)

omit [DecidableEq D] in
theorem appendSigns_owner (label : D→List Bool×Bool)
    (fs : List ((List Bool × Bool) × List D)) (ho : Owner label fs) :
    Owner (fun d => (label d).1++[(label d).2]) (appendSigns fs) := by
  intro w ds hd d hm
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hd
  obtain ⟨hew,hes⟩ := Prod.mk.inj he
  subst ds
  have hL := ho q.1 q.2 hq d hm
  exact (congrArg (fun v => v.1++[v.2]) hL).trans hew

omit [DecidableEq D] in
theorem appendSigns_words (fs : List ((List Bool×Bool)×List D)) :
    words (appendSigns fs)=words fs := by
  simp [words,appendSigns,List.map_map,Function.comp_def]

end Kuratowski.DartOwnership

#print axioms Kuratowski.DartOwnership.full_signed_owner
#print axioms Kuratowski.DartOwnership.splice_computed_owner
