import Kuratowski.StarFaceSurgery
import Kuratowski.NativeSimpleFaces

namespace Kuratowski.Rotation.FaceSimplicity
open scoped Classical
open StarFaceSurgery
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable [DecidableEq (DType E)]
variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)
variable (v : V)

def unstar (es : List (allEdges (E:=E))) (G : Graph V E) (v : V) :
    List (allEdges (E:=E)) := es.filter (fun e => decide (¬G.Incident e.val v))

def starFlip (G : Graph V E) (v : V) (x : DType E) : DType E :=
  if G.Incident x.1.val v then flip x else x

omit [Fintype V] [DecidableEq (DType E)] in
theorem incident_iff_star_slots (d : DType E) :
    G.Incident d.1.val v ↔ d∈D.word v ∨ flip d∈D.word v := by
  obtain ⟨i,b⟩ := d
  cases b <;> simp [D.contents,Graph.Incident,dartVertex,flip,or_comm]

include hEs hAll in
private theorem native_mate_all (d : DType E) : treeMate (ribbons es) d=flip d := by
  have hm := DartRotation.dartPair_mem d.1 es (hAll d.1)
  have he := DartRotation.ribbons_nodup_darts es hEs
  obtain ⟨e,b⟩ := d
  cases b
  · exact treeMate_of_chord he (Or.inl hm)
  · exact treeMate_of_chord he (Or.inr hm)

include hEs hAll in
omit [Fintype V] in
private theorem mate_unstar (d : DType E) :
    treeMate (ribbons (unstar es G v)) d = starFlip G v (flip d) := by
  have hh : (flip d).1=d.1 := rfl
  by_cases h : G.Incident d.1.val v
  · have hn : d∉pairedDarts (ribbons (unstar es G v)) := by
      intro hx
      obtain ⟨p,hp,hpd⟩ := List.mem_flatMap.mp hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hEd : d.1=e := by
        rcases List.mem_cons.mp hpd with h|h
        · exact congrArg Prod.fst h
        · exact congrArg Prod.fst (List.mem_singleton.mp h)
      have hn := (List.mem_filter.mp he).2
      have ht := of_decide_eq_true hn
      exact ht (hEd ▸ h)
    rw [treeMate_fixed hn,starFlip,hh,ite_eq_left h,flip_twice]
  · have he : d.1∈unstar es G v := List.mem_filter.mpr ⟨hAll d.1,decide_eq_true h⟩
    have hm := DartRotation.dartPair_mem d.1 (unstar es G v) he
    have hN := DartRotation.ribbons_nodup_darts (unstar es G v) (List.filter_sublist.nodup hEs)
    rw [starFlip,hh,ite_eq_right h]
    obtain ⟨e,b⟩ := d
    cases b
    · exact treeMate_of_chord hN (Or.inl hm)
    · exact treeMate_of_chord hN (Or.inr hm)

include hEs hAll in
omit [Fintype V] in
private theorem weave_unstar (arcs : List (DType E × DType E)) :
    weave (ribbons (unstar es G v)) arcs =
      (weave (ribbons es) arcs).map (mapSource (starFlip G v)) := by
  simp only [weave_is_treeMate,List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [mapSource,Function.comp_apply,mate_unstar es hEs hAll v d.1,
    native_mate_all es hEs hAll d.1]

variable (F : FaceBook (DType E))
variable (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
variable (hFN : F.flatten.Nodup)
variable (hS : ∀ f∈F, (f.map (dartVertex G ∘ flip)).Nodup)

include hEs hAll hBook in
private theorem star_forward (a b : DType E) (h : (a,b)∈cycleArcs (D.word v)) :
    (flip a,b)∈faceArcs F := by
  apply hBook.mem_iff.mp
  rw [weave_is_treeMate]
  refine List.mem_map.mpr ⟨(a,b),List.mem_flatMap.mpr ⟨D.word v,D.mem_initial_word v,h⟩,?_⟩
  change (treeMate (ribbons es) a,b)=(flip a,b)
  rw [native_mate_all es hEs hAll a]

omit [Fintype V] [DecidableEq (DType E)] in
private theorem head_inj (f : List (DType E))
    (hf : (f.map (dartVertex G ∘ flip)).Nodup)
    {a b : DType E} (ha : a∈f) (hb : b∈f)
    (h : dartVertex G (flip a)=dartVertex G (flip b)) : a=b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i<(f.map (dartVertex G ∘ flip)).length := by simp [hi]
  have hj' : j<(f.map (dartVertex G ∘ flip)).length := by simp [hj]
  have he : (f.map (dartVertex G ∘ flip))[i]'hi' = (f.map (dartVertex G ∘ flip))[j]'hj' := by
    simpa only [List.getElem_map,Function.comp_apply] using h
  have hij := hf.getElem_inj_iff.mp he
  subst j
  rfl

include hS in
omit [Fintype V] [DecidableEq (DType E)] in
private theorem star_exclusive (a : DType E) (ha : a∈D.word v) (b : DType E) (hb : b∈D.word v)
    (hn : a≠b) (f : List (DType E)) (hf : f∈F) (hm : flip a∈f) : flip b∉f := by
  intro hmb
  have h := head_inj f (hS f hf) hm hmb (by
    simp only [flip_twice]
    exact ((D.contents v a).mp ha).trans ((D.contents v b).mp hb).symm)
  exact hn (flip_injective h)

include hEs hAll hFN hBook in
private theorem star_backward (b : DType E) (hb : b∈D.word v)
    {f : List (DType E)} (hf : f∈F) (hbf : b∈f) :
    ∃ a∈D.word v, flip a∈f ∧ (flip a,b)∈cycleArcs f := by
  have hb' : b∈([D.word v] : FaceBook (DType E)).flatten := by simpa using hb
  have hh := (faceArcs_dst [D.word v]).mem_iff.mpr hb'
  obtain ⟨p,hp,hpb⟩ := List.mem_map.mp hh
  have hc : (p.1,b)∈cycleArcs (D.word v) := by
    obtain ⟨x,y⟩ := p
    change y=b at hpb
    subst y
    simpa [faceArcs] using hp
  have hA := star_forward D es hEs hAll v F hBook p.1 b hc
  obtain ⟨w,hw,hc'⟩ := List.mem_flatMap.mp hA
  have hP := mem_cycleArcs hc'
  have he := shared_dart_same_face F w f b hFN hw hf hP.2 hbf
  exact ⟨p.1,(mem_cycleArcs hc).1,he ▸ hP.1,he ▸ hc'⟩

private theorem src_nodup {A : Type} (F : FaceBook A) (hn : F.flatten.Nodup) :
    ((faceArcs F).map Prod.fst).Nodup := by
  induction F with
  | nil => simp [faceArcs]
  | cons f F ih =>
    have h : ((faceArcs F).map Prod.fst)=F.flatten := by
      clear hn ih f
      induction F with
      | nil => rfl
      | cons f F ih =>
        change ((cycleArcs f ++ faceArcs F).map Prod.fst)=f++F.flatten
        rw [List.map_append,map_src_cycleArcs,ih]
    change ((cycleArcs f ++ faceArcs F).map Prod.fst).Nodup
    rwa [List.map_append,map_src_cycleArcs,h]

private theorem src_unique {A : Type} (L : List (A×A)) (h : (L.map Prod.fst).Nodup)
    {a b c : A} (h₁ : (a,b)∈L) (h₂ : (a,c)∈L) : b=c := by
  induction L with
  | nil => simp at h₁
  | cons p L ih =>
    obtain ⟨hp,hN⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp h₁ with e₁|e₁ <;> rcases List.mem_cons.mp h₂ with e₂|e₂
    · exact congrArg Prod.snd (e₁.trans e₂.symm)
    · exact (hp (List.mem_map.mpr ⟨(a,c),e₂,show a=p.1 from congrArg Prod.fst e₁⟩)).elim
    · exact (hp (List.mem_map.mpr ⟨(a,b),e₁,show a=p.1 from congrArg Prod.fst e₂⟩)).elim
    · exact ih hN e₁ e₂

include hEs hAll hFN hS hBook in
private theorem middle_nonincident (t : Row (DType E)) (ht : t.center∈D.word v)
    (g : List (DType E)) (hg : g∈F) (d : DType E)
    (hP : g.Perm (flip t.center::d::t.middle)) (hQ : (flip t.center,d)∈cycleArcs g)
    {x : DType E} (hx : x∈t.middle) : ¬ G.Incident x.1.val v := by
  intro hi
  have hN := hP.nodup_iff.mp ((List.sublist_flatten_of_mem hg).nodup hFN)
  have hm : flip t.center∈g := hP.mem_iff.mpr List.mem_cons_self
  have hxg : x∈g := hP.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  rcases (incident_iff_star_slots D v x).mp hi with hi|hi
  · obtain ⟨b,hb,hbG,hArc⟩ := star_backward D es hEs hAll v F hBook hFN x hi hg hxg
    have hB : b=t.center := by
      by_contra hn
      exact star_exclusive D v F hS b hb t.center ht hn g hg hbG hm
    rw [hB] at hArc
    have hd := src_unique _ (src_nodup F hFN)
      (List.mem_flatMap.mpr ⟨g,hg,hArc⟩) (List.mem_flatMap.mpr ⟨g,hg,hQ⟩)
    exact (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (hd ▸ hx)
  · have hf : flip (flip x)∈g := by simpa only [flip_twice] using hxg
    have he : flip x=t.center := by
      by_contra hn
      exact star_exclusive D v F hS (flip x) hi t.center ht hn g hg hf hm
    have he' : x=flip t.center := by simpa only [flip_twice] using congrArg flip he
    exact (List.nodup_cons.mp hN).1 (List.mem_cons_of_mem _ (he' ▸ hx))

include hEs hAll hFN hS hBook in
/-- Removing the star ribbons leaves one isolated pole word and one cover
word containing the opposite slot of every original incident edge. All
other faces and all other owner words remain present. -/
theorem native_star_book (hG : G.Loopless) :
    ∃ (cover : List (DType E)) (rest : FaceBook (DType E)),
      (weave (ribbons (unstar es G v)) (faceArcs D.initial)).Perm
        (faceArcs (D.word v::cover::rest)) ∧
      (D.word v::cover::rest).flatten.Nodup ∧
      F.length=(D.word v).length+rest.length ∧
      (∀ a∈D.word v,flip a∈cover) ∧ (∀ f∈rest,f∈F) := by
  obtain ⟨a,ts,hC⟩ := List.exists_cons_of_ne_nil (D.nonempty v)
  obtain ⟨r,rs,rest,hcenters,houter,hLen,hA,hrest,hRestAvoid,hRows⟩ :=
    allocate_strips flip (D.word v) F a a ts hFN
      (hC ▸ D.nodup v) (fun d hd => hC.symm ▸ hd) (by simp [hC])
      (fun a ha b hb hn => flip_owner_ne hG a (((D.contents v _).mp (hn ▸ hb)).trans
        ((D.contents v _).mp ha).symm))
      (star_exclusive D v F hS) (fun q hq => star_forward D es hEs hAll v F hBook q.1 q.2
        (by rwa [hC]))
  have hcenters' : centers r rs=D.word v := hcenters.trans hC.symm
  have haR : r.center=a := by simpa using congrArg List.head? hcenters
  have hA' : (faceArcs F).Perm (chain r rs r ++ faceArcs rest) := by
    rw [chain_same_center r rs _ (⟨a,flip a,[]⟩ : Row (DType E)) haR]
    exact hA
  have hspec : Flips (starFlip G v) (r::rs) := by
    intro t ht
    have htc : t.center∈D.word v := hcenters' ▸ List.mem_map.mpr ⟨t,ht,rfl⟩
    have hInc := (incident_iff_star_slots D v t.center).mpr (Or.inl htc)
    have hFlip : t.outer=flip t.center := houter t ht
    refine ⟨?_,?_,?_⟩
    · rw [starFlip,ite_eq_left hInc,← hFlip]
    · have hI : G.Incident t.outer.1.val v := by rwa [hFlip]
      rw [starFlip,ite_eq_left hI,hFlip,flip_twice]
    · intro x hx
      obtain ⟨g,hg,d,hp,hq⟩ := hRows t ht
      exact ite_eq_right (middle_nonincident D es hEs hAll v F hBook hFN hS t htc g hg d hp hq hx)
  have hfix (d : DType E) (hd : d∈rest.flatten) : starFlip G v d=d := by
    obtain ⟨f,hf,hd⟩ := List.mem_flatten.mp hd
    apply ite_eq_right
    intro hi
    rcases (incident_iff_star_slots D v d).mp hi with hi|hi
    · obtain ⟨p,hp,hpf,_⟩ := star_backward D es hEs hAll v F hBook hFN d hi (hrest f hf) hd
      exact hRestAvoid p (hC ▸ hp) f hf hpf
    · exact hRestAvoid (flip d) (hC ▸ hi) f hf (by simpa only [flip_twice] using hd)
  have H := deactivate_star (starFlip G v) F rest r rs hA' hspec hfix
  rw [hcenters'] at H
  have hW := same_darts_of_src_perm F _ _ H
  refine ⟨exterior r rs,rest,?_,hW.nodup_iff.mp hFN,?_,?_,hrest⟩
  · rw [weave_unstar es hEs hAll]
    exact (hBook.map _).trans H
  · rw [← hcenters']
    change F.length=((r::rs).map Row.center).length+rest.length
    rwa [List.length_map]
  · intro x hx
    rw [← hcenters'] at hx
    change x∈(r::rs).map Row.center at hx
    obtain ⟨t,ht,htx⟩ := List.mem_map.mp hx
    exact htx ▸ houter t ht ▸ exterior_outer_mem r rs t ht

#print axioms native_star_book

end
end Kuratowski.Rotation.FaceSimplicity

