import Kuratowski.CoverProjection

namespace Kuratowski.Rotation.PoleDeletion
open scoped Classical
open UnitRouting.Split FaceSimplicity
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (v : V)
variable [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))]

def neighbors (G : Graph V E) (v : V) : Finset V :=
  Finset.univ.filter (fun x => ∃ e, G.Joins e v x)

omit [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))] in
theorem neighbors_many (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : 4≤Fintype.card V) : 3≤(neighbors G v).card := by
  let X := neighbors G v
  by_contra hn
  have hx : X.card<3 := Nat.lt_of_not_ge hn
  have hv : v∉X := by
    intro hp
    obtain ⟨e,he⟩ := (Finset.mem_filter.mp hp).2
    exact hG e (he.elim (fun h => by rw [h]) (fun h => by rw [h]))
  have hA := Finset.card_insert_le v X
  have hW : ∃ w,w∉insert v X := by
    by_contra hn
    have H : (Finset.univ : Finset V)⊆insert v X :=
      fun x _ => by by_contra h; exact hn ⟨x,h⟩
    have h := Finset.card_le_card H
    rw [Finset.card_univ] at h
    omega
  obtain ⟨w,hw⟩ := hW
  have hwv : v≠w := fun h => hw (by simp [← h])
  have hwX : w∉X := fun h => hw (Finset.mem_insert.mpr (Or.inr h))
  rcases hc X hx v w hv hwX with ⟨he,_⟩|⟨P,hP⟩
  · exact hwv he
  · let i : Fin P.length := ⟨0,P.positive⟩
    have h := P.adjacent i
    have h0 : i.castSucc=0 := Fin.ext rfl
    rw [h0,P.first] at h
    exact hP i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.edge i,h⟩)

private theorem local_all_mate {E' : Type} [Fintype E'] [DecidableEq (DType E')]
    (es : List (allEdges (E:=E'))) (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E'), e∈es)
    (d : DType E') : treeMate (ribbons es) d=flip d := by
  have hm := DartRotation.dartPair_mem d.1 es (hAll d.1)
  have he := DartRotation.ribbons_nodup_darts es hEs
  obtain ⟨e,b⟩ := d
  cases b
  · exact treeMate_of_chord he (Or.inl hm)
  · exact treeMate_of_chord he (Or.inr hm)

private theorem face_tail_is_head {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq (DType E')]
    {G' : Graph V' E'} (D : DartRotation G' (allEdges (E:=E')))
    (es : List (allEdges (E:=E'))) (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E'),e∈es)
    (F : FaceBook (DType E'))
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    {f : List (DType E')} (hf : f∈F) {b : DType E'} (hb : b∈f) :
    ∃ a∈f, dartVertex G' (flip a)=dartVertex G' b := by
  have hb' : b∈([f] : FaceBook (DType E')).flatten := by simpa using hb
  obtain ⟨⟨a,d⟩,hp,he⟩ := List.mem_map.mp ((faceArcs_dst [f]).mem_iff.mpr hb')
  change d=b at he
  subst d
  have hp' : (a,b)∈cycleArcs f := by simpa [faceArcs] using hp
  have hA := hBook.mem_iff.mpr (List.mem_flatMap.mpr ⟨f,hf,hp'⟩)
  rw [weave_is_treeMate] at hA
  obtain ⟨⟨x,y⟩,hxy,hEq⟩ := List.mem_map.mp hA
  change (treeMate (ribbons es) x,y)=(a,b) at hEq
  rw [local_all_mate es hEs hAll] at hEq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hEq
  have hx : x=flip a := by simpa only [flip_twice] using congrArg FaceSimplicity.flip h₁
  subst y
  subst x
  obtain ⟨w,hw,hMem⟩ := List.mem_flatMap.mp hxy
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨h₃,h₄⟩ := mem_cycleArcs hMem
  exact ⟨a,(mem_cycleArcs hp').1,((D.contents _ _).mp h₃).trans ((D.contents _ _).mp h₄).symm⟩

omit [DecidableEq (DType E)] [DecidableEq (DType (OutsideEdge G v))] in
private theorem neighbor_slot (D : DartRotation G (allEdges (E:=E)))
    {x : V} (hx : x∈neighbors G v) :
    ∃ a∈D.word v, dartVertex G (flip a)=x := by
  obtain ⟨e,he⟩ := (Finset.mem_filter.mp hx).2
  let e' : allEdges (E:=E) := ⟨e,Finset.mem_univ _⟩
  rcases he with h|h
  · have hs : dartVertex G ((e',false) : DType E)=v := congrArg Prod.fst h
    exact ⟨(e',false),(D.contents v _).mpr hs,congrArg Prod.snd h⟩
  · have hs : dartVertex G ((e',true) : DType E)=v := congrArg Prod.snd h
    exact ⟨(e',true),(D.contents v _).mpr hs,congrArg Prod.fst h⟩

/-- A spherical induced rotation after deleting a pole, with a specific
simple face rim containing all actual old neighbors of the pole. -/
structure CoveringData where
  rot : DartRotation (graph (G:=G) v) (allEdges (E:=OutsideEdge G v))
  edgeList : List (allEdges (E:=OutsideEdge G v))
  edgeNodup : edgeList.Nodup
  edgeComplete : ∀ e, e∈edgeList
  faces : FaceBook (DType (OutsideEdge G v))
  facesNodup : faces.flatten.Nodup
  facesNonempty : ∀ f∈faces,f≠[]
  faceEquation : (weave (ribbons edgeList) (faceArcs rot.initial)).Perm (faceArcs faces)
  euler : faces.length+rot.initial.length=(ribbons edgeList).length+2
  cover : List (DType (OutsideEdge G v))
  cover_mem : cover∈faces
  cover_size : 2<cover.length
  rim : letI : NeZero cover.length := ⟨by omega⟩; SimpleRim.Rim (graph (G:=G) v) cover.length
  rim_ports : letI : NeZero cover.length := ⟨by omega⟩
    rim.ports=cover.map (dartVertex (graph (G:=G) v) ∘ flip)
  all_neighbors : letI : NeZero cover.length := ⟨by omega⟩
    ∀ x∈neighbors G v, ∃ i : Fin cover.length,(rim.vertex i).val=x

variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)

include hEs hAll in
/-- Derive the actual native covering rim from the smaller spherical
rotation certificate, without geometric or Jordan-curve hypotheses. -/
theorem covering_rim (hG : G.Loopless) (hC : UnitRouting.Stage.DeletionThree G)
    (hV : 4≤Fintype.card V) (F : FaceBook (DType E))
    (hFN : F.flatten.Nodup) (hFNE : ∀ f∈F,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons es).length+2) :
    Nonempty (CoveringData (G:=G) v) := by
  have hNC : NoCutVertex G := by
    intro z x y hx hy
    exact hC {z} (by simp) x y (by simpa using hx) (by simpa using hy)
  have hS (f : List (DType E)) (hf : f∈F) : (f.map (dartVertex G ∘ flip)).Nodup :=
    facial_heads_nodup D es hEs hAll F hFN hFNE hBook hEuler hG hNC hf
  let h3 : 3≤Fintype.card V := by omega
  obtain ⟨W,cover,rest,hW,hA,hN,hNE,hL,hContains⟩ :=
    live_cover v D es hEs hAll hC h3 hG F hFN hFNE hBook hS
  let newEs := projectEdges (G:=G) v es
  let Dr := rotation v D hC h3
  let Fs := downBook (G:=G) v (cover::rest)
  let f := cover.filterMap (project (G:=G) v)
  have hs : newEs.Nodup := projectEdges_nodup v es hEs
  have hAll' : ∀ e : allEdges (E:=OutsideEdge G v),e∈newEs := projectEdges_all v es hAll
  have hFs : Fs.flatten.Nodup := downBook_nodup _ _ hN
  have hFsNE : ∀ f∈Fs,f≠[] := downBook_nonempty _ _ hNE
  have hh : (weave (ribbons newEs) (faceArcs Dr.initial)).Perm (faceArcs Fs) :=
    native_face_projection v D es hC h3 W (cover::rest) hW hA
  have he : Fs.length+Dr.initial.length=(ribbons newEs).length+2 :=
    native_euler_deletion v D es hEs hAll hC h3 W F rest cover hG hW hL hEuler
  have hf : f∈Fs := List.mem_cons_self
  have hl : (graph (G:=G) v).Loopless := fun e he => hG e.val (congrArg Subtype.val he)
  have hF : (f.map (dartVertex (graph (G:=G) v) ∘ flip)).Nodup :=
    facial_heads_nodup Dr newEs hs hAll' Fs hFs hFsNE hh he hl (no_cut v hC) hf
  have hTail (x : V) (hx : x∈neighbors G v) :
      ∃ b∈f, (dartVertex (graph (G:=G) v) b).val=x := by
    obtain ⟨a,ha,hx'⟩ := neighbor_slot v D hx
    obtain ⟨q,hq,hq'⟩ := hContains a ha
    obtain ⟨hqCover,hqActive⟩ := (liveWord_mem v cover q).mp hq
    let d := newDart v q hqActive
    have hd : d∈f := List.mem_filterMap.mpr ⟨q,hqCover,(project_spec v d).mpr (oldDart_new v q hqActive)⟩
    exact ⟨d,hd,(oldDart_owner v d).symm.trans (hq'.trans hx')⟩
  have hH (x : V) (hx : x∈neighbors G v) :
      ∃ a∈f,(dartVertex (graph (G:=G) v) (flip a)).val=x := by
    obtain ⟨b,hb,hb'⟩ := hTail x hx
    obtain ⟨a,ha,hEq⟩ := face_tail_is_head Dr newEs hs hAll' Fs hh hf hb
    exact ⟨a,ha,(congrArg Subtype.val hEq).trans hb'⟩
  have hLong : 2<f.length := by
    let L := f.map (fun d => (dartVertex (graph (G:=G) v) d).val)
    have hSub : neighbors G v ⊆ L.toFinset := by
      intro x hx
      obtain ⟨b,hb,he⟩ := hTail x hx
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,he⟩)
    have hN : 3≤L.length := (neighbors_many v hG hC hV).trans ((Finset.card_le_card hSub).trans (List.toFinset_card_le L))
    have hlen : L.length=f.length := by simp [L]
    omega
  let : NeZero f.length := ⟨by omega⟩
  let R := face_rim Dr newEs hs hAll' Fs hh hf hLong hF
  have hR : R.ports=f.map (dartVertex (graph (G:=G) v) ∘ flip) :=
    face_rim_ports Dr newEs hs hAll' Fs hh hf hLong hF
  refine ⟨⟨Dr,newEs,hs,hAll',Fs,hFs,hFsNE,hh,he,f,hf,hLong,R,hR,?_⟩⟩
  intro x hx
  obtain ⟨a,ha,hEq⟩ := hH x hx
  have hA : dartVertex (graph (G:=G) v) (flip a)∈R.ports :=
    hR.symm ▸ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hA
  exact ⟨i,(congrArg Subtype.val hi).trans hEq⟩

#print axioms covering_rim

end
end Kuratowski.Rotation.PoleDeletion

