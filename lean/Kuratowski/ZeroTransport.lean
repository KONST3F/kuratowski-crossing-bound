import Kuratowski.ZeroReinsert

/-! Transporting a spherical rotation to a larger vertex type; choosing
a distinguished face, and exchanging its head and tail lists cyclically. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity
open scoped Classical
noncomputable section

variable {V E Z : Type} {W F : FaceBook (V×V)}

theorem Raw.transport (r : Raw W F) (e : V ↪ Z) :
    Raw (push (Prod.map e e) W) (push (Prod.map e e) F) := by
  constructor
  · rw [push_flat]
    exact r.nd.map (e.injective.prodMap e.injective)
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨v,hv⟩ := r.own _ hx
    refine ⟨e v,?_⟩
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact congrArg e (hv _ ha)
  · exact push_ne _ _ r.faces
  · exact push_equation _ r.eqn (fun _ _ => rfl)
  · rw [push_flat,List.length_map]
    simpa only [push,List.length_map] using r.euler

theorem Raw.front (r : Raw W F) {c : List (V×V)} (hc : c∈F) :
    ∃ U,Raw W (c::U) := by
  have hp := List.perm_cons_erase hc
  refine ⟨_,r.nd,r.own,(fun f hf => r.faces f (hp.mem_iff.mpr hf)),r.eqn.trans
    (hp.flatMap_right cycleArcs),?_⟩
  rw [← hp.length_eq,r.euler]

private theorem path_heads (a : V×V) (L : List (V×V)) (z : V×V)
    (h : ∀ p∈pathArcs a L z,p.1.2=p.2.1) :
    (a::L).map Prod.snd=(L++[z]).map Prod.fst := by
  induction L generalizing a with
  | nil => exact congrArg (fun x => [x]) (h _ List.mem_cons_self)
  | cons b L ih =>
    exact congrArg₂ List.cons (h _ List.mem_cons_self) (ih b (fun _ hp => h _ (List.mem_cons_of_mem _ hp)))

theorem Raw.head_rotation (r : Raw W F) {c : List (V×V)} (hc : c∈F) (m : V→Bool) :
    c.map Prod.fst ~r c.map Prod.snd ∧ (c.map Prod.fst).filter m ~r (c.map Prod.snd).filter m := by
  cases c with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons a L =>
    have hh : ∀ p∈pathArcs a L a,p.1.2=p.2.1 := by
      intro p hp
      obtain ⟨⟨d,x⟩,h,rfl⟩ := List.mem_map.mp
        (r.eqn.mem_iff.mpr (List.mem_flatMap.mpr ⟨a::L,hc,hp⟩))
      obtain ⟨w,hw,ha⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv⟩ := r.own _ hw
      obtain ⟨hd,hx⟩ := mem_cycleArcs ha
      exact (hv _ hd).trans (hv _ hx).symm
    rw [path_heads a L a hh,List.map_cons,List.map_append,List.map_singleton]
    refine ⟨List.IsRotated.cons_append_singleton,?_⟩
    cases hm : m a.1
    · simp [hm]; exact .refl _
    · simpa only [List.filter_cons,hm,ite_true,List.filter_append,List.filter_nil] using
        (List.IsRotated.cons_append_singleton (a:=a.1) (l:=(L.map Prod.fst).filter m))

variable [Fintype V] [Fintype E] {G : Graph V E} (v : V)
variable [DecidableEq (DType (PoleDeletion.OutsideEdge G v))]

def fromCover (C : PoleDeletion.CoveringData (G:=G) v) :
    Sphere (PoleDeletion.graph (G:=G) v) where
  rot := C.rot
  F := C.faces
  faces := C.facesNonempty
  eqn := by
    have h := C.faceEquation
    rwa [weave_is_treeMate,full_mate C.edgeList C.edgeNodup C.edgeComplete] at h
  euler := by
    have hL := nodup_perm_same_members C.edgeList Finset.univ.toList C.edgeNodup
      (Finset.nodup_toList _) (fun e => by simp [C.edgeComplete e])
    simpa only [DartRotation.initial,List.length_map,Finset.length_toList,
      Finset.card_univ,ribbons,hL.length_eq, Fintype.card_coe,allEdges] using C.euler

theorem Sphere.cover (S : Sphere G) (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : 4≤Fintype.card V) : Nonempty (PoleDeletion.CoveringData (G:=G) v) := by
  let es : List (allEdges (E:=E)) := Finset.univ.toList
  have he : es.Nodup := Finset.nodup_toList _
  have hall (e : allEdges (E:=E)) : e∈es := by simp [es]
  obtain ⟨hh,hL⟩ := S.native es he hall
  exact PoleDeletion.covering_rim v S.rot es he hall hG hc hV S.F
    ((same_darts_of_src_perm _ _ _ S.eqn).nodup_iff.mp S.rot.initial_nodup)
    S.faces hh hL

#print axioms Sphere.cover
end
end Kuratowski.Zero
