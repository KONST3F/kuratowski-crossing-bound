import Kuratowski.ZeroBlocks
import Kuratowski.CoveringRim
import Kuratowski.SpanningExtraction

/-! A change of dart identifiers for a simple graph. During the local
surgery we use the ordered pair of endpoints of an edge as its dart.
The final rotation always uses native edge IDs and both orientations. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity
open scoped Classical
noncomputable section

variable {A B : Type}

def push (g : A → B) (W : FaceBook A) : FaceBook B := W.map (List.map g)

theorem push_flat (g : A→B) (W : FaceBook A) :
    (push g W).flatten=W.flatten.map g := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    change w.map g ++ (push g W).flatten = (w ++ W.flatten).map g
    rw [ih,List.map_append]

theorem push_ne (g : A→B) (W : FaceBook A) (h : ∀ f∈W,f≠[]) :
    ∀ f∈push g W,f≠[] := by
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  exact fun H => h x hx (List.map_eq_nil_iff.mp H)

theorem push_path (g : A→B) (a b : A) (L : List A) :
    (pathArcs a L b).map (Prod.map g g)=pathArcs (g a) (L.map g) (g b) := by
  induction L generalizing a with
  | nil => rfl
  | cons p L ih =>
    change (g a,g p)::(pathArcs p L b).map (Prod.map g g) =
      (g a,g p)::pathArcs (g p) (L.map g) (g b)
    rw [ih]

theorem push_arcs (g : A→B) (W : FaceBook A) :
    (faceArcs W).map (Prod.map g g)=faceArcs (push g W) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    have h : (cycleArcs w).map (Prod.map g g) = cycleArcs (w.map g) := by
      cases w with
      | nil => rfl
      | cons a xs => exact push_path _ _ _ _
    change (cycleArcs w ++ faceArcs W).map (Prod.map g g) =
      cycleArcs (w.map g) ++ faceArcs (push g W)
    rw [List.map_append,h,ih]

theorem push_equation (g : A→B) {s : A→A} {t : B→B} {W F : FaceBook A}
    (eq : ((faceArcs W).map (mapSource s)).Perm (faceArcs F))
    (h : ∀ d ∈ W.flatten, g (s d) = t (g d)) :
    ((faceArcs (push g W)).map (mapSource t)).Perm (faceArcs (push g F)) := by
  rw [← push_arcs,← push_arcs]
  apply List.Perm.trans _ (eq.map _)
  rw [List.map_map,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro ⟨x,y⟩ hx
  obtain ⟨w,hw,ha⟩ := List.mem_flatMap.mp hx
  exact Prod.ext (h x (List.mem_flatten.mpr ⟨w,hw,(mem_cycleArcs ha).1⟩)).symm rfl

variable {V E : Type}

/-- Simple-graph spherical data; the owner and incidence restrictions are
given separately so a reduced book may live on a proper set of vertices. -/
structure Raw (W F : FaceBook (V×V)) : Prop where
  nd : W.flatten.Nodup
  own : ∀ w∈W,∃ v, ∀ d∈w,d.1=v
  faces : ∀ f∈F,f≠[]
  eqn : ((faceArcs W).map (mapSource Prod.swap)).Perm (faceArcs F)
  euler : (F.length + W.length)*2 = W.flatten.length+4

theorem Raw.facesND {W F : FaceBook (V×V)} (r : Raw W F) : F.flatten.Nodup :=
  (same_darts_of_src_perm W F _ r.eqn).nodup_iff.mp r.nd

def Adj (G : Graph V E) (x y : V) := ∃ e, G.Joins e x y
theorem Adj.symm {G : Graph V E} {x y : V} (h : Adj G x y) : Adj G y x :=
  let ⟨e,he⟩ := h; ⟨e,he.symm⟩
theorem Adj.ne {G : Graph V E} (hG : G.Loopless) {x y : V} (h : Adj G x y) : x≠y := by
  intro he
  subst y
  obtain ⟨e,he⟩ := h
  rcases he with he|he <;> exact hG e (by rw [he])

variable [Fintype E] {G : Graph V E}

def directed (G : Graph V E) (d : DType E) : V×V :=
  (dartVertex G d,dartVertex G (flip d))

theorem directed_flip (G : Graph V E) (d : DType E) :
    directed G (flip d)=(directed G d).swap := by simp [directed]

theorem directed_joins (G : Graph V E) (d : DType E) :
    G.Joins d.1.val (directed G d).1 (directed G d).2 := by
  obtain ⟨e,b⟩ := d
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem directed_inj (hG : G.IsSimple) : Function.Injective (directed G) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ he
  have eh := directed_joins G (e,b)
  rw [he] at eh
  have ef : e=f := by
    apply Subtype.ext
    apply hG.2
    cases c
    · exact eh
    · exact eh.symm
  subst f
  cases b <;> cases c
  · rfl
  · exact (hG.1 e.val (congrArg Prod.fst he)).elim
  · exact (hG.1 e.val (congrArg Prod.snd he)).elim
  · rfl

theorem directed_exists {x y : V} (h : Adj G x y) :
    ∃ d : DType E,directed G d=(x,y) := by
  obtain ⟨e,he⟩ := h
  let i : allEdges (E:=E) := ⟨e,Finset.mem_univ _⟩
  rcases he with he|he
  · exact ⟨(i,false),he⟩
  · exact ⟨(i,true),congrArg Prod.swap he⟩

theorem full_mate [DecidableEq (DType E)] (es : List (allEdges (E:=E))) (hEs : es.Nodup)
    (hAll : ∀ e : allEdges (E:=E), e∈es) :
    treeMate (ribbons es)=FaceSimplicity.flip := by
  funext d
  have hm := DartRotation.dartPair_mem d.1 es (hAll d.1)
  have he := DartRotation.ribbons_nodup_darts es hEs
  obtain ⟨e,b⟩ := d
  cases b
  · exact treeMate_of_chord he (Or.inl hm)
  · exact treeMate_of_chord he (Or.inr hm)

variable [Fintype V]

structure Sphere (G : Graph V E) where
  rot : DartRotation G (allEdges (E:=E))
  F : FaceBook (DType E)
  faces : ∀ f∈F,f≠[]
  eqn : ((faceArcs rot.initial).map (mapSource flip)).Perm (faceArcs F)
  euler : F.length + Fintype.card V = Fintype.card E+2

theorem Sphere.raw (S : Sphere G) (hG : G.IsSimple) :
    Raw (push (directed G) S.rot.initial) (push (directed G) S.F) := by
  constructor
  · rw [push_flat]
    exact S.rot.initial_nodup.map (directed_inj hG)
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    refine ⟨v,?_⟩
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact (S.rot.contents _ _).mp ha
  · exact push_ne _ _ S.faces
  · exact push_equation _ S.eqn (fun d _ => directed_flip G d)
  · have hL : S.rot.initial.flatten.length = Fintype.card E * 2 := by
      have hh := nodup_perm_same_members S.rot.initial.flatten Finset.univ.toList
        S.rot.initial_nodup (Finset.nodup_toList _) (fun d => by simp [S.rot.dart_mem_initial d])
      simpa only [Finset.length_toList,Finset.card_univ,DType,Dart,Fintype.card_prod,
        Fintype.card_coe,allEdges,Fintype.card_bool] using hh.length_eq
    rw [push_flat,List.length_map,hL]
    simp only [push,List.length_map,DartRotation.initial,Finset.length_toList,Finset.card_univ]
    have := S.euler
    omega

theorem Sphere.incidence (S : Sphere G) (d : V×V) :
    d ∈ (push (directed G) S.rot.initial).flatten ↔ Adj G d.1 d.2 := by
  rw [push_flat,List.mem_map]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨_,directed_joins _ x⟩
  · intro h
    obtain ⟨a,ha⟩ := directed_exists h
    exact ⟨a,S.rot.dart_mem_initial _,ha⟩

theorem Sphere.native [DecidableEq (DType E)] (S : Sphere G)
    (es : List (allEdges (E:=E))) (hN : es.Nodup) (hE : ∀ e,e∈es) :
    (weave (ribbons es) (faceArcs S.rot.initial)).Perm (faceArcs S.F) ∧
    S.F.length + S.rot.initial.length = (ribbons es).length+2 := by
  rw [weave_is_treeMate,full_mate es hN hE]
  have hL := nodup_perm_same_members es Finset.univ.toList hN (Finset.nodup_toList _)
    (fun e => by simp [hE e])
  refine ⟨S.eqn,?_⟩
  simpa only [DartRotation.initial,List.length_map,Finset.length_toList,
    Finset.card_univ,ribbons,hL.length_eq, Fintype.card_coe,allEdges] using S.euler

#print axioms Sphere.raw
end
end Kuratowski.Zero
