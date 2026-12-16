import Kuratowski.DartRotation
import Kuratowski.RoomSeams
import Mathlib.Data.Fintype.Sigma

/-! Native graph incidence of the arbitrary shared-lane subdivision.
Both face occurrences point to one actual physical edge-piece and one
actual bivalent lane vertex, even for labeled parallel edges. -/
namespace Kuratowski.Rotation.NativeLanes
open LaneSubdivision
noncomputable section

variable {V E : Type} (lanes : E→ℕ)
abbrev Lane := (e : E) × Fin (lanes e)
abbrev Vertices := V ⊕ Lane lanes

def source (G : Graph V E) (p : Piece lanes) : Vertices (V:=V) lanes :=
  if h : 0 < p.2.val then
    .inr ⟨p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩⟩
  else .inl (G.ends p.1).1

def target (G : Graph V E) (p : Piece lanes) : Vertices (V:=V) lanes :=
  if h : p.2.val < lanes p.1 then .inr ⟨p.1,⟨p.2.val,h⟩⟩
  else .inl (G.ends p.1).2

def graph (G : Graph V E) : Graph (Vertices (V:=V) lanes) (Piece lanes) :=
  ⟨fun p => (source lanes G p,target lanes G p)⟩

def oldOwner (G : Graph V E) (d : OldDart E) : V :=
  if d.2 then (G.ends d.1).2 else (G.ends d.1).1

def owner (G : Graph V E) (d : LaneSubdivision.Dart lanes) : Vertices (V:=V) lanes :=
  if d.2 then target lanes G d.1 else source lanes G d.1

@[simp] theorem owner_lift (G : Graph V E) (d : OldDart E) :
    owner lanes G (lift lanes d)=Sum.inl (oldOwner G d) := by
  rcases d with ⟨e,(_|_)⟩
  · simp [owner,lift,LaneSubdivision.traverse,source,oldOwner]
  · simp [owner,lift,LaneSubdivision.traverse,target,oldOwner,Fin.rev_zero]

@[simp] theorem owner_back (G : Graph V E) (e : E) (i : Fin (lanes e)) :
    owner lanes G (laneBack lanes e i)=Sum.inr ⟨e,i⟩ := by
  simp [owner,laneBack,backward,target,i.isLt]

@[simp] theorem owner_fwd (G : Graph V E) (e : E) (i : Fin (lanes e)) :
    owner lanes G (laneFwd lanes e i)=Sum.inr ⟨e,i⟩ := by
  simp [owner,laneFwd,forward,source]

@[simp] theorem source_first (G : Graph V E) (e : E) :
    source lanes G ⟨e,0⟩=Sum.inl (G.ends e).1 := by simp [source]

@[simp] theorem target_last (G : Graph V E) (e : E) :
    target lanes G ⟨e,Fin.last (lanes e)⟩=Sum.inl (G.ends e).2 := by simp [target]

theorem consecutive_endpoints (G : Graph V E) (e : E) (i : Fin (lanes e)) :
    target lanes G ⟨e,i.castSucc⟩=Sum.inr ⟨e,i⟩ ∧
    source lanes G ⟨e,i.succ⟩=Sum.inr ⟨e,i⟩ :=
  ⟨owner_back lanes G e i,owner_fwd lanes G e i⟩

variable [Fintype E] [Fintype V]

def oldDartEquiv : OldDart E ≃ Rotation.Dart (Finset.univ : Finset E) where
  toFun d := (⟨d.1,Finset.mem_univ _⟩,d.2)
  invFun d := (d.1.val,d.2)
  left_inv d := Prod.eta _
  right_inv d := by rcases d with ⟨⟨e,h⟩,b⟩; rfl

def newDartEquiv : LaneSubdivision.Dart lanes ≃ Rotation.Dart (Finset.univ : Finset (Piece lanes)) where
  toFun d := (⟨d.1,Finset.mem_univ _⟩,d.2)
  invFun d := (d.1.val,d.2)
  left_inv d := Prod.eta _
  right_inv d := by rcases d with ⟨⟨e,h⟩,b⟩; rfl

omit [Fintype V] in
theorem old_dartVertex (G : Graph V E) (d : OldDart E) :
    dartVertex G (oldDartEquiv d)=oldOwner G d := rfl

omit [Fintype V] in
theorem new_dartVertex (G : Graph V E) (d : LaneSubdivision.Dart lanes) :
    dartVertex (graph lanes G) (newDartEquiv lanes d)=owner lanes G d := rfl

namespace DartRotation

variable {G : Graph V E} (D : Rotation.DartRotation G Finset.univ)

def oldWord (v : V) : List (OldDart E) := (D.word v).map oldDartEquiv.symm

omit [Fintype V] in
theorem mem_oldWord (v : V) (x : OldDart E) :
    x∈oldWord D v ↔ oldOwner G x=v := by
  constructor
  · intro hx
    obtain ⟨q,hq,hX⟩ := List.mem_map.mp hx
    rw [← hX,← old_dartVertex]
    simpa using (D.contents v q).mp hq
  · intro hx
    exact List.mem_map.mpr ⟨oldDartEquiv x,(D.contents v _).mpr hx,oldDartEquiv.left_inv x⟩

def newWord (x : Vertices (V:=V) lanes) : List (LaneSubdivision.Dart lanes) :=
  match x with
  | .inl v => (oldWord D v).map (lift lanes)
  | .inr ⟨e,i⟩ => [laneBack lanes e i,laneFwd lanes e i]

omit [Fintype V] in
theorem owner_mem_newWord (d : LaneSubdivision.Dart lanes) : d∈newWord lanes D (owner lanes G d) := by
  rcases dart_cases lanes d with (⟨o,rfl⟩|⟨e,i,rfl|rfl⟩)
  · rw [owner_lift]
    exact List.mem_map.mpr ⟨o,(mem_oldWord D _ _).mpr rfl,rfl⟩
  · rw [owner_back]
    exact List.mem_cons_self
  · rw [owner_fwd]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

omit [Fintype V] in
theorem owner_of_mem_newWord (v : Vertices (V:=V) lanes) (d : LaneSubdivision.Dart lanes)
    (h : d∈newWord lanes D v) : owner lanes G d=v := by
  rcases v with v|⟨e,i⟩
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
    rw [owner_lift,(mem_oldWord D _ _).mp ho]
  · rcases List.mem_cons.mp h with (rfl|h)
    · exact owner_back ..
    · have h := List.mem_singleton.mp h
      rw [h,owner_fwd]

omit [Fintype V] in
theorem mem_newWord (v : Vertices (V:=V) lanes) (d : LaneSubdivision.Dart lanes) :
    d∈newWord lanes D v ↔ owner lanes G d=v :=
  ⟨owner_of_mem_newWord lanes D v d,fun h => h ▸ owner_mem_newWord lanes D d⟩

omit [Fintype V] in
theorem newWord_nodup (v : Vertices (V:=V) lanes) : (newWord lanes D v).Nodup := by
  rcases v with v|⟨e,i⟩
  · exact ((D.nodup v).map (Equiv.injective _)).map (lift_inj lanes)
  · simp [newWord,laneBack,laneFwd,backward,forward]

omit [Fintype V] in
theorem newWord_nonempty (v : Vertices (V:=V) lanes) : newWord lanes D v≠[] := by
  rcases v with v|⟨e,i⟩
  · simpa [newWord,oldWord] using D.nonempty v
  · simp [newWord]

/-- The expanded vertex words are certified against the actual incidence
of the native subdivided multigraph. This accepts parallel edges and
zero lane count without suppressing their labels. -/
def subdivide : Rotation.DartRotation (graph lanes G) Finset.univ where
  word v := (newWord lanes D v).map (newDartEquiv lanes)
  nodup v := (newWord_nodup lanes D v).map (Equiv.injective _)
  nonempty v := by simpa using newWord_nonempty lanes D v
  contents v d := by
    constructor
    · intro hd
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
      exact (mem_newWord lanes D v q).mp hq
    · intro hd
      let q := (newDartEquiv lanes).symm d
      have hq : newDartEquiv lanes q=d := (newDartEquiv lanes).right_inv d
      exact List.mem_map.mpr ⟨q,(mem_newWord lanes D v q).mpr (by rw [← new_dartVertex,hq]; exact hd),hq⟩


def oldInitial : FaceBook (OldDart E) := D.initial.map (List.map oldDartEquiv.symm)

def newVertices (es : List E) : List (Vertices (V:=V) lanes) :=
  Finset.univ.toList.map Sum.inl ++ es.flatMap (fun e => List.ofFn (fun (i : Fin (lanes e)) => Sum.inr ⟨e,i⟩))

omit [Fintype E] in
theorem newVertices_nodup (es : List E) (hN : es.Nodup) :
    (newVertices (V:=V) lanes es).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨?_,hN.imp ?_⟩
    · intro e _
      exact List.nodup_ofFn.mpr (fun i j he => by
        have h := Sum.inr.inj he
        exact Fin.ext (congrArg (fun x : Lane lanes => x.2.val) h))
    · intro e f hef x he hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      obtain ⟨j,H⟩ := List.mem_ofFn.mp hf
      exact hef (congrArg Sigma.fst (Sum.inr.inj H).symm)
  · intro a ha b hb H
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,hB⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
    cases H

omit [Fintype E] in
theorem mem_newVertices (es : List E) (hE : ∀ e : E, e∈es) (v : Vertices (V:=V) lanes) :
    v∈newVertices lanes es := by
  apply List.mem_append.mpr
  cases v with
  | inl v => exact Or.inl (List.mem_map.mpr ⟨v,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
  | inr s => exact Or.inr (List.mem_flatMap.mpr ⟨s.1,hE s.1,List.mem_ofFn.mpr ⟨s.2,rfl⟩⟩)

theorem newVertices_perm (es : List E) (hN : es.Nodup) (hE : ∀ e : E, e∈es) :
    (Finset.univ.toList : List (Vertices (V:=V) lanes)).Perm (newVertices lanes es) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (newVertices_nodup lanes es hN)).mpr
  intro v
  exact ⟨fun _ => mem_newVertices lanes es hE v,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩

theorem words_newVertices (es : List E) :
    (newVertices lanes es).map (newWord lanes D)=promoted lanes (oldInitial D) es := by
  simp only [newVertices,promoted,List.map_append,List.map_map,List.map_flatMap,List.map_ofFn,
    oldInitial,Rotation.DartRotation.initial,Function.comp_def,newWord,laneBook,oldWord]

/-- The incidence-native rotation is exactly the promoted word system
(up to order of its vertex records, not changes to any cyclic word). -/
theorem native_initial (es : List E) (hN : es.Nodup) (hE : ∀ e : E,e∈es) :
    (subdivide lanes D).initial.Perm
      ((promoted lanes (oldInitial D) es).map (List.map (newDartEquiv lanes))) := by
  have H := (newVertices_perm (V:=V) lanes es hN hE).map (newWord lanes D)
  rw [words_newVertices lanes D es] at H
  simpa only [Rotation.DartRotation.initial,List.map_map,Function.comp_def,subdivide] using
    H.map (List.map (newDartEquiv lanes))

end DartRotation
end
end Kuratowski.Rotation.NativeLanes

#print axioms Kuratowski.Rotation.NativeLanes.consecutive_endpoints
#print axioms Kuratowski.Rotation.NativeLanes.DartRotation.subdivide
#print axioms Kuratowski.Rotation.NativeLanes.DartRotation.native_initial

