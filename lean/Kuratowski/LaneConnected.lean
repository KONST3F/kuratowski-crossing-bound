import Kuratowski.SpanningExtraction

/-! Native vertex connectivity survives every finite lane subdivision.
This supplies the connectedness input for the Euler realizer, rather
than requiring a separate spanning tree after every change of lanes. -/
namespace Kuratowski.Rotation.NativeLanes
open LaneSubdivision SpanningExtraction
open Relation
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (lanes : E→ℕ)
variable (es : List E)

def along (e : E) (j : Fin (lanes e+2)) : Vertices (V:=V) lanes :=
  if h : 0<j.val then
    if h' : j.val<lanes e+1 then Sum.inr ⟨e,⟨j.val-1,by omega⟩⟩
    else Sum.inl (G.ends e).2
  else Sum.inl (G.ends e).1

omit [Fintype E] in
@[simp] theorem along_first (e : E) :
    along G lanes e 0 = Sum.inl (G.ends e).1 := by simp [along]

omit [Fintype E] in
@[simp] theorem along_last (e : E) :
    along G lanes e (Fin.last (lanes e+1)) = Sum.inl (G.ends e).2 := by simp [along]

omit [Fintype E] in
@[simp] theorem along_inside (e : E) (i : Fin (lanes e)) :
    along G lanes e i.succ.castSucc = Sum.inr ⟨e,i⟩ := by
  simp [along,Nat.succ_lt_succ i.isLt]

omit [Fintype E] in
theorem along_piece (e : E) (i : Fin (lanes e+1)) :
    (graph lanes G).ends ⟨e,i⟩=(along G lanes e i.castSucc,along G lanes e i.succ) := by
  have H := i.isLt
  have h₁ : i.val+1<lanes e+1 ↔ i.val<lanes e := by omega
  simp [graph,source,target,along,H,h₁]

theorem newEdge_mem (e : E) (he : e∈es) (i : Fin (lanes e+1)) :
    (⟨⟨e,i⟩,Finset.mem_univ _⟩ : (Finset.univ : Finset (Piece lanes)))∈newEdgeList lanes es :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem along_reach (e : E) (he : e∈es) (j : Fin (lanes e+2)) :
    VertexReach (graph lanes G) (newEdgeList lanes es) (Sum.inl (G.ends e).1) (along G lanes e j) := by
  induction j using Fin.induction with
  | zero =>
    rw [along_first]
    exact .refl _
  | succ i ih =>
    refine .trans _ _ _ ih (.rel _ _ ?_)
    exact ⟨_,newEdge_mem lanes es e he i,Or.inl (along_piece G lanes e i)⟩

theorem reach_both_ends (e : E) (he : e∈es) :
    VertexReach (graph lanes G) (newEdgeList lanes es) (Sum.inl (G.ends e).1) (Sum.inl (G.ends e).2) := by
  have H := along_reach G lanes es e he (Fin.last _)
  rw [along_last] at H
  exact H

theorem lift_vertex_reach {v w : V} (h : VertexReach G (oldEdgeList es) v w) :
    VertexReach (graph lanes G) (newEdgeList lanes es) (Sum.inl v) (Sum.inl w) := by
  induction h with
  | refl x => exact .refl _
  | rel v w h =>
    obtain ⟨e,hE,hJ⟩ := h
    obtain ⟨f,hF,hEq⟩ := List.mem_map.mp hE
    have H := reach_both_ends G lanes es f hF
    have he : f=e.val := congrArg Subtype.val hEq
    subst f
    rcases hJ with (h|h) <;> rw [h] at H
    · exact H
    · exact .symm _ _ H
  | symm v w h ih => exact .symm _ _ ih
  | trans v w z hw hz ih ih' => exact .trans _ _ _ ih ih'

def anchor : Vertices (V:=V) lanes→V :=
  Sum.elim id (fun e => (G.ends e.1).1)

theorem reach_anchor (hE : ∀ e : E,e∈es) (x : Vertices (V:=V) lanes) :
    VertexReach (graph lanes G) (newEdgeList lanes es) (Sum.inl (anchor G lanes x)) x := by
  cases x with
  | inl v => exact .refl _
  | inr s =>
    have H := along_reach G lanes es s.1 (hE s.1) s.2.succ.castSucc
    rw [along_inside] at H
    exact H

/-- All original vertices remain connected, and each actual lane vertex
has the certified chain to its old source. -/
theorem connected_subdivision (hE : ∀ e : E,e∈es)
    (hConn : ∀ v w : V,VertexReach G (oldEdgeList es) v w)
    (x y : Vertices (V:=V) lanes) : VertexReach (graph lanes G) (newEdgeList lanes es) x y := by
  exact .trans _ _ _ (.symm _ _ (reach_anchor G lanes es hE x))
    (.trans _ _ _ (lift_vertex_reach G lanes es (hConn _ _)) (reach_anchor G lanes es hE y))

theorem newEdge_complete (hE : ∀ e : E,e∈es) (a : (Finset.univ : Finset (Piece lanes))) :
    a∈newEdgeList lanes es := newEdge_mem lanes es a.val.1 (hE _) a.val.2

theorem newEdge_nodup (hN : es.Nodup) : (newEdgeList lanes es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,hN.imp ?_⟩
  · intro e _
    exact List.nodup_ofFn.mpr (fun i j he => Fin.ext (congrArg (fun x : (Finset.univ : Finset (Piece lanes)) => x.val.2.val) he))
  · intro e f hef x he hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨j,H⟩ := List.mem_ofFn.mp hf
    exact hef ((congrArg (fun x : (Finset.univ : Finset (Piece lanes)) => x.val.1) H).symm)

omit [Fintype E] in
theorem graph_loopless (h : G.Loopless) : (graph lanes G).Loopless := by
  rintro ⟨e,i⟩ hE
  change source lanes G ⟨e,i⟩=target lanes G ⟨e,i⟩ at hE
  by_cases hI : (0:ℕ)<(i : Fin (lanes e+1)).val
  · by_cases hK : (i : Fin (lanes e+1)).val<lanes e
    · simp only [source,target,dite_eq_left hI,dite_eq_left hK] at hE
      have H := congrArg (fun x : Lane lanes => x.2.val) (Sum.inr.inj hE)
      dsimp at H
      omega
    · simp only [source,target,dite_eq_left hI,dite_eq_right hK] at hE
      cases hE
  · by_cases hK : (i : Fin (lanes e+1)).val<lanes e
    · simp only [source,target,dite_eq_right hI,dite_eq_left hK] at hE
      cases hE
    · simp only [source,target,dite_eq_right hI,dite_eq_right hK] at hE
      exact h e (Sum.inl.inj hE)

theorem refinedFaces_nonempty (F : FaceBook (Rotation.Dart (Finset.univ : Finset E)))
    (hNE : ∀ f∈F,f≠[]) :
    ∀ f∈refinedFaces lanes F,f≠[] := by
  intro f hf
  unfold refinedFaces spliced RoomSplice.expandBook at hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  cases d with
  | nil => exact (hNE _ hd rfl).elim
  | cons q qs => simp [RoomSplice.expandWord]

end
end Kuratowski.Rotation.NativeLanes

#print axioms Kuratowski.Rotation.NativeLanes.connected_subdivision
#print axioms Kuratowski.Rotation.NativeLanes.graph_loopless
#print axioms Kuratowski.Rotation.NativeLanes.refinedFaces_nonempty

