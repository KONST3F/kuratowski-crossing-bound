import Kuratowski.SpanningExtraction

/-! Any new interior vertex joined by a chamber path to some old
vertex stays in the connected native assembled graph. Together with
the exact room books, this derives the Euler realizer's complete input,
including its own chosen spanning ribbon subset. -/
namespace Kuratowski.Rotation.NativeChambers
open SpanningExtraction Relation RoomSeams NativeChambers.Sections
open Classical
noncomputable section

variable {V E B H : Type} [Fintype V] [Fintype E] [Fintype B] [Fintype H]
variable (G : Graph V E) (C : Graph (V⊕B) H)

abbrev FullEdges (E : Type) [Fintype E] := ↥(Finset.univ : Finset E)

def combined (es : List (FullEdges E)) (hs : List (FullEdges H)) :
    List (FullEdges (E⊕H)) := es.map leftEdge ++ hs.map rightEdge

variable (es : List (FullEdges E)) (hs : List (FullEdges H))

omit [Fintype V] [Fintype B] in
theorem reach_old {v w : V} (h : VertexReach G es v w) :
    VertexReach (extendGraph G C) (combined es hs) (Sum.inl v) (Sum.inl w) := by
  induction h with
  | refl x => exact .refl _
  | rel v w h =>
    obtain ⟨e,he,hJ⟩ := h
    have H : leftEdge e∈combined es hs := List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    apply EqvGen.rel
    refine ⟨leftEdge e,H,?_⟩
    rcases hJ with (h|h)
    · exact Or.inl (congrArg (fun q : V×V => (Sum.inl q.1,Sum.inl q.2)) h)
    · exact Or.inr (congrArg (fun q : V×V => (Sum.inl q.1,Sum.inl q.2)) h)
  | symm v w h ih => exact .symm _ _ ih
  | trans v w z hw hz ih ih' => exact .trans _ _ _ ih ih'

omit [Fintype V] [Fintype B] in
theorem reach_room {v w : V⊕B} (h : VertexReach C hs v w) :
    VertexReach (extendGraph G C) (combined es hs) v w := by
  induction h with
  | refl x => exact .refl _
  | rel v w h =>
    obtain ⟨e,he,hJ⟩ := h
    exact .rel _ _ ⟨rightEdge e,List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩),hJ⟩
  | symm v w h ih => exact .symm _ _ ih
  | trans v w z hw hz ih ih' => exact .trans _ _ _ ih ih'

omit [Fintype V] [Fintype E] [Fintype B] in
theorem room_path_reach {v w : V⊕B} (P : C.Path v w)
    (h : ∀ i : Fin P.length, (⟨P.edge i,Finset.mem_univ _⟩ : FullEdges H)∈hs) :
    VertexReach C hs v w := by
  have H (j : Fin (P.length+1)) : VertexReach C hs v (P.vertex j) := by
    induction j using Fin.induction with
    | zero =>
      rw [P.first]
      exact .refl _
    | succ i ih =>
      exact .trans _ _ _ ih (.rel _ _ ⟨_,h i,P.adjacent i⟩)
  rw [← P.last]
  exact H _

omit [Fintype V] [Fintype B] in
theorem connected_assembly (hC : ∀ v w : V,VertexReach G es v w)
    (hR : ∀ b : B,∃ v : V,VertexReach C hs (Sum.inl v) (Sum.inr b)) :
    ∀ x y,VertexReach (extendGraph G C) (combined es hs) x y := by
  have H (x : V⊕B) : ∃ v : V,VertexReach (extendGraph G C) (combined es hs) (Sum.inl v) x := by
    cases x with
    | inl v => exact ⟨v,.refl _⟩
    | inr b =>
      obtain ⟨v,hv⟩ := hR b
      exact ⟨v,reach_room G C es hs hv⟩
  intro x y
  obtain ⟨u,hu⟩ := H x
  obtain ⟨v,hv⟩ := H y
  exact .trans _ _ _ (.symm _ _ hu) (.trans _ _ _ (reach_old G C es hs (hC u v)) hv)

omit [Fintype V] [Fintype E] [Fintype B] [Fintype H] in
theorem extended_loopless (hG : G.Loopless) (hC : C.Loopless) : (extendGraph G C).Loopless := by
  intro e h
  rcases e with e|e
  · exact hG e (Sum.inl.inj h)
  · exact hC e h

omit [Fintype V] [Fintype B] in
theorem combined_complete (hE : ∀ e : FullEdges E,e∈es) (hH : ∀ h : FullEdges H,h∈hs)
    (f : FullEdges (E⊕H)) : f∈combined es hs := by
  rcases f with ⟨e|f,h⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨e,Finset.mem_univ _⟩,hE _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨f,Finset.mem_univ _⟩,hH _,rfl⟩)

section Books
variable [Nonempty V] [DecidableEq E] [DecidableEq H]
variable (D : Rotation.DartRotation G Finset.univ)
variable (S : Sections D C)

theorem native_assembled_euler (hEN : es.Nodup) (hHN : hs.Nodup)
    (hE : ∀ e : FullEdges E,e∈es) (hH : ∀ h : FullEdges H,h∈hs)
    (hConn : ∀ v w : V,VertexReach G es v w)
    (hAnchors : ∀ b : B,∃ v : V,VertexReach C hs (Sum.inl v) (Sum.inr b))
    (F : FaceBook (FullDart E))
    (hBase : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons es).length+2)
    (rooms : List (Chamber (α:=FullDart (E⊕H))))
    (hBound : rooms.map Chamber.boundary=RoomSplice.expandBook S.add (oldLift F))
    (hInside : (allInterior rooms).Perm S.innerBook)
    (hEdges : (allEdges rooms).Perm (roomRibbons hs))
    (hRealFaces : ∀ f∈allFaces rooms, f≠[]) :
    ∃ ts cs,(ts++cs).Perm (combined es hs) ∧ (∀ e : FullEdges (E⊕H),e∈ts++cs) ∧
      ∃ Q : EulerBook S.rotation.initial (ribbons ts) (ribbons cs),Q.faces=allFaces rooms := by
  obtain ⟨hBook,hEul⟩ := S.native_glue_room_books es hs hEN hHN hE F hBase hEuler rooms hBound hInside hEdges
  exact Native.native_euler_book S.rotation _ (extended_ids_nodup es hs hEN hHN)
    (combined_complete es hs hE hH) (connected_assembly G C es hs hConn hAnchors)
    (allFaces rooms) hRealFaces hBook hEul

end Books
end
end Kuratowski.Rotation.NativeChambers

#print axioms Kuratowski.Rotation.NativeChambers.room_path_reach
#print axioms Kuratowski.Rotation.NativeChambers.connected_assembly
#print axioms Kuratowski.Rotation.NativeChambers.native_assembled_euler

