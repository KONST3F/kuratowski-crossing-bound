import TwoSumNativeBooks
import Mathlib.Data.List.Perm.Basic

/-! The seam rotation is a physical native dart rotation on the sum
graph, with no virtual edge or dangling occurrence in its final drawing. -/
namespace Kuratowski.Rotation.TwoSum
open SpanningExtraction
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
variable {G : Graph (Bool⊕A) E} {H : Graph (Bool⊕B) F}

abbrev AllDart (E F : Type) [Fintype E] [Fintype F] :=
  Dart (Finset.univ : Finset (E⊕F))
abbrev allEdges (E F : Type) [Fintype E] [Fintype F] :
    List (Finset.univ : Finset (E⊕F)) := (Finset.univ : Finset (Finset.univ : Finset (E⊕F))).toList

def drawLeft (d : E×Bool) : AllDart E F :=
  (⟨.inl d.1,Finset.mem_univ _⟩,d.2)

def drawRight (d : F×Bool) : AllDart E F :=
  (⟨.inr d.1,Finset.mem_univ _⟩,d.2)

def tag : AllDart E F ↪ Marked E F :=
  ⟨fun d => Sum.elim (fun e => realLeft (e,d.2)) (fun f => realRight (f,d.2)) d.1.val,
    by
      intro p q hh
      rcases p with ⟨⟨p|p,_⟩,b⟩ <;> rcases q with ⟨⟨q|q,_⟩,c⟩ <;>
        simp only [realLeft,realRight,realSide,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,
          Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,Option.some.injEq] at hh
      all_goals rcases hh with ⟨rfl,rfl⟩; rfl⟩

@[simp] theorem tag_left (p : E×Bool) : tag (drawLeft p : AllDart E F)=realLeft p := rfl
@[simp] theorem tag_right (p : F×Bool) : tag (drawRight p : AllDart E F)=realRight p := rfl

theorem drawLeft_inj : Function.Injective (drawLeft : E×Bool → AllDart E F) := by
  intro p q h
  exact Prod.ext (Sum.inl.inj (congrArg (fun d : AllDart E F => d.1.val) h)) (congrArg (fun d : AllDart E F => d.2) h)

theorem drawRight_inj : Function.Injective (drawRight : F×Bool → AllDart E F) := by
  intro p q h
  exact Prod.ext (Sum.inr.inj (congrArg (fun d : AllDart E F => d.1.val) h)) (congrArg (fun d : AllDart E F => d.2) h)

theorem left_not_right (p : E×Bool) (q : F×Bool) :
    (drawLeft p : AllDart E F)≠drawRight q :=
  fun h => Sum.inl_ne_inr (congrArg (fun d : AllDart E F => d.1.val) h)

omit [Fintype A] [Fintype B] in
@[simp] theorem owner_left (p : E×Bool) :
    dartVertex (graph G H) (drawLeft p)=leftVertex (A:=A) (B:=B) (owner G p) := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype A] [Fintype B] in
@[simp] theorem owner_right (p : F×Bool) :
    dartVertex (graph G H) (drawRight p)=rightVertex (A:=A) (B:=B) (owner H p) := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

variable (L : Side G) (R : Side H)

def word (v : SumVert A B) : List (AllDart E F) :=
  match v with
  | .inl b => (R.pole b).map drawRight ++ (L.pole b).map drawLeft
  | .inr (.inl a) => (L.inner a).map drawLeft
  | .inr (.inr b) => (R.inner b).map drawRight

theorem word_nd (v : SumVert A B) : (word L R v).Nodup := by
  rcases v with b | (a|b)
  · apply List.nodup_append.mpr
    refine ⟨(R.words (.inl b)).1.map drawRight_inj,(L.words (.inl b)).1.map drawLeft_inj,?_⟩
    intro x h y hy he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact left_not_right q p he.symm
  · exact (L.words (.inr a)).1.map drawLeft_inj
  · exact (R.words (.inr b)).1.map drawRight_inj

theorem word_ne (v : SumVert A B) : word L R v≠[] := by
  rcases v with v | (a|b)
  · have H := (L.words (.inl v)).2
    simpa [word] using (fun h => H h.2 : ¬(R.pole v=[] ∧ L.pole v=[]))
  · simpa [word] using (L.words (.inr a)).2
  · simpa [word] using (R.words (.inr b)).2

private theorem left_mem_right (p : E×Bool) (qs : List (F×Bool)) :
    drawLeft p ∉ qs.map drawRight := by
  intro h
  obtain ⟨q,_,hEq⟩ := List.mem_map.mp h
  exact left_not_right p q hEq.symm

private theorem right_mem_left (p : F×Bool) (qs : List (E×Bool)) :
    drawRight p ∉ qs.map drawLeft := by
  intro h
  obtain ⟨q,_,hEq⟩ := List.mem_map.mp h
  exact left_not_right q p hEq

theorem word_contents_left (v : SumVert A B) (p : E×Bool) :
    drawLeft p ∈ word L R v ↔ dartVertex (graph G H) (drawLeft p)=v := by
  rw [owner_left]
  rcases v with b | (a|b)
  · change (drawLeft p∈(R.pole b).map drawRight++(L.pole b).map drawLeft) ↔ _
    rw [List.mem_append,or_iff_right (left_mem_right p _),List.mem_map_of_injective drawLeft_inj]
    exact (L.contents (.inl b) p).trans ⟨fun h => congrArg (leftVertex (A:=A) (B:=B)) h,fun h => (leftVertex (A:=A) (B:=B)).injective h⟩
  · change (drawLeft p∈(L.inner a).map drawLeft) ↔ _
    rw [List.mem_map_of_injective drawLeft_inj]
    exact (L.contents (.inr a) p).trans ⟨fun h => congrArg (leftVertex (A:=A) (B:=B)) h,fun h => (leftVertex (A:=A) (B:=B)).injective h⟩
  · change drawLeft p∈(R.inner b).map drawRight ↔ _
    have hn : leftVertex (owner G p)≠(.inr (.inr b) : SumVert A B) := by
      cases owner G p <;> simp [leftVertex]
    exact ⟨fun h => (left_mem_right p _ h).elim,fun h => (hn h).elim⟩

theorem word_contents_right (v : SumVert A B) (p : F×Bool) :
    drawRight p ∈ word L R v ↔ dartVertex (graph G H) (drawRight p)=v := by
  rw [owner_right]
  rcases v with b | (a|b)
  · change (drawRight p∈(R.pole b).map drawRight++(L.pole b).map drawLeft) ↔ _
    rw [List.mem_append,or_iff_left (right_mem_left p _),List.mem_map_of_injective drawRight_inj]
    exact (R.contents (.inl b) p).trans ⟨fun h => congrArg (rightVertex (A:=A) (B:=B)) h,fun h => (rightVertex (A:=A) (B:=B)).injective h⟩
  · change drawRight p∈(L.inner a).map drawLeft ↔ _
    have hn : rightVertex (owner H p)≠(.inr (.inl a) : SumVert A B) := by
      cases owner H p <;> simp [rightVertex]
    exact ⟨fun h => (right_mem_left p _ h).elim,fun h => (hn h).elim⟩
  · change (drawRight p∈(R.inner b).map drawRight) ↔ _
    rw [List.mem_map_of_injective drawRight_inj]
    exact (R.contents (.inr b) p).trans ⟨fun h => congrArg (rightVertex (A:=A) (B:=B)) h,fun h => (rightVertex (A:=A) (B:=B)).injective h⟩

def rotation : DartRotation (graph G H) Finset.univ where
  word := word L R
  nodup := word_nd L R
  nonempty := word_ne L R
  contents v d := by
    rcases d with ⟨⟨e|f,_⟩,b⟩
    · exact word_contents_left L R v (e,b)
    · exact word_contents_right L R v (f,b)

def faces : FaceBook (AllDart E F) :=
  (R.one.map drawRight++L.zero.map drawLeft)::
  (R.zero.map drawRight++L.one.map drawLeft)::
    (L.residual.map (List.map drawLeft)++R.residual.map (List.map drawRight))

theorem face_tag : (faces L R).map (List.map tag)=markedFaces L R := by
  simp [faces,markedFaces,List.map_map,Function.comp_def]

def vertexOrder : List (SumVert A B) :=
  [.inl false,.inl true]++(Finset.univ.toList : List A).map (fun a => .inr (.inl a))++
    (Finset.univ.toList : List B).map (fun b => .inr (.inr b))

private theorem vertexOrder_nd : (vertexOrder (A:=A) (B:=B)).Nodup := by
  have ha : Function.Injective (fun a : A => (Sum.inr (Sum.inl a) : SumVert A B)) :=
    fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hb : Function.Injective (fun b : B => (Sum.inr (Sum.inr b) : SumVert A B)) :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  unfold vertexOrder
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨by simp,(Finset.nodup_toList _).map ha,?_⟩,
    (Finset.nodup_toList _).map hb,?_⟩
  · intro l hl z hz h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    simp at hl
    rcases hl with rfl|rfl <;> cases h
  · intro l hl z hz h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hl with hp|hp
    · simp at hp
      rcases hp with rfl|rfl <;> cases h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      cases h

theorem vertexOrder_perm :
    (Finset.univ.toList : List (SumVert A B)).Perm vertexOrder := by
  apply nodup_perm_same_members _ _ (Finset.nodup_toList _) vertexOrder_nd
  intro v
  rcases v with b | (a|b)
  · cases b <;> simp [vertexOrder]
  · simp [vertexOrder]
  · simp [vertexOrder]

theorem vertex_tag :
    ((rotation L R).initial.map (List.map tag)).Perm (markedVertices L R) := by
  have h := (vertexOrder_perm (A:=A) (B:=B)).map (fun v => (word L R v).map tag)
  unfold DartRotation.initial
  rw [List.map_map]
  change ((Finset.univ.toList : List (SumVert A B)).map (fun v => (word L R v).map tag)).Perm _
  apply h.trans
  rw [show vertexOrder.map (fun v => (word L R v).map tag)=markedVertices L R from by
    simp [vertexOrder,markedVertices,word,List.map_map,Function.comp_def]]

def dartFlip (p : AllDart E F) : AllDart E F := (p.1,!p.2)

theorem tag_mate (p : AllDart E F) : m (tag p)=tag (dartFlip p) := by
  rcases p with ⟨⟨e|f,_⟩,b⟩ <;> cases b <;> rfl

theorem complete_mate (p : AllDart E F) : treeMate (ribbons (allEdges E F)) p=dartFlip p := by
  obtain ⟨e,b⟩ := p
  have h := DartRotation.ribbons_nodup_darts (allEdges E F) (Finset.nodup_toList _)
  have hM : ((e,false),(e,true))∈ribbons (allEdges E F) :=
    List.mem_map.mpr ⟨e,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  cases b
  · exact treeMate_left_of_mem h hM
  · exact treeMate_right_of_mem h hM

theorem native_book :
    (weave (ribbons (allEdges E F)) (faceArcs (rotation L R).initial)).Perm
      (faceArcs (faces L R)) := by
  obtain ⟨h,_,_⟩ := glued_marked_books L R
  have p := ((vertex_tag L R).flatMap_right cycleArcs).map (mapSource m)
  have h' := p.trans h
  change ((faceArcs ((rotation L R).initial.map (List.map tag))).map (mapSource m)).Perm
    (faceArcs (markedFaces L R)) at h'
  rw [←face_tag L R,faceArcs_map,faceArcs_map,List.map_map] at h'
  rw [weave_is_treeMate]
  apply (List.map_perm_map_iff (f:=pairMap tag) (fun u v h => Prod.ext
    (tag.injective (congrArg (fun d : Marked E F×Marked E F => d.1) h))
    (tag.injective (congrArg (fun d : Marked E F×Marked E F => d.2) h)))).mp
  rw [List.map_map]
  have he : mapSource m ∘ pairMap tag =
      pairMap tag ∘ mapSource (treeMate (ribbons (allEdges E F))) := by
    funext p
    exact Prod.ext ((tag_mate p.1).trans (congrArg tag (complete_mate p.1).symm)) rfl
  rwa [he] at h'

theorem native_euler :
    (faces L R).length+(rotation L R).initial.length=(ribbons (allEdges E F)).length+2 := by
  obtain ⟨_,_,h⟩ := glued_marked_books L R
  have hv := (vertex_tag L R).length_eq
  have hf := congrArg List.length (face_tag L R)
  rw [List.length_map] at hv hf
  rw [hv,hf]
  simpa only [ribbons,List.length_map,allEdges,Finset.length_toList,Finset.card_univ,Fintype.card_coe] using h

theorem native_face_nonempty : ∀ f∈faces L R,f≠[] := by
  obtain ⟨_,hF,_⟩ := glued_marked_books L R
  intro f hf he
  have hm : f.map tag∈markedFaces L R := (face_tag L R) ▸ List.mem_map_of_mem hf
  exact hF _ hm (congrArg (List.map tag) he)

omit [Fintype A] [Fintype B] [Fintype E] [Fintype F] in
theorem loopless (hG : G.Loopless) (hH : H.Loopless) : (graph G H).Loopless := by
  intro e he
  rcases e with e|e
  · exact hG e (leftVertex.injective he)
  · exact hH e (rightVertex.injective he)

include L R in
/-- With native connectivity of the welded edge set, the sewn rotation
is realized by a proper polygonal drawing with no crossing. -/
theorem drawing (hG : G.Loopless) (hH : H.Loopless)
    (hConn : ∀ a b,VertexReach (graph G H) (allEdges E F) a b) :
    ∃ P : PL.Drawing (graph G H) Finset.univ,P.crossings=0 :=
  Native.native_drawing_of_euler₂ (rotation L R) _ (Finset.nodup_toList _)
    (fun e => Finset.mem_toList.mpr (Finset.mem_univ e)) hConn (loopless hG hH)
    (faces L R) (native_face_nonempty L R) (native_book L R) (native_euler L R)

#print axioms rotation
#print axioms native_book
#print axioms drawing
end
end Kuratowski.Rotation.TwoSum
