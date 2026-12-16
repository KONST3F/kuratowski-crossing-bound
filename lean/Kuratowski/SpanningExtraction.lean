import Kuratowski.NativeChambers

/-! Any connected finite dart book admits a retained spanning ribbon
list. No embedding or hand-picked spanning tree is an input.
The minimal sublist proof is purely finite; joins retain all ports. -/
namespace Kuratowski.Rotation.SpanningExtraction
open Classical
noncomputable section
variable {α : Type}

def Connected (W : FaceBook α) (ps : List (α×α)) : Prop :=
  ∀ a∈W.flatten,∀ b∈W.flatten,ForestReach W ps a b

private theorem reach_replace {W : FaceBook α} {ps qs : List (α×α)}
    (h : ∀ p∈ps,ForestReach W qs p.1 p.2)
    {a b : α} (r : ForestReach W ps a b) : ForestReach W qs a b := by
  induction r with
  | refl a => exact .refl a
  | vertex hs => exact .vertex hs
  | edge he => exact h _ he
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

private theorem sublist_complement {β : Type} {T A : List β} (h : T.Sublist A) :
    ∃ R,(T++R).Perm A := by
  induction h with
  | slnil => exact ⟨[],List.Perm.refl _⟩
  | cons a _ ih =>
    obtain ⟨R,H⟩ := ih
    exact ⟨a::R,List.perm_middle.trans (H.cons a)⟩
  | cons_cons a _ ih =>
    obtain ⟨R,H⟩ := ih
    exact ⟨R,H.cons a⟩

variable [DecidableEq α]

/-- Minimize the number of selected ribbon IDs among connected
sublists. If a selected ribbon could be bypassed using the other
selected ribbons, the strictly shorter list would still connect all
darts, a contradiction. -/
theorem connected_spanning_sublist (W : FaceBook α) (A : List (α×α)) (hC : Connected W A) :
    ∃ T R,(T++R).Perm A ∧ Connected W T ∧ AcyclicBook W T := by
  let P (n : ℕ) := ∃ T : List (α×α), T.Sublist A ∧ T.length=n ∧ Connected W T
  have E : ∃ n,P n := ⟨A.length,A,List.Sublist.refl A,rfl,hC⟩
  obtain ⟨T,hT,hLen,hConn⟩ := Nat.find_spec E
  obtain ⟨R,hR⟩ := sublist_complement hT
  refine ⟨T,R,hR,hConn,?_⟩
  intro p hp hRoute
  let U := T.filter (fun q => decide (q≠p))
  have hs : U.Sublist T := List.filter_sublist
  have hup : p∉U := by simp [U]
  have hlt : U.length < T.length := by
    have H := hs.length_le
    by_contra hn
    have he : T=U := (hs.eq_of_length (by omega)).symm
    exact hup (he ▸ hp)
  have hc : Connected W U := by
    intro a ha b hb
    apply reach_replace _ (hConn a ha b hb)
    intro q hq
    by_cases h : q=p
    · exact h.symm ▸ hRoute
    · exact .edge (List.mem_filter.mpr ⟨hq,decide_eq_true h⟩)
  have H := Nat.find_min' E (m:=U.length) ⟨U,hs.trans hT,rfl,hc⟩
  omega

omit [DecidableEq α] in
private theorem same_trans {W : FaceBook α} (hN : W.flatten.Nodup) {a b c : α}
    (h : SameWord W a b) (h' : SameWord W b c) : SameWord W a c := by
  obtain ⟨w,hw,ha,hb⟩ := h
  obtain ⟨v,hv,hB,hc⟩ := h'
  have he := shared_dart_same_face W w v b hN hw hv hb hB
  exact ⟨w,hw,ha,he.symm ▸ hc⟩

omit [DecidableEq α] in
private theorem merged_keeps_words {W W' : FaceBook α} {a b : α} (j : VertexJoin a b W W')
    (w : List α) (h : w∈W) : ∃ v∈W',∀ d∈w,d∈v := by
  rw [j.merged]
  have keepA : ∀ x∈j.first.original, x ∈ a :: (j.second.tail++b::j.first.tail) := by
    intro x h
    rcases List.mem_cons.mp (j.first.rotated_perm.mem_iff.mp h) with (rfl|h)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have keepB : ∀ x∈j.second.original, x ∈ a :: (j.second.tail++b::j.first.tail) := by
    intro x h
    rcases List.mem_cons.mp (j.second.rotated_perm.mem_iff.mp h) with (rfl|h)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  rcases List.mem_cons.mp (j.first.extracted.mem_iff.mp h) with (rfl|h)
  · exact ⟨_,List.mem_cons_self,keepA⟩
  rcases List.mem_cons.mp (j.second.extracted.mem_iff.mp h) with (rfl|h)
  · exact ⟨_,List.mem_cons_self,keepB⟩
  · exact ⟨w,List.mem_cons_of_mem _ h,fun _ h => h⟩

omit [DecidableEq α] in
private theorem same_after_join {W W' : FaceBook α} {a b c d : α} (j : VertexJoin a b W W')
    (h : SameWord W c d) : SameWord W' c d := by
  obtain ⟨w,hw,hc,hd⟩ := h
  obtain ⟨v,hv,H⟩ := merged_keeps_words j w hw
  exact ⟨v,hv,H _ hc,H _ hd⟩

omit [DecidableEq α] in
private theorem joining_pair_after {W W' : FaceBook α} {a b : α} (j : VertexJoin a b W W') :
    SameWord W' a b := by
  rw [SameWord,j.merged]
  exact ⟨_,List.mem_cons_self,List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩

omit [DecidableEq α] in
private theorem same_after_log {W W' : FaceBook α} {a b : α} {T : List (α×α)}
    (J : JoinLog W T W') (h : SameWord W a b) : SameWord W' a b := by
  induction J with
  | nil _ => exact h
  | cons j jr ih => exact ih (same_after_join j h)

omit [DecidableEq α] in
private theorem edge_after_log {W W' : FaceBook α} {a b : α} {T : List (α×α)}
    (J : JoinLog W T W') (h : (a,b)∈T) : SameWord W' a b := by
  induction J with
  | nil _ => cases h
  | cons j jr ih =>
    rcases List.mem_cons.mp h with (he|h)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact same_after_log jr (joining_pair_after j)
    · exact ih h

omit [DecidableEq α] in
private theorem reach_after_log {W W' : FaceBook α} {T : List (α×α)} (J : JoinLog W T W')
    (hN : W'.flatten.Nodup) {a b : α} (R : ForestReach W T a b) :
    a=b ∨ SameWord W' a b := by
  induction R with
  | refl a => exact Or.inl rfl
  | vertex he => exact Or.inr (same_after_log J he)
  | edge he => exact Or.inr (edge_after_log J he)
  | symm _ ih =>
    rcases ih with (rfl|⟨w,hw,ha,hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w,hw,hb,ha⟩
  | trans _ _ ih ih' =>
    rcases ih with (rfl|h) <;> rcases ih' with (rfl|h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (same_trans hN h h')

omit [DecidableEq α] in
private theorem book_length_one {W : FaceBook α} (hU : W≠[]) (hN : W.flatten.Nodup)
    (hNE : ∀ w∈W,w≠[])
    (hC : ∀ a∈W.flatten,∀ b∈W.flatten,a=b ∨ SameWord W a b) : W.length=1 := by
  cases W with
  | nil => exact (hU rfl).elim
  | cons w ws =>
    cases ws with
    | nil => rfl
    | cons v vs =>
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hNE w List.mem_cons_self)
      have hv : v∈w::v::vs := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (hNE v hv)
      have H := List.nodup_append.mp hN
      have hbFlat : b∈(v::vs).flatten := List.mem_append.mpr (Or.inl hb)
      rcases hC a (List.mem_append_left _ ha) b (List.mem_append_right _ hbFlat) with (h|⟨s,hs,hA,hB⟩)
      · exact (H.2.2 _ ha _ hbFlat h).elim
      · have he := shared_dart_same_face _ w s a hN List.mem_cons_self hs ha hA
        exact (H.2.2 b (he.symm ▸ hB) b hbFlat rfl).elim

/-- Exact general spanning selection accepted by the Euler realizer. -/
theorem spanning_ribbons (W : FaceBook α) (A : List (α×α)) (hW : W≠[])
    (hN : W.flatten.Nodup) (hNE : ∀ w∈W,w≠[])
    (hD : (pairedDarts A).Nodup) (hP : admissiblePairs W.flatten A)
    (hC : Connected W A) : ∃ T R,(T++R).Perm A ∧ AcyclicBook W T ∧ W.length=T.length+1 := by
  obtain ⟨T,R,hA,hConn,hAcyc⟩ := connected_spanning_sublist W A hC
  have hT : T.Nodup := (List.nodup_append.mp (hA.nodup_iff.mpr (pairedDarts_nodup_pairs A hD))).1
  obtain ⟨S,hJ,hArc,hF,hSN,hSNE,hSL⟩ := spool_fresh_forest W W [] T hN hNE
    (fun p hp => hP _ (hA.mem_iff.mp (List.mem_append_left _ hp)))
    (fun _ _ h => ForestReach.vertex h) (acyclicBook_fresh W T hT hAcyc)
  have hS : S≠[] := by
    intro he
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hW
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hNE w hw)
    have hF' := hF.mem_iff.mp (List.mem_flatten.mpr ⟨w,hw,ha⟩)
    simp [he] at hF'
  have hOne := book_length_one hS hSN hSNE
    (fun a ha b hb => reach_after_log hJ hSN (hConn a (hF.mem_iff.mpr ha) b (hF.mem_iff.mpr hb)))
  exact ⟨T,R,hA,hAcyc,by omega⟩

section Actual
variable {V E : Type} [Fintype V] {G : Graph V E} {F : Finset E}

def VertexReach (G : Graph V E) (es : List F) (v w : V) : Prop :=
  Relation.EqvGen (fun v w => ∃ e∈es,G.Joins e.val v w) v w

namespace Native
variable (D : Rotation.DartRotation G F)

private theorem same_of_owner {a b : Rotation.Dart F} (h : dartVertex G a=dartVertex G b) :
    SameWord D.initial a b :=
  ⟨_,D.mem_initial_word _,(D.contents _ _).mpr rfl,(D.contents _ _).mpr h.symm⟩

private theorem reach_of_vertex (es : List F) {v w : V} (h : VertexReach G es v w) :
    ∀ a b : Rotation.Dart F, dartVertex G a=v → dartVertex G b=w →
      ForestReach D.initial (ribbons es) a b := by
  induction h with
  | refl x =>
    intro a b ha hb
    exact .vertex (same_of_owner D (ha.trans hb.symm))
  | rel v w h =>
    obtain ⟨e,he,hJ⟩ := h
    intro a b ha hb
    have H : ForestReach D.initial (ribbons es) (e,false) (e,true) :=
      .edge (List.mem_map.mpr ⟨e,he,rfl⟩)
    rcases hJ with (h|h)
    · have h₁ : dartVertex G (⟨e,false⟩ : Rotation.Dart F)=v := congrArg Prod.fst h
      have h₂ : dartVertex G (⟨e,true⟩ : Rotation.Dart F)=w := congrArg Prod.snd h
      exact (ForestReach.vertex (same_of_owner D (ha.trans h₁.symm))).trans (H.trans
        (ForestReach.vertex (same_of_owner D (h₂.trans hb.symm))))
    · have h₁ : dartVertex G (⟨e,false⟩ : Rotation.Dart F)=w := congrArg Prod.fst h
      have h₂ : dartVertex G (⟨e,true⟩ : Rotation.Dart F)=v := congrArg Prod.snd h
      exact (ForestReach.vertex (same_of_owner D (ha.trans h₂.symm))).trans (H.symm.trans
        (ForestReach.vertex (same_of_owner D (h₁.trans hb.symm))))
  | symm v w h ih =>
    intro a b ha hb
    exact (ih b a hb ha).symm
  | trans v w z hw hz ih ih' =>
    intro a b ha hb
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (D.nonempty w)
    have hP := (D.contents w p).mp hp
    exact (ih a p ha hP).trans (ih' p b hP hb)

theorem connected_from_native (es : List F) (hConn : ∀ v w : V,VertexReach G es v w) :
    Connected D.initial (ribbons es) := by
  intro a ha b hb
  exact reach_of_vertex D es (hConn _ _) a b rfl rfl

variable [DecidableEq E]

omit [DecidableEq E] in
private theorem initial_ne [Nonempty V] : D.initial≠[] := by
  intro he
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have := D.mem_initial_word v
  simp [he] at this

omit [DecidableEq E] in
private theorem extract_identifications (A : List (Rotation.Dart F×Rotation.Dart F))
    (es : List F) (hA : ∀ p∈A,p∈ribbons es) :
    ribbons (A.map (fun p => p.1.1))=A := by
  unfold ribbons
  rw [List.map_map]
  calc
    _ = A.map id := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (hA p hp)
      rfl
    _ = _ := List.map_id _

/-- A connected native finite rotation with genuine nonempty face
cycles and Euler 2 yields precisely the retained EulerBook and graph
dart input used by inverse planarization. The forest is derived. -/
theorem native_euler_book [Nonempty V] (es : List F) (hEN : es.Nodup) (hE : ∀ e : F, e∈es)
    (hConn : ∀ v w : V,VertexReach G es v w) (faces : FaceBook (Rotation.Dart F))
    (hNE : ∀ f∈faces,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs faces))
    (hEuler : faces.length+D.initial.length=(ribbons es).length+2) :
    ∃ ts cs, (ts++cs).Perm es ∧ (∀ e : F,e∈ts++cs) ∧
      ∃ Q : EulerBook D.initial (ribbons ts) (ribbons cs),Q.faces=faces := by
  obtain ⟨T,R,hPerm,hNo,hSize⟩ := spanning_ribbons D.initial (ribbons es) (initial_ne D)
    D.initial_nodup D.initial_nonempty_words (Rotation.DartRotation.ribbons_nodup_darts es hEN)
    (D.admissible_ribbons es) (connected_from_native D es hConn)
  let ts := T.map (fun p => p.1.1)
  let cs := R.map (fun p => p.1.1)
  have hTR : ribbons ts=T := extract_identifications T es
    (fun p hp => hPerm.mem_iff.mp (List.mem_append_left _ hp))
  have hCS : ribbons cs=R := extract_identifications R es
    (fun p hp => hPerm.mem_iff.mp (List.mem_append_right _ hp))
  have ht := hPerm.map (fun p => p.1.1)
  have hEId : (ts++cs).Perm es := by
    simpa only [ts,cs,List.map_append,ribbons,List.map_map,Function.comp_def,dartPair,List.map_id_fun',id_eq] using ht
  have hP : (ribbons ts++ribbons cs).Perm (ribbons es) := by simpa only [hTR,hCS] using hPerm
  have hPn := Rotation.DartRotation.ribbons_nodup_darts (ts++cs) (hEId.nodup_iff.mpr hEN)
  rw [Rotation.DartRotation.ribbons_append] at hPn
  have hArc := hBook
  rw [← weave_disjoint_perm hP hPn] at hArc
  have hND : faces.flatten.Nodup := by
    have H := hBook
    rw [weave_is_treeMate] at H
    exact (same_darts_of_src_perm _ _ _ H).nodup_iff.mp D.initial_nodup
  have hEuler' : faces.length+D.initial.length=(ribbons ts++ribbons cs).length+2 := by rw [hP.length_eq]; exact hEuler
  have hPAd := D.admissible_ribbons (ts++cs)
  rw [Rotation.DartRotation.ribbons_append] at hPAd
  refine ⟨ts,cs,hEId,fun e => hEId.mem_iff.mpr (hE e),?_⟩
  exact ⟨{
    wordNodup := D.initial_nodup
    words_nonempty := D.initial_nonempty_words
    ribbons_nodup := hPn
    ends_admissible := hPAd
    cycle_free_tree := hTR.symm ▸ hNo
    spanning_count := hTR.symm ▸ hSize
    faces := faces
    faces_nodup := hND
    faces_nonempty := hNE
    successor_rel := hArc
    euler_two := hEuler'
  },rfl⟩

/-- Ordinary native connectivity, exact cyclic incidence and Euler 2
suffice for a real crossing-free PL drawing (no chosen forest or
embedding is an input). -/
theorem native_drawing_of_euler₂ [Nonempty V] (es : List F) (hEN : es.Nodup)
    (hE : ∀ e : F,e∈es) (hConn : ∀ v w : V,VertexReach G es v w) (hL : G.Loopless)
    (faces : FaceBook (Rotation.Dart F)) (hNE : ∀ f∈faces,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs faces))
    (hEuler : faces.length+D.initial.length=(ribbons es).length+2) :
    ∃ P : PL.Drawing G F,P.crossings=0 := by
  obtain ⟨ts,cs,_,hs,Q,_⟩ := native_euler_book D es hEN hE hConn faces hNE hBook hEuler
  exact (D.graphDarts ts cs hs).drawing_of_euler₂ hL Q.wordNodup Q.words_nonempty Q.ribbons_nodup
    Q.ends_admissible Q.cycle_free_tree Q.spanning_count Q.faces Q.faces_nodup Q.faces_nonempty
    Q.successor_rel Q.euler_two

end Native
end Actual
end
end Kuratowski.Rotation.SpanningExtraction

#print axioms Kuratowski.Rotation.SpanningExtraction.spanning_ribbons
#print axioms Kuratowski.Rotation.SpanningExtraction.Native.native_euler_book
#print axioms Kuratowski.Rotation.SpanningExtraction.Native.native_drawing_of_euler₂

