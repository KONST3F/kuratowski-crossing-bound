import TwoSumNativeBase

namespace Kuratowski.Rotation.TwoSum
open TwoSumBook DartDeletion
open scoped Classical
noncomputable section

variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
variable {G : Graph (Bool⊕A) E} {H : Graph (Bool⊕B) F}
variable (L : Side G) (R : Side H)

private theorem flat_map_book {α β : Type} (f : α→β) (Q : FaceBook α) :
    (Q.map (List.map f)).flatten=Q.flatten.map f := by
  induction Q with
  | nil => rfl
  | cons w rs ih =>
    change w.map f ++ (rs.map (List.map f)).flatten=(w++rs.flatten).map f
    rw [ih,List.map_append]

private theorem disjoint_book {α β : Type} (L : FaceBook α) (R : FaceBook β)
    (hL : L.flatten.Nodup) (hR : R.flatten.Nodup) :
    ((L.map (List.map Sum.inl)++R.map (List.map Sum.inr)).flatten : List (α⊕β)).Nodup := by
  rw [List.flatten_append,flat_map_book,flat_map_book]
  apply List.nodup_append.mpr
  refine ⟨hL.map Sum.inl_injective,hR.map Sum.inr_injective,?_⟩
  intro l hl r hr h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
  cases h

omit [Fintype E] [Fintype F] in
private theorem has_tail_sideQuad (P Q : List (RealDart E)) (U V : List (RealDart F))
    (l : FaceBook (RealDart E)) (r : FaceBook (RealDart F))
    (hp : P≠[]) (hq : Q≠[]) (hu : U≠[]) (hv : V≠[])
    (hl : ∀ w∈l,w≠[]) (hr : ∀ w∈r,w≠[]) : (sideQuad P Q U V l r).HasTails := by
  intro w hw
  change w∈[P.map realLeft,Q.map realLeft,U.map realRight,V.map realRight]++
    (l.map (List.map realLeft)++r.map (List.map realRight)) at hw
  rcases List.mem_append.mp hw with hx|hx
  · have H := List.mem_cons.mp hx
    rcases H with rfl|hx
    · simpa using hp
    rcases List.mem_cons.mp hx with rfl|hx
    · simpa using hq
    rcases List.mem_cons.mp hx with rfl|hx
    · simpa using hu
    have H := List.mem_singleton.mp hx
    subst w
    simpa using hv
  · rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      simpa using hl v hv
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      simpa using hr v hv

def markedVertices : FaceBook (Marked E F) :=
  ((R.pole false).map realRight++(L.pole false).map realLeft)::
  ((R.pole true).map realRight++(L.pole true).map realLeft)::
    ((Finset.univ.toList : List A).map (fun v => (L.inner v).map realLeft) ++
      (Finset.univ.toList : List B).map (fun v => (R.inner v).map realRight))

def markedFaces : FaceBook (Marked E F) :=
  (R.one.map realRight++L.zero.map realLeft)::
  (R.zero.map realRight++L.one.map realLeft)::
    (L.residual.map (List.map realLeft)++R.residual.map (List.map realRight))

theorem glued_marked_books :
    ((faceArcs (markedVertices L R)).map (mapSource m)).Perm (faceArcs (markedFaces L R)) ∧
    (∀ f∈markedFaces L R,f≠[]) ∧
    (markedFaces L R).length+(markedVertices L R).length=Fintype.card (E⊕F)+2 := by
  let a := lm E F false
  let b := lm E F true
  let c := rm E F false
  let d := rm E F true
  let W := vertexQuad L R
  let T := faceQuad L R
  let s : Marked E F→Marked E F := Sum.elim (Sum.inl ∘ sideFlip) (Sum.inr ∘ sideFlip)
  have wp := vertexQuad_perm L R
  have fp := faceQuad_perm L R
  have wn : (W.old a b c d).flatten.Nodup :=
    wp.flatten.nodup_iff.mp (disjoint_book _ _ L.Vnodup R.Vnodup)
  have fn : (T.old a b c d).flatten.Nodup :=
    fp.flatten.nodup_iff.mp (disjoint_book _ _ L.Fnodup R.Fnodup)
  have hl := rel_map (Sum.inl : SideDart E→Marked E F) sideFlip s (fun _ => rfl)
    L.vert L.face L.relation
  have hr := rel_map (Sum.inr : SideDart F→Marked E F) sideFlip s (fun _ => rfl)
    R.vert R.face R.relation
  have he := hl.append hr
  rw [←List.map_append,←faceArcs_append,←faceArcs_append] at he
  have ho : ((faceArcs (W.old a b c d)).map (mapSource s)).Perm (faceArcs (T.old a b c d)) :=
    ((wp.flatMap_right cycleArcs).map _).symm.trans (he.trans (fp.flatMap_right cycleArcs))
  have hs : s=(fun x => cross a c b d (m x)) :=
    funext fun p => (m_with_virtual p).symm
  rw [hs] at ho
  have wt : W.HasTails := by
    apply has_tail_sideQuad _ _ _ _ _ _ (L.words (.inl false)).2 (L.words (.inl true)).2
      (R.words (.inl false)).2 (R.words (.inl true)).2
    · intro w hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      exact (L.words (.inr v)).2
    · intro w hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      exact (R.words (.inr v)).2
  have ft : T.HasTails :=
    has_tail_sideQuad _ _ _ _ _ _ L.faces_nonempty.1 L.faces_nonempty.2.1
      R.faces_nonempty.1 R.faces_nonempty.2.1 L.faces_nonempty.2.2 R.faces_nonempty.2.2
  obtain ⟨hB,_,hF,hVn,hFn⟩ := two_sum_rel W T a b c d m wn fn wt ft m_fixes_all ho
  have hWclean : CutAll (marks a b c d) (W.joined a b c d)=markedVertices L R := by
    rw [erase_joined W a b c d (clear_of_nodup W a b c d wn).2]
    simp [W,vertexQuad,sideQuad,markedVertices,List.map_map,Function.comp_def]
  have hTclean : CutAll (marks a b c d) (T.revLast.joined a b d c)=markedFaces L R := by
    have pm : (marks a b c d).Perm (marks a b d c) := ((List.Perm.swap d c []).cons b).cons a
    have hn' : (T.revLast.old a b d c).flatten.Nodup := by
      have hh : (T.old a b c d).Perm (T.revLast.old a b d c) := by
        exact ((List.Perm.swap (d::T.D) (c::T.C) T.rest).cons _).cons _
      exact hh.flatten.nodup_iff.mp fn
    have hc := (clear_of_nodup T.revLast a b d c hn').2
    have eq : CutAll (marks a b c d) (T.revLast.joined a b d c)=
        CutAll (marks a b d c) (T.revLast.joined a b d c) := by
      rw [cutAll_eq,cutAll_eq]
      apply List.map_congr_left
      intro w hw
      apply List.filter_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      have hEq : x∈marks a b c d ↔ x∈marks a b d c := pm.mem_iff
      simpa only [decide_eq_true_eq] using not_congr hEq
    rw [eq,erase_joined T.revLast a b d c hc]
    rfl
  rw [hWclean,hTclean] at hB
  rw [hTclean] at hF hFn
  rw [hWclean] at hVn
  have wlen : L.vert.length+R.vert.length=(W.old a b c d).length := by
    simpa only [List.length_append,List.length_map] using wp.length_eq
  have flen : L.face.length+R.face.length=(T.old a b c d).length := by
    simpa only [List.length_append,List.length_map] using fp.length_eq
  refine ⟨hB,hF,?_⟩
  rw [Fintype.card_sum]
  have el : L.face.length+L.vert.length=Fintype.card E+3 := L.euler
  have er : R.face.length+R.vert.length=Fintype.card F+3 := R.euler
  omega

#print axioms glued_marked_books
end
end Kuratowski.Rotation.TwoSum
