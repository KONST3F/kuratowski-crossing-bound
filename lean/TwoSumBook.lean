import DartDeletion

/-! Exact cyclic-book surgery at two poles. The four markers are the
physical positions formerly occupied by the two virtual side ribbons. -/
namespace Kuratowski.Rotation.TwoSumBook
open DartDeletion
variable {α : Type} [DecidableEq α]

def marks (a b c d : α) : List α := [a,b,c,d]

structure Quad (α : Type) where
  A : List α
  B : List α
  C : List α
  D : List α
  rest : List (List α)

def Quad.old (Q : Quad α) (a b c d : α) : List (List α) :=
  (a::Q.A)::(b::Q.B)::(c::Q.C)::(d::Q.D)::Q.rest

def Quad.joined (Q : Quad α) (a b c d : α) : List (List α) :=
  (a::(Q.C++c::Q.A))::(b::(Q.D++d::Q.B))::Q.rest

def Quad.revLast (Q : Quad α) : Quad α := ⟨Q.A,Q.B,Q.D,Q.C,Q.rest⟩

def Quad.Clear (Q : Quad α) (M : List α) : Prop :=
  ∀ w∈[Q.A,Q.B,Q.C,Q.D]++Q.rest,∀ x∈w,x∉M

def Quad.HasTails (Q : Quad α) : Prop :=
  ∀ w∈[Q.A,Q.B,Q.C,Q.D]++Q.rest,w≠[]

def cross (a b c d : α) (x : α) : α := swapDart b d (swapDart a c x)

omit [DecidableEq α] in
private theorem distinct (a b c d : α) (h : (marks a b c d).Nodup) :
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
  simp only [marks,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  grind

omit [DecidableEq α] in
theorem clear_of_nodup (Q : Quad α) (a b c d : α) (h : (Q.old a b c d).flatten.Nodup) :
    (marks a b c d).Nodup ∧ Q.Clear (marks a b c d) := by
  let R := Q.A++Q.B++Q.C++Q.D++Q.rest.flatten
  have P₁ : (Q.old a b c d).flatten.Perm (marks a b c d++R) := by
    simpa only [Quad.old,List.flatten_cons,marks,R,List.append_assoc,List.cons_append] using
      marked_prefix_perm a b c d Q.A Q.B Q.C (Q.D++Q.rest.flatten)
  obtain ⟨hm,_,hd⟩ := List.nodup_append.mp (P₁.nodup_iff.mp h)
  refine ⟨hm,?_⟩
  intro w hw x hx hm
  have hh : x∈R := by
    have H := List.mem_flatten.mpr ⟨w,hw,hx⟩
    simpa only [R,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.append_assoc] using H
  exact hd x hm x hh rfl

theorem cross_clear (a b c d x : α) (h : x∉marks a b c d) : cross a b c d x=x := by
  simp only [marks,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rw [cross,swapDart_of_ne _ _ _ h.1 h.2.2.1,swapDart_of_ne _ _ _ h.2.1 h.2.2.2]

private theorem cross_marked (a b c d : α) (h : (marks a b c d).Nodup) :
    cross a b c d a=c ∧ cross a b c d b=d ∧ cross a b c d c=a ∧ cross a b c d d=b := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := distinct a b c d h
  simp [cross,swapDart,hab,had,hbc,hcd,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]

omit [DecidableEq α] in
private theorem mapSource_arc_unchanged (s : α→α) (fs : List (List α))
    (h : ∀ w∈fs,∀ x∈w,s x=x) :
    (faceArcs fs).map (mapSource s)=faceArcs fs := by
  calc
    _ = (faceArcs fs).map id := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨w,hw,he⟩ := List.mem_flatMap.mp hp
      exact Prod.ext (h _ hw _ (mem_cycleArcs he).1) rfl
    _ = _ := List.map_id _

private theorem reorder_four {β : Type} (A B C D : List β) :
    (A++B++C++D).Perm (C++A++D++B) := by
  have h₁ : (A++B++C).Perm (C++A++B) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=A++B) (l₂:=C))
  have h₂ : (C++A++B++D).Perm (C++A++D++B) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=B) (l₂:=D)).append_left (C++A)
  exact (h₁.append_right D).trans h₂

/-- Two local vertex identifications, on disjoint pairs of markers. -/
theorem join_quad (Q : Quad α) (a b c d : α) (h : (marks a b c d).Nodup)
    (hClear : Q.Clear (marks a b c d)) :
    ((faceArcs (Q.old a b c d)).map (mapSource (cross a b c d))).Perm
      (faceArcs (Q.joined a b c d)) := by
  let s := cross a b c d
  have hfix (w : List α) (hw : w∈[Q.A,Q.B,Q.C,Q.D]++Q.rest) (x : α) (hx : x∈w) :
      s x=x := cross_clear a b c d x (hClear _ hw _ hx)
  obtain ⟨ha,hb,hc,hd⟩ := cross_marked a b c d h
  have hA := mapSource_pathArcs s a a Q.A (hfix _ (by simp))
  have hB := mapSource_pathArcs s b b Q.B (hfix _ (by simp))
  have hC := mapSource_pathArcs s c c Q.C (hfix _ (by simp))
  have hD := mapSource_pathArcs s d d Q.D (hfix _ (by simp))
  have ht := mapSource_arc_unchanged s Q.rest (fun w hw => hfix w (List.mem_append_right _ hw))
  change ((faceArcs (Q.old a b c d)).map (mapSource s)).Perm _
  simp only [Quad.old,Quad.joined,faceArcs,List.flatMap_cons,cycleArcs,pathArcs_break,List.map_append] at *
  rw [hA,hB,hC,hD,ht]
  change ((pathArcs _ _ _ ++ (pathArcs _ _ _ ++ (pathArcs _ _ _ ++
    (pathArcs _ _ _ ++ faceArcs Q.rest))))).Perm _
  have hx : s a=c ∧ s b=d ∧ s c=a ∧ s d=b := ⟨ha,hb,hc,hd⟩
  rw [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  simpa only [faceArcs,List.append_assoc] using
    (reorder_four (pathArcs c Q.A a) (pathArcs d Q.B b)
      (pathArcs a Q.C c) (pathArcs b Q.D d)).append_right (faceArcs Q.rest)

private theorem touch_composition (a b c d : α) (h : (marks a b c d).Nodup)
    (m : α→α) (hM : ∀ y∈marks a b c d,∀ x,m x=y ↔ x=y) (x : α) :
    cross a b d c (cross a c b d (m x))=m (cross a b c d x) := by
  have Hq : (marks a c b d).Nodup := by
    exact (((List.Perm.swap c b [d]).cons a).nodup_iff.mp h)
  have Hr : (marks a b d c).Nodup := by
    exact (((List.Perm.swap d c []).cons b).cons a).nodup_iff.mp h
  obtain ⟨p₁,p₂,p₃,p₄⟩ := cross_marked a b c d h
  obtain ⟨q₁,q₂,q₃,q₄⟩ := cross_marked a c b d Hq
  obtain ⟨r₁,r₂,r₃,r₄⟩ := cross_marked a b d c Hr
  have ma : m a=a := (hM a (by simp [marks]) a).mpr rfl
  have mb : m b=b := (hM b (by simp [marks]) b).mpr rfl
  have mc : m c=c := (hM c (by simp [marks]) c).mpr rfl
  have md : m d=d := (hM d (by simp [marks]) d).mpr rfl
  by_cases ha : x=a
  · subst x
    rw [ma,q₁,r₂,p₁,mc]
  by_cases hb : x=b
  · subst x
    rw [mb,q₃,r₁,p₂,md]
  by_cases hc : x=c
  · subst x
    rw [mc,q₂,r₃,p₃,ma]
  by_cases hd : x=d
  · subst x
    rw [md,q₄,r₄,p₄,mb]
  have fa : m x≠a := fun he => ha ((hM a (by simp [marks]) x).mp he)
  have fb : m x≠b := fun he => hb ((hM b (by simp [marks]) x).mp he)
  have fc : m x≠c := fun he => hc ((hM c (by simp [marks]) x).mp he)
  have fd : m x≠d := fun he => hd ((hM d (by simp [marks]) x).mp he)
  simp [cross,swapDart,ha,hb,hc,hd,fa,fb,fc,fd]

omit [DecidableEq α] in
private theorem lastSwap_perm (Q : Quad α) (a b c d : α) :
    (Q.old a b c d).Perm (Q.revLast.old a b d c) := by
  unfold Quad.old Quad.revLast
  exact ((List.Perm.swap (d::Q.D) (c::Q.C) Q.rest).cons _).cons _

/-- The vertex pairs are (a,c),(b,d), but the seam face pairs are
(a,d),(b,c). The same actual unmarked ribbon involution works after gluing. -/
theorem two_sum_with_marks (W F : Quad α) (a b c d : α) (m : α→α)
    (hW : (W.old a b c d).flatten.Nodup) (hF : (F.old a b c d).flatten.Nodup)
    (hM : ∀ y∈marks a b c d,∀ x,m x=y ↔ x=y)
    (h : ((faceArcs (W.old a b c d)).map (mapSource (fun x => cross a c b d (m x)))).Perm
      (faceArcs (F.old a b c d))) :
    ((faceArcs (W.joined a b c d)).map (mapSource m)).Perm
      (faceArcs (F.revLast.joined a b d c)) := by
  obtain ⟨hm,hWC⟩ := clear_of_nodup W a b c d hW
  obtain ⟨hm',hFC⟩ := clear_of_nodup F.revLast a b d c ((lastSwap_perm F a b c d).flatten.nodup_iff.mp hF)
  have hw := (join_quad W a b c d hm hWC).map (mapSource m)
  have hf := join_quad F.revLast a b d c hm' hFC
  have hs := (h.trans ((lastSwap_perm F a b c d).flatMap_right cycleArcs)).map (mapSource (cross a b d c))
  rw [List.map_map] at hs hw
  have he : mapSource (cross a b d c) ∘ mapSource (fun x => cross a c b d (m x)) =
      mapSource m ∘ mapSource (cross a b c d) := by
    funext p
    exact Prod.ext (touch_composition a b c d hm m hM p.1) rfl
  rw [he] at hs
  exact hw.symm.trans (hs.trans hf)

omit [DecidableEq α] in
private theorem quad_safe (Q : Quad α) (a b c d : α)
    (hClear : Q.Clear (marks a b c d)) (hT : Q.HasTails) :
    Safe (marks a b c d) (Q.joined a b c d) := by
  intro w hw
  rcases List.mem_cons.mp hw with (rfl|hw)
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hT Q.C (by simp))
    exact ⟨x,List.mem_cons_of_mem _ (List.mem_append_left _ hx),hClear Q.C (by simp) x hx⟩
  rcases List.mem_cons.mp hw with (rfl|hw)
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hT Q.D (by simp))
    exact ⟨x,List.mem_cons_of_mem _ (List.mem_append_left _ hx),hClear Q.D (by simp) x hx⟩
  · have hh := List.mem_append_right [Q.A,Q.B,Q.C,Q.D] hw
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hT w hh)
    exact ⟨x,hx,hClear w hh x hx⟩

omit [DecidableEq α] in
private theorem face_tail_permuted (F : Quad α) (hF : F.HasTails) : F.revLast.HasTails := by
  intro w hw
  apply hF w
  exact (((List.Perm.swap F.D F.C F.rest).cons F.B).cons F.A).mem_iff.mpr hw

private theorem joined_nodup (Q : Quad α) (a b c d : α)
    (h : (Q.old a b c d).flatten.Nodup) : (Q.joined a b c d).flatten.Nodup := by
  obtain ⟨hm,hc⟩ := clear_of_nodup Q a b c d h
  exact (same_darts_of_src_perm _ _ _ (join_quad Q a b c d hm hc)).nodup_iff.mp h

/-- After erasing the former virtual darts, one has the actual sewn cyclic
books. Euler and every nonempty word are preserved with the exact two drops. -/
theorem two_sum_rel (W F : Quad α) (a b c d : α) (m : α→α)
    (hW : (W.old a b c d).flatten.Nodup) (hF : (F.old a b c d).flatten.Nodup)
    (hWT : W.HasTails) (hFT : F.HasTails)
    (hM : ∀ y∈marks a b c d,∀ x,m x=y ↔ x=y)
    (h : ((faceArcs (W.old a b c d)).map (mapSource (fun x => cross a c b d (m x)))).Perm
      (faceArcs (F.old a b c d))) :
    let V := CutAll (marks a b c d) (W.joined a b c d)
    let B := CutAll (marks a b c d) (F.revLast.joined a b d c)
    ((faceArcs V).map (mapSource m)).Perm (faceArcs B) ∧
    (∀ v∈V,v≠[]) ∧ (∀ f∈B,f≠[]) ∧
    V.length+2=(W.old a b c d).length ∧ B.length+2=(F.old a b c d).length := by
  have hf := (lastSwap_perm F a b c d).flatten.nodup_iff.mp hF
  have sw : Safe (marks a b c d) (W.joined a b c d) :=
    quad_safe W a b c d (clear_of_nodup W a b c d hW).2 hWT
  have sf' := quad_safe F.revLast a b d c (clear_of_nodup F.revLast a b d c hf).2 (face_tail_permuted F hFT)
  have hp : (marks a b c d).Perm (marks a b d c) :=
    ((List.Perm.swap d c []).cons b).cons a
  have sf : Safe (marks a b c d) (F.revLast.joined a b d c) := by
    intro v hv
    obtain ⟨x,hx,he⟩ := sf' v hv
    exact ⟨x,hx,fun h => he (hp.mem_iff.mp h)⟩
  have hr := cutAll_relation (marks a b c d) m hM _ _
    (joined_nodup W a b c d hW) (joined_nodup F.revLast a b d c hf)
    sw sf (two_sum_with_marks W F a b c d m hW hF hM h)
  refine ⟨hr,cutAll_nonempty_word sw,cutAll_nonempty_word sf,?_,?_⟩
  · rw [cutAll_length]
    simp [Quad.joined,Quad.old]
  · rw [cutAll_length]
    simp [Quad.joined,Quad.old,Quad.revLast]

/-- Exact, readable real books after all four virtual marker positions are erased. -/
theorem erase_joined (Q : Quad α) (a b c d : α) (hc : Q.Clear (marks a b c d)) :
    CutAll (marks a b c d) (Q.joined a b c d)=
      (Q.C++Q.A)::(Q.D++Q.B)::Q.rest := by
  rw [cutAll_eq]
  let P := fun x => decide (x∉marks a b c d)
  have wf (w : List α) (hw : w∈[Q.A,Q.B,Q.C,Q.D]++Q.rest) : w.filter P=w :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hc _ hw _ hx)
  have mp : Q.rest.map (List.filter P)=Q.rest := by
    calc
      _ = Q.rest.map id := List.map_congr_left (fun w hw => wf w (List.mem_append_right _ hw))
      _ = _ := List.map_id _
  change (Q.joined a b c d).map (List.filter P)=_
  simp only [Quad.joined,List.map_cons,List.filter_cons,List.filter_append]
  have ha : P a=false := decide_eq_false (by simp [marks])
  have hb : P b=false := decide_eq_false (by simp [marks])
  have hcc : P c=false := decide_eq_false (by simp [marks])
  have hd : P d=false := decide_eq_false (by simp [marks])
  rw [ha,hb,hcc,hd,mp]
  simp only [Bool.false_eq_true,ite_false]
  rw [wf Q.A (by simp),wf Q.B (by simp),wf Q.C (by simp),wf Q.D (by simp)]

#print axioms join_quad
#print axioms two_sum_rel
#print axioms two_sum_with_marks
end Kuratowski.Rotation.TwoSumBook
