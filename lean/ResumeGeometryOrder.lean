import ResumeGeometryPeel

/-! An active sweep is guided by the earliest closing endpoint and its
opening partner. The next live endpoint is either the closing dart or a
different opening dart crossing that partner. Order is the actual index
in the word, not an arbitrary abstract clock. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams RouteCatalogue
open Classical
noncomputable section

variable {α I : Type} [DecidableEq α]

namespace Cut

theorem index_first {p r : List α} {x : α} (hd : (p ++ x :: r).Nodup) :
    (p ++ x :: r).idxOf x = p.length := by
  have hn : x ∉ p := fun h =>
    (List.nodup_append.mp hd).2.2 x h x List.mem_cons_self rfl
  rw [List.idxOf_append_of_notMem hn,List.idxOf_cons_self,Nat.add_zero]

theorem index_tail {p r : List α} {x : α} (hd : (p ++ r).Nodup) (hx : x ∈ r) :
    (p ++ r).idxOf x = p.length + r.idxOf x :=
  List.idxOf_append_of_notMem (fun h => (List.nodup_append.mp hd).2.2 x h x hx rfl)

theorem at_two {w : List α} (h : w.Nodup) {x y : α} (hx : x ∈ w) (hy : y ∈ w)
    (hlt : w.idxOf x < w.idxOf y) :
    ∃ C : Cut α, C.word = w ∧ C.x = x ∧ C.y = y := by
  obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp hx
  have he : y ≠ x := fun hyx => hlt.ne (congrArg (fun z => List.idxOf z _) hyx.symm)
  rw [index_first h] at hlt
  have hn : y ∉ p := by
    intro hy
    rw [List.idxOf_append_of_mem hy] at hlt
    exact hlt.asymm (List.idxOf_lt_length_iff.mpr hy)
  have hy : y ∈ r := (List.mem_cons.mp ((List.mem_append.mp hy).resolve_left hn)).resolve_left he
  obtain ⟨q,s,rfl⟩ := List.mem_iff_append.mp hy
  exact ⟨⟨p,x,q,y,s⟩,rfl,rfl,rfl⟩

variable (C : Cut α)

theorem first_index (h : C.word.Nodup) : C.word.idxOf C.x = C.front.length :=
  index_first (p:=C.front) (r:=C.gap ++ C.y :: C.back) h

theorem second_index (h : C.word.Nodup) :
    C.word.idxOf C.y = C.front.length + 1 + C.gap.length := by
  have H := index_first (p:=C.front ++ C.x :: C.gap) (r:=C.back) (x:=C.y)
    (by simpa only [word,List.append_assoc,List.cons_append] using h)
  simpa only [word,List.append_assoc,List.cons_append,List.length_append,List.length_cons,
    Nat.add_assoc,Nat.add_comm 1] using H

theorem outside_mem (h : C.word.Nodup) {x : α} (hx : x ∈ C.word)
    (ho : C.word.idxOf x < C.word.idxOf C.x ∨ C.word.idxOf C.y < C.word.idxOf x) :
    x ∈ C.front ∨ x ∈ C.back := by
  rcases List.mem_append.mp hx with a|a
  · exact .inl a
  rcases List.mem_cons.mp a with a|a
  · rw [a,C.first_index h,C.second_index h] at ho
    omega
  rcases List.mem_append.mp a with a|a
  · have H : C.word = (C.front ++ [C.x]) ++ (C.gap ++ C.y :: C.back) := by
      simp only [word,List.append_assoc,List.cons_append,List.nil_append]
    rw [C.first_index h,C.second_index h,H,index_tail (H ▸ h)
      (List.mem_append_left (C.y::C.back) a),List.idxOf_append_of_mem a,
      List.length_append] at ho
    have := List.idxOf_lt_length_iff.mpr a
    simp only [List.length_cons,List.length_nil] at ho
    omega
  rcases List.mem_cons.mp a with a|a
  · rw [a,C.first_index h,C.second_index h] at ho
    omega
  exact .inr a

theorem outside_shift (h : C.word.Nodup) (r : List α) (hr : (C.step r).Nodup)
    {x : α} (hx : x ∈ C.front ∨ x ∈ C.back) :
    x ∈ C.step r ∧
    ((C.word.idxOf x < C.front.length ∧ (C.step r).idxOf x = C.word.idxOf x) ∨
     (C.word.idxOf C.y < C.word.idxOf x ∧
      (C.step r).idxOf x + C.word.idxOf C.y = C.word.idxOf x + C.front.length + r.length)) := by
  rcases hx with hx|hx
  · refine ⟨List.mem_append_left _ hx,.inl ?_⟩
    rw [step,word,List.idxOf_append_of_mem hx,List.idxOf_append_of_mem hx]
    exact ⟨List.idxOf_lt_length_iff.mpr hx,rfl⟩
  · have ho : C.word = (C.front ++ C.x :: (C.gap ++ [C.y])) ++ C.back := by
      simp only [word,List.append_assoc,List.cons_append,List.nil_append]
    have hn : C.step r = (C.front ++ C.x :: r) ++ C.back := by
      simp only [step,List.append_assoc,List.cons_append]
    refine ⟨hn.symm ▸ List.mem_append_right _ hx,.inr ?_⟩
    rw [C.second_index h,ho,hn,index_tail (ho ▸ h) hx,index_tail (hn ▸ hr) hx]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem swap_positions {u v t : α} (h : (C.step [u,v,t]).Nodup) :
    (C.step [u,v,t]).idxOf u = C.front.length + 1 ∧
    (C.step [u,v,t]).idxOf v = C.front.length + 2 := by
  have hu := index_first (p:=C.front ++ [C.x]) (x:=u) (r:=v::t::C.back)
    (by simpa [step] using h)
  have hv := index_first (p:=C.front ++ [C.x,u]) (x:=v) (r:=t::C.back)
    (by simpa [step] using h)
  simpa [step] using And.intro hu hv

end Cut

structure Board (α I : Type) [DecidableEq α] where
  word : List α
  clean : word.Nodup
  nonempty : word ≠ []
  active : Finset I
  spot : I × Bool → α
  placed : ∀ p : I × Bool, p.1 ∈ active → spot p ∈ word
  unique : ∀ p q : I × Bool, p.1 ∈ active → q.1 ∈ active → spot p = spot q → p = q
  forward : ∀ i ∈ active, word.idxOf (spot (i,false)) < word.idxOf (spot (i,true))

namespace Board
variable (T : Board α I)

def rank (p : I × Bool) := T.word.idxOf (T.spot p)
abbrev lo (i : I) := T.rank (i,false)
abbrev hi (i : I) := T.rank (i,true)
def used (x : α) := ∃ p : I × Bool, p.1 ∈ T.active ∧ T.spot p = x

theorem rank_inj {p q : I × Bool} (hp : p.1 ∈ T.active) (hq : q.1 ∈ T.active)
    (h : T.rank p = T.rank q) : p = q :=
  T.unique p q hp hq ((List.idxOf_inj (T.placed p hp)).mp h)

theorem rank_ne {p q : I × Bool} (hp : p.1 ∈ T.active) (hq : q.1 ∈ T.active)
    (h : p ≠ q) : T.rank p ≠ T.rank q := fun H => h (T.rank_inj hp hq H)

def clashes (i j : I) : Prop :=
  i ∈ T.active ∧ j ∈ T.active ∧ alternate (T.lo i) (T.hi i) (T.lo j) (T.hi j)

def pairs : Finset (I×I) := (T.active ×ˢ T.active).filter fun z => T.clashes z.1 z.2
def fuel := T.pairs.card + T.active.card

theorem pair_mem (i j : I) : (i,j) ∈ T.pairs ↔ T.clashes i j := by
  simp only [pairs,Finset.mem_filter,Finset.mem_product]
  exact ⟨And.right,fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

theorem clashes_distinct {i j : I} (h : T.clashes i j) : i ≠ j := by
  rintro rfl
  have H := h.2.2
  simp [alternate,inside] at H

theorem clashes_symm {i j : I} (h : T.clashes i j) : T.clashes j i := by
  have hn := T.clashes_distinct h
  obtain ⟨a,b,c⟩ := h
  have h1 := T.rank_ne (p:=(i,false)) (q:=(j,false)) a b (by simp [hn])
  have h2 := T.rank_ne (p:=(i,false)) (q:=(j,true)) a b (by simp)
  have h3 := T.rank_ne (p:=(i,true)) (q:=(j,false)) a b (by simp)
  have h4 := T.rank_ne (p:=(i,true)) (q:=(j,true)) a b (by simp [hn])
  have f : T.lo i < T.hi i := T.forward _ a
  have g : T.lo j < T.hi j := T.forward _ b
  refine ⟨b,a,?_⟩
  unfold alternate inside lo hi at c ⊢
  unfold lo hi at f g
  omega

structure Pivot where
  lead : I
  next : I × Bool
  member : lead ∈ T.active
  next_mem : next.1 ∈ T.active
  ordered : T.lo lead < T.rank next
  nearest : ∀ p : I × Bool, p.1 ∈ T.active → T.lo lead < T.rank p → T.rank next ≤ T.rank p
  earliest : ∀ j ∈ T.active, T.hi lead ≤ T.hi j

theorem pivot (hn : T.active.Nonempty) : Nonempty T.Pivot := by
  obtain ⟨i,hi,hfirst⟩ := Finset.exists_min_image _ T.hi hn
  let s := (T.active ×ˢ (Finset.univ : Finset Bool)).filter (fun p => T.lo i < T.rank p)
  have hs : s.Nonempty := ⟨(i,true), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,T.forward i hi⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ T.rank hs
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  exact ⟨⟨i,p,hi,(Finset.mem_product.mp h1).1,h2,
    fun q hq h => hmin q (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hq,Finset.mem_univ _⟩,h⟩),hfirst⟩⟩

namespace Pivot
variable {T} (P : T.Pivot)

theorem before : T.rank P.next ≤ T.hi P.lead :=
  P.nearest (P.lead,true) P.member (T.forward _ P.member)

theorem options : P.next = (P.lead,true) ∨
    ∃ j, P.next = (j,false) ∧ T.lo P.lead < T.lo j ∧
      T.lo j < T.hi P.lead ∧ T.hi P.lead < T.hi j := by
  have ho := P.ordered
  have hp := P.before
  have hm := P.next_mem
  have h := P.earliest _ hm
  rcases he : P.next with ⟨j,b⟩
  rw [he] at ho hp hm h
  cases b
  · have ne : P.lead ≠ j := fun he => ho.ne (by rw [he])
    have h1 := T.rank_ne (p:=(j,false)) (q:=(P.lead,true)) hm P.member (by simp)
    have h2 := T.rank_ne (p:=(P.lead,true)) (q:=(j,true)) P.member hm (by simp [ne])
    exact .inr ⟨j,rfl,ho,lt_of_le_of_ne hp h1,lt_of_le_of_ne h h2⟩
  · exact .inl (T.rank_inj hm P.member (le_antisymm hp h))

theorem other (p : I × Bool) (hp : p.1 ∈ T.active) (h₁ : p ≠ (P.lead,false))
    (h₂ : p ≠ P.next) : T.rank p < T.lo P.lead ∨ T.rank P.next < T.rank p := by
  rcases lt_or_gt_of_ne (T.rank_ne hp P.member h₁) with h|h
  · exact .inl h
  · exact .inr (lt_of_le_of_ne (P.nearest p hp h) (T.rank_ne P.next_mem hp h₂.symm))

theorem cut : ∃ C : Cut α, C.word = T.word ∧ C.x = T.spot (P.lead,false) ∧ C.y = T.spot P.next :=
  Cut.at_two T.clean (T.placed _ P.member) (T.placed _ P.next_mem) P.ordered

end Pivot
end Board
end
end Kuratowski.Rotation.Sweep
