import RotationSwitch
import Mathlib.Tactic.Tauto

/-! Erasing an inactive dart is a literal successor shortcut, not a ribbon
switch. As long as its word has another dart, it changes no word count. -/
namespace Kuratowski.Rotation.DartDeletion
variable {α : Type} [DecidableEq α]

def cutWord (x : α) (w : List α) : List α := w.filter (fun a => decide (a≠x))
def cutBook (x : α) (fs : List (List α)) : List (List α) := fs.map (cutWord x)

def cutArc (x y : α) (p : α×α) : Option (α×α) :=
  if p.1=x then none else some (p.1,if p.2=x then y else p.2)

def Keep (x : α) (fs : List (List α)) : Prop :=
  ∀ w∈fs,∃ a∈w,a≠x

theorem mem_cutWord {x a : α} {w : List α} :
    a∈cutWord x w ↔ a∈w ∧ a≠x := by
  simp [cutWord]

theorem cutWord_avoided {w : List α} {x : α} (h : x∉w) :
    cutWord x w=w := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact decide_eq_true (fun h' => h (h' ▸ ha))

theorem cutBook_nodup (x : α) (fs : List (List α)) (h : fs.flatten.Nodup) :
    (cutBook x fs).flatten.Nodup := by
  have H : (cutBook x fs).flatten=cutWord x fs.flatten := by
    clear h
    induction fs with
    | nil => rfl
    | cons w fs ih =>
      change cutWord x w ++ (cutBook x fs).flatten=cutWord x (w++fs.flatten)
      rw [ih]
      exact (List.filter_append w fs.flatten).symm
  rw [H]
  exact h.filter _

theorem cutBook_nonempty_word {x : α} {fs : List (List α)} (h : Keep x fs) :
    ∀ w∈cutBook x fs,w≠[] := by
  intro w hw he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨a,ha,hn⟩ := h v hv
  have hM := mem_cutWord.mpr ⟨ha,hn⟩
  rw [he] at hM
  exact List.not_mem_nil hM

private theorem path_cut (x y a b : α) (xs : List α) (ha : a≠x) (h : x∉xs) :
    (pathArcs a xs b).filterMap (cutArc x y)=pathArcs a xs (if b=x then y else b) := by
  induction xs generalizing a with
  | nil => simp [pathArcs,cutArc,ha]
  | cons c cs ih =>
    have hc : c≠x := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have ht : x∉cs := fun he => h (List.mem_cons_of_mem _ he)
    simp [pathArcs,cutArc,ha,hc,ih c hc ht]

private theorem avoid_word (x y : α) (w : List α) (h : x∉w) :
    (cycleArcs w).filterMap (cutArc x y)=cycleArcs w := by
  cases w with
  | nil => rfl
  | cons a xs =>
    have ha : a≠x := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have ht : x∉xs := fun he => h (List.mem_cons_of_mem _ he)
    change (pathArcs a xs a).filterMap _=_
    rw [path_cut x y a a xs ha ht,ite_eq_right ha]
    rfl

private theorem skip_rotated (x a : α) (xs : List α) (hx : x∉a::xs) :
    (cycleArcs (x::a::xs)).filterMap (cutArc x a)=cycleArcs (a::xs) := by
  have ha : a≠x := fun he => hx (List.mem_cons.mpr (Or.inl he.symm))
  have ht : x∉xs := fun he => hx (List.mem_cons_of_mem _ he)
  change ((x,a)::pathArcs a xs x).filterMap _=_
  rw [List.filterMap_cons_none (by simp [cutArc]),path_cut x a a x xs ha ht,ite_eq_left rfl]
  rfl

omit [DecidableEq α] in
private theorem source_unique_head (x a y : α) (xs : List α) (hx : x∉a::xs)
    (hy : (x,y)∈cycleArcs (x::a::xs)) : y=a := by
  change (x,y)∈(x,a)::pathArcs a xs x at hy
  rcases List.mem_cons.mp hy with h|h
  · exact congrArg Prod.snd h
  · exact (hx (List.mem_cons.mpr (mem_pathArcs h).1)).elim

private theorem avoid_book {x : α} (fs : List (List α)) (h : x∉fs.flatten) :
    cutBook x fs=fs := by
  induction fs with
  | nil => rfl
  | cons w ws ih =>
    change cutWord x w :: cutBook x ws=w::ws
    rw [cutWord_avoided (fun h' => h (List.mem_append_left _ h')),
      ih (fun h' => h (List.mem_append_right _ h'))]

private theorem avoid_book_arcs (x y : α) (fs : List (List α)) (h : x∉fs.flatten) :
    (faceArcs fs).filterMap (cutArc x y)=faceArcs fs := by
  induction fs with
  | nil => rfl
  | cons w ws ih =>
    change (cycleArcs w++faceArcs ws).filterMap _=cycleArcs w++faceArcs ws
    rw [List.filterMap_append,avoid_word x y w (fun h' => h (List.mem_append_left _ h')),
      ih (fun h' => h (List.mem_append_right _ h'))]

/-- Only use the successor from the exact same cyclic book. -/
theorem cut_faceArcs {x y : α} (fs : List (List α))
    (hN : fs.flatten.Nodup) (hK : Keep x fs)
    (hy : (x,y)∈faceArcs fs) :
    ((faceArcs fs).filterMap (cutArc x y)).Perm (faceArcs (cutBook x fs)) := by
  induction fs with
  | nil => cases hy
  | cons w rest ih =>
    have hK' : Keep x rest := fun a ha => hK a (List.mem_cons_of_mem _ ha)
    obtain ⟨hWN,hRN,hDis⟩ := List.nodup_append.mp hN
    change (x,y)∈cycleArcs w ++ faceArcs rest at hy
    change ((cycleArcs w ++ faceArcs rest).filterMap (cutArc x y)).Perm
      (cycleArcs (cutWord x w) ++ faceArcs (cutBook x rest))
    rw [List.filterMap_append]
    rcases List.mem_append.mp hy with hy|hy
    · have hX := (mem_cycleArcs hy).1
      obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hX
      have hR : x∉rest.flatten := fun h => hDis x hX x h rfl
      have hr : r++l≠[] := by
        intro h
        obtain ⟨a,ha,hax⟩ := hK w List.mem_cons_self
        have hp : w.Perm (x::(r++l)) := he ▸ List.perm_middle.trans (List.Perm.cons x List.perm_append_comm)
        rw [h] at hp
        exact hax (List.mem_singleton.mp (hp.mem_iff.mp ha))
      cases hk : r++l with
      | nil => exact (hr hk).elim
      | cons a tail =>
        have hRot := he ▸ rotate_prefix_arcs x l r
        rw [hk] at hRot
        have hp : w.Perm (x::(r++l)) := he ▸ List.perm_middle.trans (List.Perm.cons x List.perm_append_comm)
        rw [hk] at hp
        have hn : x∉a::tail := (List.nodup_cons.mp (hp.nodup_iff.mp hWN)).1
        have hya := source_unique_head x a y tail hn (hRot.mem_iff.mp hy)
        subst y
        have hwA : (cycleArcs (cutWord x w)).Perm (cycleArcs (a::tail)) := by
          have hLeft : x∉l := fun h => hn (hk ▸ List.mem_append_right r h)
          have hRight : x∉r := fun h => hn (hk ▸ List.mem_append_left l h)
          have hw' : cutWord x w=l++r := by
            change (w.filter (fun b => decide (b≠x)))=_
            rw [he,List.filter_append,List.filter_cons_of_neg (by simp)]
            rw [show (l.filter (fun b => decide (b≠x)))=l from cutWord_avoided hLeft,
              show (r.filter (fun b => decide (b≠x)))=r from cutWord_avoided hRight]
          rw [hw',←hk]
          exact cycleArcs_rotate l r
        rw [avoid_book_arcs x a rest hR,avoid_book rest hR]
        exact ((hRot.filterMap _).trans ((skip_rotated x a tail hn) ▸ hwA.symm)).append (List.Perm.refl _)
    · have hX : x∈rest.flatten := by
        obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hy
        exact List.mem_flatten.mpr ⟨v,hv,(mem_cycleArcs h).1⟩
      have hw : x∉w := fun h => hDis x h x hX rfl
      rw [avoid_word x y w hw,cutWord_avoided hw]
      exact (ih hRN hK' hy).append_left _

theorem cut_mapSource (x y : α) (s : α→α)
    (hs : ∀ a,s a=x ↔ a=x) (es : List (α×α)) :
    (es.map (mapSource s)).filterMap (cutArc x y)=
      (es.filterMap (cutArc x y)).map (mapSource s) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    by_cases h : a=x
    · subst a
      have h' := (hs x).mpr rfl
      simp only [List.map_cons,mapSource,List.filterMap_cons,cutArc,h',ite_true,ih]
    · have hs' : s a≠x := fun h' => h ((hs a).mp h')
      simp [cutArc,mapSource,h,hs',ih]

/-- Erasing a genuinely inactive marker commutes with the face relation. -/
theorem cut_relation {x : α} (s : α→α) (hs : ∀ a,s a=x ↔ a=x)
    (A B : List (List α)) (hAN : A.flatten.Nodup) (hBN : B.flatten.Nodup)
    (hAK : Keep x A) (hBK : Keep x B) (hx : x∈A.flatten)
    (h : ((faceArcs A).map (mapSource s)).Perm (faceArcs B)) :
    ((faceArcs (cutBook x A)).map (mapSource s)).Perm (faceArcs (cutBook x B)) := by
  obtain ⟨w,hw,hX⟩ := List.mem_flatten.mp hx
  have hM : x∈(cycleArcs w).map Prod.fst := (map_src_cycleArcs w).symm ▸ hX
  obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hM
  change a=x at he
  subst a
  have ha : (x,b)∈faceArcs A := List.mem_flatMap.mpr ⟨w,hw,hab⟩
  have hb : (x,b)∈faceArcs B :=
    h.mem_iff.mp (List.mem_map.mpr ⟨(x,b),ha, Prod.ext ((hs x).mpr rfl) rfl⟩)
  have hc := h.filterMap (cutArc x b)
  rw [cut_mapSource x b s hs] at hc
  exact ((cut_faceArcs A hAN hAK ha).map _).symm.trans
    (hc.trans (cut_faceArcs B hBN hBK hb))

def CutAll (xs : List α) (W : List (List α)) : List (List α) :=
  xs.foldl (fun V x => cutBook x V) W

def Safe (xs : List α) (W : List (List α)) : Prop :=
  ∀ w∈W,∃ a∈w,a∉xs

theorem cutAll_length (xs : List α) (W : List (List α)) :
    (CutAll xs W).length=W.length := by
  induction xs generalizing W with
  | nil => rfl
  | cons x xs ih =>
    change (CutAll xs (cutBook x W)).length=W.length
    rw [ih,cutBook,List.length_map]

theorem cutAll_eq (xs : List α) (W : List (List α)) :
    CutAll xs W=W.map (fun w => w.filter (fun x => decide (x∉xs))) := by
  induction xs generalizing W with
  | nil =>
    change W=W.map (fun w => w.filter (fun x => decide (x∉([] : List α))))
    calc
      W=W.map id := (List.map_id _).symm
      _ = _ := by
        apply List.map_congr_left
        intro w _
        exact (List.filter_eq_self.mpr fun x _ => decide_eq_true (List.not_mem_nil (a:=x))).symm
  | cons x xs ih =>
    change CutAll xs (cutBook x W)=_
    rw [ih,cutBook,List.map_map]
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply,cutWord,List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_cons,not_or]
    tauto

theorem cutAll_nonempty_word {xs : List α} {W : List (List α)} (h : Safe xs W) :
    ∀ w∈CutAll xs W,w≠[] := by
  rw [cutAll_eq]
  intro w hw hn
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨a,ha,ha'⟩ := h v hv
  have H : a∈v.filter (fun x => decide (x∉xs)) := List.mem_filter.mpr ⟨ha,decide_eq_true ha'⟩
  rw [hn] at H
  exact List.not_mem_nil H

theorem cutAll_relation (xs : List α) (s : α→α)
    (hs : ∀ x∈xs,∀ a,s a=x ↔ a=x)
    (A B : List (List α)) (hAN : A.flatten.Nodup) (hBN : B.flatten.Nodup)
    (hAK : Safe xs A) (hBK : Safe xs B)
    (h : ((faceArcs A).map (mapSource s)).Perm (faceArcs B)) :
    ((faceArcs (CutAll xs A)).map (mapSource s)).Perm (faceArcs (CutAll xs B)) := by
  induction xs generalizing A B with
  | nil => exact h
  | cons x xs ih =>
    have keep (C : List (List α)) (hC : Safe (x::xs) C) : Keep x C := by
      intro w hw
      obtain ⟨a,ha,hn⟩ := hC w hw
      exact ⟨a,ha,fun he => hn (List.mem_cons.mpr (Or.inl he))⟩
    have safe (C : List (List α)) (hC : Safe (x::xs) C) : Safe xs (cutBook x C) := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      obtain ⟨a,ha,hn⟩ := hC v hv
      exact ⟨a,mem_cutWord.mpr ⟨ha,fun he => hn (List.mem_cons.mpr (Or.inl he))⟩,
        fun he => hn (List.mem_cons_of_mem _ he)⟩
    change ((faceArcs (CutAll xs (cutBook x A))).map _).Perm (faceArcs (CutAll xs (cutBook x B)))
    apply ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (cutBook x A) (cutBook x B)
      (cutBook_nodup _ _ hAN) (cutBook_nodup _ _ hBN) (safe A hAK) (safe B hBK)
    by_cases hx : x∈A.flatten
    · exact cut_relation s (hs x List.mem_cons_self) A B hAN hBN (keep A hAK) (keep B hBK) hx h
    · have hB : x∉B.flatten := fun hb => hx ((same_darts_of_src_perm A B s h).mem_iff.mpr hb)
      rw [avoid_book A hx,avoid_book B hB]
      exact h

#print axioms cut_relation
#print axioms cutAll_relation
end Kuratowski.Rotation.DartDeletion
