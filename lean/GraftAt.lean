import GraftTree

namespace Kuratowski.Rotation.Graft
open Classical RoomSeams RoomSplice
noncomputable section
variable {α : Type} [DecidableEq α]

def insertAfter (a : α) (b : List α) (u : List α) : List α :=
  expandWord (fun x => if x=a then b else []) u

theorem insertAfter_absent (a : α) (b u : List α) (h : a ∉ u) :
    insertAfter a b u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have h₁ : x≠a := fun q => h (q ▸ List.mem_cons_self)
    have h₂ : a∉u := fun q => h (List.mem_cons_of_mem _ q)
    simp only [insertAfter,expandWord,List.flatMap_cons,ite_eq_right h₁,
      List.singleton_append]
    exact congrArg (List.cons x) (ih h₂)

theorem insertAfter_split (a : α) (inset p q : List α) (hp : a∉p) (hq : a∉q) :
    insertAfter a inset (p ++ a::q) = p ++ a::(inset++q) := by
  have H := insertAfter_absent a inset p hp
  have K := insertAfter_absent a inset q hq
  unfold insertAfter expandWord at *
  rw [List.flatMap_append,H,List.flatMap_cons,K]
  simp

def Stem.mount_at (T : Stem α) (a : α) (p q : List α)
    (h : (p++a::q).Nodup) (hd : List.Disjoint (p++a::q) T.vs.flatten) :
    Chamber (α:=α) := by
  have hperm : (p++a::q).Perm (a::(q++p)) :=
    List.perm_append_comm
  let R := T.mount_word a (q++p) (h.perm hperm) (fun _ hx => hd (hperm.mem_iff.mpr hx))
  refine { boundary := p++a::q
           interior := T.vs
           edges := T.ps++[(a,T.root)]
           faces := [p++a::(T.tail++T.root::q)]
           localDarts := R.localDarts
           eligible := ?_
           localBook := ?_
           disk_counts := R.disk_counts }
  · intro e he
    obtain ⟨hl,hr,hn⟩ := R.eligible e he
    have H := hperm.append_right T.vs.flatten
    exact ⟨H.mem_iff.mpr hl,H.mem_iff.mpr hr,hn⟩
  · have H := weave_preserves_perm (T.ps++[(a,T.root)])
      ((cycleArcs_rotate p (a::q)).append_right (faceArcs T.vs))
    have K := (cycleArcs_rotate p (a::(T.tail++T.root::q))).symm
    exact H.trans (R.localBook.trans (by
      change (faceArcs [a :: (T.tail ++ T.root :: (q++p))]).Perm _
      simpa only [faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.cons_append,List.append_assoc] using K))

theorem Stem.mount_at_spec (T : Stem α) (a : α) (p q : List α)
    (h : (p++a::q).Nodup) (hd : List.Disjoint (p++a::q) T.vs.flatten) :
    (T.mount_at a p q h hd).boundary = p++a::q ∧
      (T.mount_at a p q h hd).faces = [insertAfter a (T.tail++[T.root]) (p++a::q)] ∧
      (T.mount_at a p q h hd).interior = T.vs ∧
      (T.mount_at a p q h hd).edges = T.ps ++ [(a,T.root)] := by
  refine ⟨rfl,?_,rfl,rfl⟩
  obtain ⟨_,hnq,H⟩ := List.nodup_append.mp h
  have hp : a∉p := fun h => H a h a List.mem_cons_self rfl
  have hq : a∉q := (List.nodup_cons.mp hnq).1
  rw [insertAfter_split a _ p q hp hq]
  simp [Stem.mount_at,List.append_assoc]

#print axioms Stem.mount_at_spec
end
end Kuratowski.Rotation.Graft
