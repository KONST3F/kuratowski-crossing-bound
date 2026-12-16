import GraftComponent

namespace Kuratowski.Rotation.Graft
open Classical RoomSplice
noncomputable section
variable {α : Type} [DecidableEq α]

def blocks (S : List (Attachment α)) (x : α) : List α :=
  match S with
  | [] => []
  | a::r => if x=a.anchor then a.tree.block else blocks r x

theorem absent_blocks (S : List (Attachment α)) (x : α) (h : x ∉ S.map Attachment.anchor) :
    blocks S x = [] := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [blocks,h.1,ih h.2]

omit [DecidableEq α] in
private theorem expand_none (add : α → List α) (u : List α) (h : ∀ a ∈ u, add a=[]) :
    expandWord add u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change a :: (add a ++ expandWord add u) = a::u
    rw [h a List.mem_cons_self,ih (fun x ha => h x (List.mem_cons_of_mem _ ha))]
    rfl

omit [DecidableEq α] in
private theorem expand_after (a b : α → List α) (u : List α) :
    expandWord b (expandWord a u) =
      expandWord (fun x => b x ++ expandWord b (a x)) u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [expandWord,List.flatMap_cons] at *
    rw [List.flatMap_append,List.flatMap_cons,ih]
    simp only [List.cons_append,List.append_assoc]

theorem inlay_normalForm (S : List (Attachment α)) (F : FaceBook α)
    (hN : (S.map Attachment.anchor).Nodup)
    (hA : ∀ a ∈ S, ∀ b ∈ S, b.anchor ∉ a.tree.block) :
    S.foldl (fun fs a => a.inlay fs) F = expandBook (blocks S) F := by
  induction S generalizing F with
  | nil =>
    simp only [List.foldl_nil,expandBook]
    conv_lhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro w hw
    exact (expand_none _ _ (by intros; rfl)).symm
  | cons a S ih =>
    simp only [List.foldl_cons]
    rw [ih _ (List.nodup_cons.mp hN).2 (fun z hz y hy =>
        hA z (List.mem_cons_of_mem _ hz) y (List.mem_cons_of_mem _ hy))]
    unfold Attachment.inlay expandBook
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    change expandWord (blocks S) (expandWord (fun x => if x=a.anchor then a.tree.block else []) u) = _
    rw [expand_after]
    apply congrArg (fun f => expandWord f u)
    funext x
    by_cases h : x=a.anchor
    · subst x
      simp only [blocks]
      rw [absent_blocks _ _ (List.nodup_cons.mp hN).1,List.nil_append]
      apply expand_none
      intro y hy
      apply absent_blocks
      intro hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
      exact hA a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hy
    · simp [blocks,h,expandWord]

theorem prefix_positions (u v : List α) (a : α) (add : α → List α)
    (b : α) (hb : b ∈ add a)
    (hN : (expandWord add (u++a::v)).Nodup) :
    (expandWord add (u++a::v)).idxOf a = (expandWord add u).length ∧
      (expandWord add (u++a::v)).idxOf b =
        (expandWord add u).length + 1 + (add a).idxOf b := by
  have H : expandWord add (u++a::v) =
      expandWord add u ++ (a :: (add a ++ expandWord add v)) := by
    simp [expandWord,List.cons_append]
  rw [H] at hN ⊢
  obtain ⟨_,hn,d⟩ := List.nodup_append.mp hN
  obtain ⟨haa,_⟩ := List.nodup_cons.mp hn
  have h₁ : a ∉ expandWord add u := fun h => d a h a List.mem_cons_self rfl
  have h₂ : b ∉ expandWord add u := fun h => d b h b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) rfl
  have h₃ : a ≠ b := fun he => haa (List.mem_append_left _ (he.symm ▸ hb))
  rw [List.idxOf_append_of_notMem h₁,List.idxOf_append_of_notMem h₂,
    List.idxOf_cons_self,List.idxOf_cons_ne _ h₃,List.idxOf_append_of_mem hb]
  omega

end
end Kuratowski.Rotation.Graft
