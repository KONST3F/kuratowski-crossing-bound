import GraftSurface

namespace Kuratowski.Rotation.Graft
open Classical RoomSplice SpanningExtraction
noncomputable section
variable {α : Type} [DecidableEq α]

def Stem.block (T : Stem α) : List α := T.tail ++ [T.root]

private theorem absent_on_faces (a : α) (block : List α) (l : FaceBook α)
    (h : a ∉ l.flatten) : l.map (insertAfter a block) = l := by
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro u hu
  exact insertAfter_absent a block u (fun ha => h (List.mem_flatten.mpr ⟨_,hu,ha⟩))

private theorem exists_sector (B : Surface α) (a : α) (ha : a ∈ B.vs.flatten) :
    ∃ (l r : FaceBook α) (p q : List α), B.fs = l++(p++a::q)::r := by
  obtain ⟨f,hf,ha⟩ := List.mem_flatten.mp (B.faceInventory.mem_iff.mp ha)
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp hf
  obtain ⟨p,q,h'⟩ := List.mem_iff_append.mp ha
  exact ⟨l,r,p,q,h.trans (by rw [h'])⟩

theorem Surface.graft (B : Surface α) (T : Stem α) (a : α)
    (hc : Connected T.vs T.ps) (hl : ∀ u ∈ T.vs, u≠[])
    (hp : a∈B.vs.flatten) (hf : a∉pairedDarts B.ps)
    (hd : List.Disjoint B.vs.flatten T.vs.flatten) :
    ∃ D : Surface α, D.vs = B.vs ++ T.vs ∧ D.ps = B.ps ++ (T.ps ++ [(a,T.root)]) ∧
      D.fs = B.fs.map (insertAfter a T.block) := by
  obtain ⟨l,r,p,q,hw⟩ := exists_sector B a hp
  refine ⟨B.attach_at T hc hl a l r p q hw hf hd,rfl,rfl,?_⟩
  have hn := B.faceInventory.nodup B.clean
  rw [hw] at hn
  obtain ⟨h,hp,hq⟩ := avoid_parts hn
  have hl' : a∉l.flatten := fun H => h (by simp [List.flatten_append,H])
  have hr' : a∉r.flatten := fun H => h (by simp [List.flatten_append,H])
  change l ++ (p ++ a :: (T.tail ++ T.root :: q)) :: r = _
  rw [hw,List.map_append,List.map_cons,absent_on_faces _ _ _ hl',absent_on_faces _ _ _ hr',
    insertAfter_split a _ p q hp hq]
  simp [Stem.block,List.append_assoc]

structure Attachment (α : Type) [DecidableEq α] where
  anchor : α
  tree : Stem α
  conn : Connected tree.vs tree.ps
  live : ∀ u∈tree.vs, u≠[]

def Attachment.ribbonList (A : Attachment α) : List (α×α) := A.tree.ps ++ [(A.anchor,A.tree.root)]
def Attachment.inlay (A : Attachment α) (fs : FaceBook α) := fs.map (insertAfter A.anchor A.tree.block)

theorem Surface.graft_many (B : Surface α) (S : List (Attachment α))
    (hanchors : (S.map Attachment.anchor).Nodup)
    (hports : ∀ a ∈ S, a.anchor ∈ B.vs.flatten ∧ a.anchor ∉ pairedDarts B.ps)
    (haway : ∀ a ∈ S, List.Disjoint B.vs.flatten a.tree.vs.flatten)
    (hparts : S.Pairwise (fun a b => List.Disjoint a.tree.vs.flatten b.tree.vs.flatten)) :
    ∃ D : Surface α, D.vs = B.vs ++ S.flatMap (fun a => a.tree.vs) ∧
      D.ps = B.ps ++ S.flatMap Attachment.ribbonList ∧
      D.fs = S.foldl (fun fs a => a.inlay fs) B.fs := by
  induction S generalizing B with
  | nil => exact ⟨B,by simp,by simp,rfl⟩
  | cons a S ih =>
    have H := hports a List.mem_cons_self
    obtain ⟨B',hv,he,hf⟩ := B.graft a.tree a.anchor a.conn a.live H.1 H.2 (haway a List.mem_cons_self)
    have hC (b) (hb : b∈S) : b.anchor ∈ B.vs.flatten ∧ b.anchor ∉ pairedDarts B.ps :=
      hports b (List.mem_cons_of_mem _ hb)
    have hP (b) (hb : b∈S) : List.Disjoint a.tree.vs.flatten b.tree.vs.flatten :=
      (List.pairwise_cons.mp hparts).1 _ hb
    have hnew (b) (hb : b∈S) : b.anchor ∈ B'.vs.flatten ∧ b.anchor ∉ pairedDarts B'.ps := by
      have hh := hC b hb
      refine ⟨by rw [hv,List.flatten_append]; exact List.mem_append_left _ hh.1,?_⟩
      intro hi
      rw [he] at hi
      change b.anchor ∈ List.flatMap (fun (v : α×α) => [v.1,v.2]) (B.ps ++ (a.tree.ps ++ [(a.anchor,a.tree.root)])) at hi
      rw [List.flatMap_append,List.flatMap_append] at hi
      rcases List.mem_append.mp hi with hi|hi
      · exact hh.2 hi
      rcases List.mem_append.mp hi with hi|hi
      · exact (haway a List.mem_cons_self) hh.1 (active_mem a.tree.ends hi)
      change b.anchor∈[a.anchor,a.tree.root] at hi
      rcases List.mem_cons.mp hi with hi|hi
      · have hk := (List.nodup_cons.mp hanchors).1
        exact hk (List.mem_map.mpr ⟨b,hb,hi⟩)
      · have hr : a.tree.root ∈ a.tree.vs.flatten := a.tree.inventory.mem_iff.mpr List.mem_cons_self
        exact (haway a List.mem_cons_self) hh.1 ((List.mem_singleton.mp hi).symm ▸ hr)
    have hd (b) (hb : b∈S) : List.Disjoint B'.vs.flatten b.tree.vs.flatten := by
      rw [hv,List.flatten_append]
      intro x hx hy
      exact (List.mem_append.mp hx).elim
        (fun H => (haway b (List.mem_cons_of_mem _ hb)) H hy) (fun H => hP b hb H hy)
    obtain ⟨D,hDv,hDe,hDf⟩ := ih B' (List.nodup_cons.mp hanchors).2 hnew hd (List.pairwise_cons.mp hparts).2
    exact ⟨D,by simp [hDv,hv,List.append_assoc],by simp [hDe,he,Attachment.ribbonList,List.append_assoc],
      by simp [hDf,hf,Attachment.inlay]⟩

#print axioms Surface.graft
#print axioms Surface.graft_many
end
end Kuratowski.Rotation.Graft
