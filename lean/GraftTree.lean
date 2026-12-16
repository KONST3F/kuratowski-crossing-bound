import Kuratowski.RoomSeams

/-! Grafting a rooted contour tree into a preallocated unpaired sector.
The old sector dart becomes an anchor; the entire rooted contour is
inserted immediately afterwards and no face is created. -/
namespace Kuratowski.Rotation.Graft
open Classical RoomSeams
noncomputable section

variable {α : Type} [DecidableEq α]

structure Stem (α : Type) [DecidableEq α] where
  vs : FaceBook α
  ps : List (α×α)
  root : α
  tail : List α
  fresh : vs.flatten.Nodup
  ends : admissiblePairs vs.flatten ps
  ribbons : (pairedDarts ps).Nodup
  free : root ∉ pairedDarts ps
  contour : (weave ps (faceArcs vs)).Perm (cycleArcs (root::tail))
  inventory : vs.flatten.Perm (root::tail)
  span : vs.length = ps.length+1

omit [DecidableEq α] in
private theorem pd_append (p q : List (α×α)) :
    pairedDarts (p++q) = pairedDarts p ++ pairedDarts q := List.flatMap_append

omit [DecidableEq α] in
theorem active_mem {w : List α} {ps : List (α×α)}
    (h : admissiblePairs w ps) {a : α} (ha : a ∈ pairedDarts ps) : a ∈ w := by
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
  have H := h p hp
  rcases List.mem_cons.mp ha with rfl|ha
  · exact H.1
  · cases List.mem_singleton.mp ha
    exact H.2.1

def Stem.mount_word (T : Stem α) (a : α) (tail : List α)
    (h : (a::tail).Nodup) (hd : List.Disjoint (a::tail) T.vs.flatten) :
    Chamber (α:=α) := by
  let c := T.root :: T.tail
  let w := a :: tail
  have hn : c.Nodup := T.inventory.nodup_iff.mp T.fresh
  have hroot : T.root ∈ T.vs.flatten :=
    T.inventory.mem_iff.mpr List.mem_cons_self
  have hab : a ≠ T.root := fun he => hd List.mem_cons_self (he.symm ▸ hroot)
  have hc : List.Disjoint w c := fun x hx hy => hd hx (T.inventory.mem_iff.mpr hy)
  have hflat : ([w,c] : FaceBook α).flatten.Nodup := by
    change (w++(c++[])).Nodup
    simp only [List.append_nil]
    exact List.nodup_append.mpr ⟨h,hn,fun _ ha _ hb he => hc ha (he.symm ▸ hb)⟩
  let out := a :: (T.tail ++ T.root :: tail)
  let join : VertexJoin a T.root [w,c] [out] :=
    { first := {beforeA := [], afterA := tail, rest := [c], extracted := .refl _}
      second := {beforeA := [], afterA := T.tail, rest := [], extracted := .refl _}
      merged := by simp [out,Front.tail] }
  have hw : weave T.ps (cycleArcs w) = cycleArcs w := by
    apply weave_fixes
    intro p hp hf
    exact hd (mem_cycleArcs hp).1 (active_mem T.ends hf)
  refine
    { boundary := w
      interior := T.vs
      edges := T.ps ++ [(a,T.root)]
      faces := [out]
      localDarts := ?_
      eligible := ?_
      localBook := ?_
      disk_counts := ?_ }
  · rw [pd_append]
    change (pairedDarts T.ps ++ [a,T.root]).Nodup
    refine List.nodup_append.mpr ⟨T.ribbons,by simp [hab],?_⟩
    intro x hx y hy he
    subst y
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hd List.mem_cons_self (active_mem T.ends hx)
    · obtain rfl := List.mem_singleton.mp hy
      exact T.free hx
  · intro p hp
    rcases List.mem_append.mp hp with hi|hr
    · obtain ⟨h₁,h₂,hn⟩ := T.ends p hi
      exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂,hn⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨List.mem_append_left _ List.mem_cons_self,List.mem_append_right _ hroot,hab⟩
  · rw [weave_append,weave_append_arcs,hw]
    have H := weave_preserves_perm [(a,T.root)] (T.contour.append_left (cycleArcs w))
    exact H.trans (by
      simpa only [weave, faceArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil] using join.arc_perm hflat)
  · simp [T.span,Nat.add_comm]

theorem Stem.mount_word_spec (T : Stem α) (a : α) (tail : List α)
    (h : (a::tail).Nodup) (hd : List.Disjoint (a::tail) T.vs.flatten) :
    (T.mount_word a tail h hd).boundary = a::tail ∧
      (T.mount_word a tail h hd).faces = [a :: (T.tail ++ T.root :: tail)] ∧
      (T.mount_word a tail h hd).interior = T.vs ∧
      (T.mount_word a tail h hd).edges = T.ps ++ [(a,T.root)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms Stem.mount_word
end
end Kuratowski.Rotation.Graft
