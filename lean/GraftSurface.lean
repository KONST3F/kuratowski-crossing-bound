import GraftAt
import Kuratowski.SpanningExtraction

namespace Kuratowski.Rotation.Graft
open Classical RoomSeams RoomSplice SpanningExtraction
noncomputable section
variable {α : Type} [DecidableEq α]

structure Surface (α : Type) [DecidableEq α] where
  vs : FaceBook α
  fs : FaceBook α
  ps : List (α×α)
  clean : vs.flatten.Nodup
  live : ∀ u ∈ vs, u ≠ []
  faces : ∀ u ∈ fs, u ≠ []
  connected : Connected vs ps
  distinct : (pairedDarts ps).Nodup
  ends : admissiblePairs vs.flatten ps
  trace : (weave ps (faceArcs vs)).Perm (faceArcs fs)
  euler : fs.length + vs.length = ps.length+2

theorem Surface.faceInventory (B : Surface α) : B.vs.flatten.Perm B.fs.flatten := by
  have H := B.trace
  rw [weave_is_treeMate] at H
  exact same_darts_of_src_perm _ _ _ H

omit [DecidableEq α] in
private theorem reach_mono {A B : FaceBook α} {ps qs : List (α×α)}
    (hV : ∀ u ∈ A, u∈B) (hP : ∀ p∈ps, p∈qs)
    {a b : α} (r : ForestReach A ps a b) : ForestReach B qs a b := by
  induction r with
  | refl a => exact .refl a
  | vertex h =>
    obtain ⟨u,hu,ha,hb⟩ := h
    exact .vertex ⟨u,hV u hu,ha,hb⟩
  | edge h => exact .edge (hP _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

def idle (u : List α) : Chamber (α:=α) where
  boundary := u
  interior := []
  edges := []
  faces := [u]
  localDarts := List.nodup_nil
  eligible := by simp [admissiblePairs]
  localBook := by simp [faceArcs,weave]
  disk_counts := rfl

private theorem idle_totals (l : FaceBook α) :
    allInterior (l.map idle) = [] ∧ allEdges (l.map idle) = [] ∧
      allFaces (l.map idle) = l ∧ allWork (l.map idle) = l.flatten := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons u l ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [allInterior,allEdges,allFaces,allWork] at h₁ h₂ h₃ h₄
    simp [allInterior,allEdges,allFaces,allWork,idle,Chamber.work,h₁,h₂,h₃,h₄]

omit [DecidableEq α] in
private theorem idle_expansion (l : FaceBook α) :
    expandBook (fun _ => []) l = l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have e : expandWord (fun _ => []) u = u := by simp [expandWord]
    simp only [expandBook,List.map_cons] at *
    rw [e,ih]

omit [DecidableEq α] in
theorem avoid_parts {x : α} {l r : FaceBook α} {p q : List α}
    (h : (l++(p++x::q)::r).flatten.Nodup) :
    x ∉ (l++r).flatten ∧ x∉p ∧ x∉q := by
  have hf : l.flatten ++ ((p++x::q) ++ r.flatten) = (l++(p++x::q)::r).flatten := by
    simp
  rw [← hf] at h
  have H := List.nodup_append.mp h
  have K := List.nodup_append.mp H.2.1
  have J := List.nodup_append.mp K.1
  refine ⟨?_,?_,(List.nodup_cons.mp J.2.1).1⟩
  · intro hm
    rw [List.flatten_append] at hm
    rcases List.mem_append.mp hm with hm|hm
    · exact H.2.2 _ hm _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) rfl
    · exact K.2.2 _ (List.mem_append_right _ List.mem_cons_self) _ hm rfl
  · exact fun hp => J.2.2 _ hp _ List.mem_cons_self rfl

def Surface.attach_at (B : Surface α) (T : Stem α) (hTC : Connected T.vs T.ps) (hTL : ∀ u ∈ T.vs, u ≠ [])
    (a : α) (left right : FaceBook α) (p q : List α)
    (hword : B.fs = left++(p++a::q)::right)
    (hfree : a ∉ pairedDarts B.ps) (hdisj : List.Disjoint B.vs.flatten T.vs.flatten) :
    Surface α := by
  have hfn : B.fs.flatten.Nodup := B.faceInventory.nodup B.clean
  have hm : p++a::q ∈ B.fs := by
    rw [hword,List.mem_append]
    exact .inr List.mem_cons_self
  have hw : (p++a::q).Nodup := (List.nodup_flatten.mp hfn).1 _ hm
  have hd : List.Disjoint (p++a::q) T.vs.flatten := fun _ h =>
    hdisj (B.faceInventory.mem_iff.mpr (List.mem_flatten.mpr ⟨_,hm,h⟩))
  let C := T.mount_at a p q hw hd
  let chambers := left.map idle ++ C :: right.map idle
  let newFaces := left ++ (p++a::(T.tail++T.root::q)) :: right
  let link : α×α := (a,T.root)
  have hc : allInterior chambers = T.vs ∧ allEdges chambers = T.ps++[link] ∧ allFaces chambers = newFaces := by
    simp only [chambers,allInterior,allEdges,allFaces,List.flatMap_append,List.flatMap_cons]
    have Hl := idle_totals left
    have Hr := idle_totals right
    simp only [allInterior,allEdges,allFaces] at Hl Hr
    simp only [Hl.1,Hl.2.1,Hl.2.2.1,Hr.1,Hr.2.1,Hr.2.2.1,List.nil_append,List.append_nil]
    exact ⟨rfl,rfl,rfl⟩
  have hn : (allWork chambers).Nodup := by
    have H : allWork chambers = left.flatten ++ ((p++a::q) ++ T.vs.flatten) ++ right.flatten := by
      simp only [chambers,allWork,List.flatMap_append,List.flatMap_cons]
      have h₁ := (idle_totals left).2.2.2
      have h₂ := (idle_totals right).2.2.2
      unfold allWork at h₁ h₂
      rw [h₁,h₂]
      change left.flatten ++ (((p++a::q) ++ T.vs.flatten) ++ right.flatten) = _
      simp only [List.append_assoc]
    rw [H]
    have H' : (left.flatten ++ ((p++a::q) ++ T.vs.flatten) ++ right.flatten).Perm
        (B.fs.flatten ++ T.vs.flatten) := by
      rw [hword]
      simp only [List.flatten_append,List.flatten_cons]
      apply Multiset.coe_eq_coe.mp
      simp only [← Multiset.coe_add]
      abel
    exact H'.nodup_iff.mpr (List.nodup_append.mpr ⟨hfn,T.fresh,
      fun _ hx _ hy he => hdisj (B.faceInventory.mem_iff.mpr hx) (he.symm ▸ hy)⟩)
  have hB : chambers.map Chamber.boundary = expandBook (fun _ => []) B.fs := by
    rw [idle_expansion,hword]
    simp [chambers,idle,List.map_map,Function.comp_def,C,Stem.mount_at]
  have hi : ∀ x∈(allInterior chambers).flatten, x∉pairedDarts B.ps := by
    rw [hc.1]
    exact fun _ hx h => hdisj (active_mem B.ends h) hx
  have H := glue_room_books B.vs B.fs B.ps (fun _ => []) chambers (by simp) hi hB hn B.trace B.euler
  rw [hc.1,hc.2.1,hc.2.2] at H
  have H' : (weave (B.ps ++ (T.ps ++ [link])) (faceArcs (B.vs++T.vs))).Perm (faceArcs newFaces) ∧
    newFaces.length + (B.vs++T.vs).length = (B.ps++(T.ps++[link])).length+2 := by
    simpa only [Function.comp_def,idle_expansion] using H
  have ha : a ∈ B.vs.flatten :=
    B.faceInventory.mem_iff.mpr (List.mem_flatten.mpr ⟨_,hm,List.mem_append_right _ List.mem_cons_self⟩)
  have hb : T.root ∈ T.vs.flatten := T.inventory.mem_iff.mpr List.mem_cons_self
  have hne : a ≠ T.root := fun h => hdisj ha (h.symm ▸ hb)
  refine { vs := B.vs++T.vs, fs := newFaces, ps := B.ps++(T.ps++[link])
           clean := ?_, live := ?_, faces := ?_, connected := ?_,
           distinct := ?_, ends := ?_, trace := H'.1, euler := H'.2 }
  · rw [List.flatten_append,List.nodup_append]
    exact ⟨B.clean,T.fresh,fun _ ha _ hb he => hdisj ha (he.symm ▸ hb)⟩
  · intro u hu
    rcases List.mem_append.mp hu with hm|hm
    · exact B.live _ hm
    · exact hTL _ hm
  · intro u hu
    simp only [newFaces,List.mem_append,List.mem_cons] at hu
    rcases hu with hu|(rfl|hu)
    · exact B.faces u (hword ▸ List.mem_append_left _ hu)
    · simp
    · exact B.faces u (hword ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  · intro x hx y hy
    rw [List.flatten_append] at hx hy
    have reach (x) (hx : x∈B.vs.flatten ++ T.vs.flatten) :
        ForestReach (B.vs++T.vs) (B.ps++(T.ps++[link])) x a := by
      rcases List.mem_append.mp hx with hx|hx
      · exact reach_mono (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
          (B.connected x hx a ha)
      · have hr : ForestReach (B.vs++T.vs) (B.ps++(T.ps++[link])) x T.root := reach_mono (fun _ h => List.mem_append_right _ h)
          (fun _ h => List.mem_append_right _ (List.mem_append_left _ h)) (hTC x hx T.root hb)
        exact .trans hr (.symm (.edge (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self link)))))
    exact .trans (reach x hx) (.symm (reach y hy))
  · rw [show ∀ x y : List (α×α), pairedDarts (x++y) = pairedDarts x ++ pairedDarts y from (fun _ _ => List.flatMap_append)]
    refine List.nodup_append.mpr ⟨B.distinct,C.localDarts,?_⟩
    intro x hx y hy he
    subst y
    rw [show ∀ x y : List (α×α), pairedDarts (x++y) = pairedDarts x ++ pairedDarts y from (fun _ _ => List.flatMap_append)] at hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hdisj (active_mem B.ends hx) (active_mem T.ends hy)
    · change x∈[a,T.root] at hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hfree hx
      · obtain rfl := List.mem_singleton.mp hy
        exact hdisj (active_mem B.ends hx) hb
  · intro x hx
    rw [List.flatten_append]
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨h₁,h₂,hn⟩ := B.ends x hx
      exact ⟨List.mem_append_left _ h₁,List.mem_append_left _ h₂,hn⟩
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨h₁,h₂,hn⟩ := T.ends x hx
      exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂,hn⟩
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨List.mem_append_left _ ha,List.mem_append_right _ hb,hne⟩

end
end Kuratowski.Rotation.Graft
