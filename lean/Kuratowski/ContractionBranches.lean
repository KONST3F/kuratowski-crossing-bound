import Kuratowski.ContractionPad

namespace Kuratowski.SplitRep
open scoped Classical
universe u v p q r s
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {V : Type u} {E : Type v} {W : Type p} {L : Type q} {B : Type r} {K : Type s}
variable {G : Graph V E} {Q : Graph W L} {H : Graph B K} {w : W}
variable (A : SplitRep G Q w) (c : V) (hc : c=A.left ∨ c=A.right)
variable (S : Subdivision H Q) (hI : ∀ j,¬(S.wire j).Interior w)

def retargetWire (j : K) :
    G.Path (fixed A c (S.branch (H.ends j).1)) (fixed A c (S.branch (H.ends j).2)) :=
  Classical.choose (retarget_exists A c hc (S.wire j) (hI j))

theorem retargetWire_edges (j : K) :
    (retargetWire A c hc S hI j).edges =
      (if NeedsBridge A c (S.wire j) then insert A.bridge ((S.wire j).edges.map A.repr)
        else (S.wire j).edges.map A.repr) :=
  (Classical.choose_spec (retarget_exists A c hc (S.wire j) (hI j))).1

theorem retargetWire_interior (j : K) (x : V)
    (h : (retargetWire A c hc S hI j).Interior x) :
    (S.wire j).Interior (A.back x) ∨ (NeedsBridge A c (S.wire j) ∧ A.back x=w ∧ x≠c) :=
  (Classical.choose_spec (retarget_exists A c hc (S.wire j) (hI j))).2 x h

def retargetSubdivision
    (unique : ∀ j k,NeedsBridge A c (S.wire j) → NeedsBridge A c (S.wire k) → j=k) :
    Subdivision H G where
  branch := ⟨fun a => fixed A c (S.branch a), fun {a b} h => S.branch.injective
    ((fixed_back A c hc (S.branch a)).symm.trans ((congrArg A.back h).trans (fixed_back A c hc (S.branch b))))⟩
  wire := retargetWire A c hc S hI
  interior_avoids_branch j a h := by
    rcases retargetWire_interior A c hc S hI j _ h with hi|⟨_,hw,hn⟩
    · exact S.interior_avoids_branch j a (fixed_back A c hc (S.branch a) ▸ hi)
    · have hh := (fixed_back A c hc (S.branch a)).symm.trans hw
      exact hn ((congrArg (fixed A c) hh).trans (fixed_w A c))
  internal_disjoint j k h x hx hy := by
    rcases retargetWire_interior A c hc S hI j x hx with hi|⟨hj,hw,hn⟩
    · rcases retargetWire_interior A c hc S hI k x hy with hj|⟨_,hw,hq⟩
      · exact S.internal_disjoint j k h _ hi hj
      · exact hI j (hw ▸ hi)
    · rcases retargetWire_interior A c hc S hI k x hy with hk|⟨hk,hw',hq⟩
      · exact hI k (hw ▸ hk)
      · exact h (unique j k hj hk)
  edge_disjoint j k h := by
    have hh : Disjoint ((S.wire j).edges.map A.repr) ((S.wire k).edges.map A.repr) := by
      apply Finset.disjoint_left.mpr
      intro f hf hg
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hf
      obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hg
      have hab := A.repr.injective (he.trans hb'.symm)
      exact Finset.disjoint_left.mp (S.edge_disjoint j k h) ha (hab.symm ▸ hb)
    have hbr (i : K) : A.bridge∉(S.wire i).edges.map A.repr := by
      intro hx
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp hx
      exact A.bridge_unused e he
    rw [retargetWire_edges,retargetWire_edges]
    by_cases hJ : NeedsBridge A c (S.wire j) <;> by_cases hK : NeedsBridge A c (S.wire k)
    · exact (h (unique j k hJ hK)).elim
    · rw [ite_eq_left hJ,ite_eq_right hK,Finset.disjoint_insert_left]
      exact ⟨hbr k,hh⟩
    · rw [ite_eq_right hJ,ite_eq_left hK,Finset.disjoint_insert_right]
      exact ⟨hbr j,hh⟩
    · rwa [ite_eq_right hJ,ite_eq_right hK]

#print axioms retargetSubdivision
end
end Kuratowski.SplitRep
