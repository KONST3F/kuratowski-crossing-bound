import Kuratowski.PlanarizationBridge
import TwoSumNonbridge

/-! Opening a nonseparating ribbon in a typed Euler book. The normalization
keeps the original darts, the cyclic successor data, and all untouched words.
No planar drawing is substituted for the rotation certificate. -/
namespace Kuratowski.Rotation.Seam
open Classical FaceSimplicity SpanningExtraction
noncomputable section
variable {α : Type}

theorem log_lift {W B C : FaceBook α} {ps qs : List (α × α)} (J : JoinLog B ps C)
    (hv : ∀ a b, SameWord B a b → ForestReach W qs a b)
    (he : ∀ p ∈ ps, ForestReach W qs p.1 p.2) :
    ∀ a b, SameWord C a b → ForestReach W qs a b := by
  induction J with
  | nil => exact hv
  | @cons B M C a b rest j _ ih =>
    apply ih _ (fun p hp => he p (List.mem_cons_of_mem _ hp))
    intro x y h
    have H := j.sameWord_reaches qs hv x y h
    clear h
    induction H with
    | refl => exact .refl _
    | vertex h => exact .vertex h
    | edge h =>
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact he _ List.mem_cons_self
      · exact .edge h
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

variable [DecidableEq α] {W : FaceBook α} {T H : List (α × α)}
variable (Q : EulerBook W T H)

include Q in
theorem connected_via {ps : List (α × α)}
    (he : ∀ p ∈ T ++ H, ForestReach W ps p.1 p.2) :
    Connected W ps := by
  let R := Q.retained
  intro a ha b hb
  exact log_lift R.record (fun _ _ h => .vertex h)
    (fun p hp => he p (List.mem_append_left _ hp)) a b
    ⟨_,List.mem_cons_self,R.cells.darts.mem_iff.mp ha,R.cells.darts.mem_iff.mp hb⟩

include Q in
theorem erase_connected {a b : α} (hp : (a,b) ∈ T ++ H)
    (h : ForestReach W ((T ++ H).erase (a,b)) a b) :
    Connected W ((T ++ H).erase (a,b)) := by
  apply connected_via Q
  intro p hq
  rcases List.mem_cons.mp ((List.perm_cons_erase hp).mem_iff.mp hq) with rfl | hs
  · exact h
  · exact .edge hs

theorem different_faces {a b : α} (hp : (a,b) ∈ T ++ H)
    (hR : Connected W ((T ++ H).erase (a,b))) :
    ¬ SameWord Q.faces a b := by
  have P := List.perm_cons_erase hp
  have hn : (pairedDarts ((a,b)::(T++H).erase (a,b))).Nodup := by
    unfold pairedDarts
    exact (P.flatMap (fun _ _ => List.Perm.refl _)).nodup_iff.mp Q.ribbons_nodup
  have hW : W ≠ [] := by
    intro he
    have h := Q.spanning_count
    rw [he,List.length_nil] at h
    omega
  apply TwoSumBook.virtual_distinct_faces _ _ _ a b Q.wordNodup Q.words_nonempty hW hn
    (fun p hp' => Q.ends_admissible p (P.mem_iff.mpr hp')) hR Q.faces_nonempty
  · rw [← weave_disjoint_perm P Q.ribbons_nodup]
    exact Q.successor_rel
  · rw [← P.length_eq]
    exact Q.euler_two

def Front (W : FaceBook α) (a b : α) (U V : List α) (R : FaceBook α) : Prop :=
  (faceArcs W).Perm (faceArcs ((a::U)::(b::V)::R)) ∧
  W.flatten.Perm (((a::U)::(b::V)::R).flatten) ∧ W.length = R.length + 2 ∧
  (∀ w∈R, w∈W)

theorem vertex_face_fronts {a b : α} (hp : (a,b) ∈ T ++ H)
    (hR : Connected W ((T ++ H).erase (a,b))) (hv : ¬ SameWord W a b) :
    (∃ U V R, Front W a b U V R) ∧ (∃ X Y S, Front Q.faces a b X Y S) := by
  obtain ⟨ha,hb,_⟩ := Q.ends_admissible _ hp
  have hP := Q.successor_rel
  rw [weave_is_treeMate] at hP
  have he := same_darts_of_src_perm W Q.faces _ hP
  exact ⟨TwoSumBook.normalize_two W a b ha hb Q.wordNodup hv,
    TwoSumBook.normalize_two _ a b (he.mem_iff.mp ha) (he.mem_iff.mp hb) Q.faces_nodup
      (different_faces Q hp hR)⟩

#print axioms connected_via
#print axioms vertex_face_fronts
end
end Kuratowski.Rotation.Seam
