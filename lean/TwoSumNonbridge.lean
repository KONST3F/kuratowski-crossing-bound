import Kuratowski.ConnectedFaceBound

/-! In a connected spherical word system a nonseparating ribbon has its
two labelled darts on different face words. Unpairing retains the slots,
which makes this implication an Euler inequality on exactly the same vertices. -/
namespace Kuratowski.Rotation.TwoSumBook
open FaceSimplicity
variable {α : Type} [DecidableEq α]

theorem virtual_distinct_faces (W F : FaceBook α) (ps : List (α×α)) (a b : α)
    (hN : W.flatten.Nodup) (hNE : ∀ w∈W,w≠[]) (hW : W≠[])
    (hpN : (pairedDarts ((a,b)::ps)).Nodup) (hp : admissiblePairs W.flatten ((a,b)::ps))
    (hConn : SpanningExtraction.Connected W ps)
    (hFNE : ∀ f∈F,f≠[])
    (hBook : (weave ((a,b)::ps) (faceArcs W)).Perm (faceArcs F))
    (hE : F.length+W.length=((a,b)::ps).length+2) :
    ¬ SameWord F a b := by
  intro hSame
  have hn := hBook
  rw [weave_is_treeMate] at hn
  have hFN := (same_darts_of_src_perm W F _ hn).nodup_iff.mp hN
  obtain ⟨_,_,hab⟩ := hp (a,b) List.mem_cons_self
  obtain ⟨U,_,hUN,hUNE,hUL,hUA,_⟩ := split_same_word F a b hFN hFNE hab hSame
  have hPM : ((a,b)::ps).Perm (ps++[(a,b)]) := List.perm_append_comm (l₁:=[(a,b)]) (l₂:=ps)
  have hSwap := hBook
  rw [weave_disjoint_perm hPM hpN,weave_append,weave_cons_pair] at hSwap
  change ((weave ps (faceArcs W)).map (mapSource (swapDart a b))).Perm (faceArcs F) at hSwap
  have hU := (hSwap.map (mapSource (swapDart a b))).trans hUA
  rw [edge_source_swap_inverse] at hU
  have hPS : (pairedDarts ps).Nodup :=
    (List.nodup_append.mp hpN).2.1
  have hb := connected_euler_bound W U ps hN hNE hW hPS
    (fun p h => hp p (List.mem_cons_of_mem _ h)) hConn hUN hUNE hU
  simp only [List.length_cons] at hE
  omega

omit [DecidableEq α] in
/-- Normalize two distinguished darts to the heads of their distinct faces,
keeping every other face and all cyclic successor arcs. -/
theorem normalize_two (F : FaceBook α) (a b : α) (ha : a∈F.flatten) (hb : b∈F.flatten)
    (hN : F.flatten.Nodup) (hDiff : ¬ SameWord F a b) :
    ∃ U V R, (faceArcs F).Perm (faceArcs ((a::U)::(b::V)::R)) ∧
      F.flatten.Perm (((a::U)::(b::V)::R).flatten) ∧ F.length=R.length+2 ∧
      (∀ w∈R,w∈F) := by
  classical
  obtain ⟨U,T,hA,hW,hL,hRT⟩ := normalize_front a F ha
  have hbT : b∈T.flatten := by
    have H := hA.mem_iff.mp hb
    rcases List.mem_cons.mp H with (he|he)
    · exact (hDiff ⟨_,(List.mem_flatten.mp ha).choose_spec.1,(List.mem_flatten.mp ha).choose_spec.2,
        he.symm ▸ (List.mem_flatten.mp ha).choose_spec.2⟩).elim
    rcases List.mem_append.mp he with (he|he)
    · have hFN := hA.nodup_iff.mp hN
      have hNF := show (((a::U)::T) : FaceBook α).flatten.Nodup from hFN
      obtain ⟨w,hw,hwa⟩ := List.mem_flatten.mp ha
      have hMembers := face_members_of_common_dart F ((a::U)::T) hN hNF hW w (a::U) hw
        List.mem_cons_self a hwa List.mem_cons_self
      exact (hDiff ⟨w,hw,hwa,(hMembers b).mpr (List.mem_cons_of_mem _ he)⟩).elim
    · exact he
  obtain ⟨V,R,hB,hT,hLen,hRR⟩ := normalize_front b T hbT
  exact ⟨U,V,R,hW.trans (hT.append_left (cycleArcs (a::U))),
    hA.trans (hB.append_left (a::U)),by omega,fun w hw => hRT w (hRR w hw)⟩

#print axioms virtual_distinct_faces
#print axioms normalize_two
end Kuratowski.Rotation.TwoSumBook
