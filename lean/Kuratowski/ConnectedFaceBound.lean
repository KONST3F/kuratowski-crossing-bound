import Kuratowski.SpanningExtraction

/-! Connected rotation books have Euler characteristic at most two.
An exact split of a single owner or face word preserves all other words. -/
namespace Kuratowski.Rotation.FaceSimplicity
open scoped Classical
noncomputable section
variable {A : Type} [DecidableEq A]

/-- The bound uses a derived spanning tree and finite face transpositions. -/
theorem connected_euler_bound (W F : FaceBook A) (es : List (A×A))
    (hN : W.flatten.Nodup) (hNE : ∀ w∈W,w≠[]) (hW : W≠[])
    (he : (pairedDarts es).Nodup) (hP : admissiblePairs W.flatten es)
    (hc : SpanningExtraction.Connected W es)
    (hFN : F.flatten.Nodup) (hFNE : ∀ f∈F,f≠[])
    (hA : (weave es (faceArcs W)).Perm (faceArcs F)) :
    F.length+W.length≤es.length+2 := by
  obtain ⟨T,R,hPerm,hAcyc,hSpan⟩ := SpanningExtraction.spanning_ribbons W es hW hN hNE he hP hc
  have he' : (pairedDarts (T++R)).Nodup := (hPerm.flatMap_right _).nodup_iff.mpr he
  have hh : (pairedDarts T ++ pairedDarts R).Nodup := by simpa [pairedDarts] using he'
  have hP' : admissiblePairs W.flatten (T++R) :=
    fun p hp => hP _ (hPerm.mem_iff.mp hp)
  have ht : admissiblePairs W.flatten T := fun p hp => hP' _ (List.mem_append_left _ hp)
  have hr : admissiblePairs W.flatten R := fun p hp => hP' _ (List.mem_append_right _ hp)
  obtain ⟨b,_,hB,hPB,hNB,hEB⟩ := spanning_tree_boundary W T hN hNE
    (List.nodup_append.mp hh).1 ht hAcyc hSpan
  have hA' := hA
  rw [← weave_disjoint_perm hPerm he',weave_append] at hA'
  have hC := (weave_preserves_perm R hB).symm.trans hA'
  obtain ⟨Fs,hFs,hP',hFsN,hFsNE,hFsL⟩ := weave_faces R [b]
    (by simpa using hNB) (by simpa using hEB) (admissiblePairs_transfer (by simpa using hPB) hr)
  have hFC : F.length=Fs.length := same_face_count F Fs hFN hFsN hFNE hFsNE
    (hC.symm.trans (by simpa [faceArcs] using hFs))
  have hE := hPerm.length_eq
  simp only [List.length_append] at hE
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at hFsL
  omega

/-- Transpose the two outgoing successors in the same word. The only
changed word is split into two nonempty words. -/
theorem split_same_word (W : FaceBook A) (a b : A) (hN : W.flatten.Nodup)
    (hNE : ∀ w∈W,w≠[]) (hab : a≠b) (hSame : SameWord W a b) :
    ∃ U : FaceBook A, W.flatten.Perm U.flatten ∧ U.flatten.Nodup ∧ (∀ w∈U,w≠[]) ∧
      U.length=W.length+1 ∧
      ((faceArcs W).map (mapSource (swapDart a b))).Perm (faceArcs U) ∧
      ∀ w∈W, a∉w → w∈U := by
  obtain ⟨old,ho,ha,hb⟩ := hSame
  obtain ⟨fr⟩ := Front.exists_of_mem (List.mem_flatten.mpr ⟨old,ho,ha⟩)
  have hOrig : old=fr.original := shared_dart_same_face W old fr.original a hN ho
    fr.original_mem ha (by simp [Front.original])
  have hbr : b∈fr.rotated := fr.rotated_perm.mem_iff.mp (hOrig ▸ hb)
  have hbt : b∈fr.tail := by
    rcases List.mem_cons.mp hbr with h|h
    · exact (hab h.symm).elim
    · exact h
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hbt
  have hf : fr.rotated=a::(l++b::r) := congrArg (List.cons a) he
  have hFlat := fr.flat_perm
  rw [hf] at hFlat
  have hApart := hFlat.nodup_iff.mp hN
  obtain ⟨hl,hr⟩ := split_chunks_avoid a b l r (List.nodup_append.mp hApart).1
  have hRest := remaining_avoid_of_nodup a b (a::(l++b::r)) fr.rest hApart
    List.mem_cons_self (by simp)
  have hArc := fr.arc_perm
  rw [hf] at hArc
  let U := (a::r)::(b::l)::fr.rest
  have hA : ((faceArcs W).map (mapSource (swapDart a b))).Perm (faceArcs U) := by
    apply (hArc.map _).trans
    have H := (split_face a b l r hl hr).append (List.Perm.refl (faceArcs fr.rest))
    rw [List.map_append,swap_faceArcs_unchanged a b fr.rest hRest]
    simpa [U,faceArcs,List.append_assoc] using H
  have hD := same_darts_of_src_perm W U _ hA
  refine ⟨U,hD,hD.nodup_iff.mp hN,?_,?_,hA,?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · simp
    · rcases List.mem_cons.mp hw with rfl|hw
      · simp
      · exact hNE _ (fr.rest_mem hw)
  · have H := fr.len
    simp [U]
    omega
  · intro w hw hna
    have H := fr.extracted.mem_iff.mp hw
    rcases List.mem_cons.mp H with he|he
    · exact (hna (by rw [he]; simp)).elim
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

#print axioms connected_euler_bound
#print axioms split_same_word

end
end Kuratowski.Rotation.FaceSimplicity

