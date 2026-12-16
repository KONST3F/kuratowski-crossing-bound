import Kuratowski.MarkedRename
import K5NativeCut

/-! Literal one-path payments on K₅ after carrier normalisation. -/
namespace Kuratowski.OnePart.Five
open Classical K5NativeCut K5Attachments K5Attachments.Expanded
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
abbrev Edge := Kind.K5.Edge
local instance : DecidableEq Edge := inferInstanceAs (DecidableEq {p : Fin 5 × Fin 5 // p.1 < p.2})
abbrev h02 : Edge := ⟨(0,2),by decide⟩
abbrev h12 : Edge := ⟨(1,2),by decide⟩
abbrev h34 : Edge := ⟨(3,4),by decide⟩

def code (j : Edge) : ℕ := FiniteRoutes.side j.val.1.val j.val.2.val

theorem code_inj : Function.Injective code := by
  change ∀ i j, code i = code j → i=j
  decide +kernel

def admissible (j : Edge) : Prop := j≠h12 ∧ j≠h34

theorem allowed {r : AddExternal.OldE .adjacent} (h : admissible (K5NativeCut.owner r)) :
    allowedA r.val := by
  have hc : carrier .adjacent r.val.val = code (K5NativeCut.owner r) :=
    Marks.carrier_of_owner .adjacent r
  exact ⟨r.property, fun he => h.1 (code_inj (hc.symm.trans he)),
    fun he => h.2 (code_inj (hc.symm.trans he))⟩

variable {W F : Type} {G : Graph W F} {D : Subdivision Kind.K5.graph G}
variable {x y : W} {T : Finset F}

theorem head (hx : (D.wire markP).Interior x) (h : Link D (D.branch (2:Fin 5)) x T) :
    Keeps G D.edges T ∅ ∧ ∀ {i e}, i≠h02 → admissible i → e ∈ (D.wire i).edges →
      Keeps G D.edges T {e} := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  let M : Marks D .head := ⟨i,0,h₀,h₁,fun hn => (hn rfl).elim,fun hn => (hn rfl).elim⟩
  change Link D M.start M.finish T at h
  obtain ⟨P,rfl,hP⟩ := h
  refine ⟨Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.empty_subset _),?_⟩
  intro j e ho ha he
  obtain ⟨r,hr,hre⟩ := M.native_piece_for_edge he
  have hc : carrier .head r.val.val = code j := by rw [Marks.carrier_of_owner _ r,hr]; rfl
  have hu := head_retains r.val r.property (fun h => ho (code_inj (hc.symm.trans h)))
    (fun h => ha.1 (code_inj (hc.symm.trans h))) (fun h => ha.2 (code_inj (hc.symm.trans h)))
  exact Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.singleton_subset_iff.mpr
    (retains _ 0 hu (M.attachment_piece_mem P hP hre)))

theorem adjacent (hx : (D.wire markP).Interior x) (hy : (D.wire (markQ .adjacent)).Interior y)
    (h : Link D x y T) : Offers D T admissible := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  obtain ⟨j,g₀,g₁,rfl⟩ := interior_index hy
  let M : Marks D .adjacent := ⟨i,j,h₀,h₁,fun _ => g₀,fun _ => g₁⟩
  change Link D M.start M.finish T at h
  obtain ⟨P,rfl,hP⟩ := h
  refine ⟨Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.empty_subset _),?_,?_⟩
  · intro l e ho he
    obtain ⟨r,hr,hre⟩ := M.native_piece_for_edge he
    have hu := adjacent_retains_one r.val (allowed (hr.symm ▸ ho))
    rcases hu with hu|hu
    · exact Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.singleton_subset_iff.mpr
        (retains _ 0 hu (M.attachment_piece_mem P hP hre)))
    · exact Keeps.of_subdivision _ (M.native_witness_exterior P hP 1) (Finset.singleton_subset_iff.mpr
        (retains _ 1 hu (M.attachment_piece_mem P hP hre)))
  · intro l m e f hl hm hn he hf
    obtain ⟨r,hr,hre⟩ := M.native_piece_for_edge he
    obtain ⟨s,hs,hsf⟩ := M.native_piece_for_edge hf
    have hc : carrier .adjacent r.val.val ≠ carrier .adjacent s.val.val := by
      rw [Marks.carrier_of_owner _ r,Marks.carrier_of_owner _ s,hr,hs]
      exact fun he => hn (code_inj he)
    obtain ⟨c,d,hcd,hce,hdf,_⟩ := adjacent_two_crossings (M.attachment P hP)
      (allowed (r:=r) (hr.symm ▸ hl)) (allowed (r:=s) (hs.symm ▸ hm)) hc
      (M.attachment_piece_mem P hP hre) (M.attachment_piece_mem P hP hsf)
    exact KeepsTwo.of_subdivisions _ _ (M.native_witness_exterior P hP c)
      (M.native_witness_exterior P hP d) hce hdf hcd

theorem separated (hx : (D.wire markP).Interior x) (hy : (D.wire (markQ .disjoint)).Interior y)
    (h : Link D x y T) : Offers D T (fun _ => True) := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  obtain ⟨j,g₀,g₁,rfl⟩ := interior_index hy
  let M : Marks D .disjoint := ⟨i,j,h₀,h₁,fun _ => g₀,fun _ => g₁⟩
  change Link D M.start M.finish T at h
  obtain ⟨P,rfl,hP⟩ := h
  have both {l m : Edge} {e f : F} (he : e ∈ (D.wire l).edges) (hf : f ∈ (D.wire m).edges) :
      KeepsTwo G D.edges P.edges e f := by
    obtain ⟨r,_,hre⟩ := M.native_piece_for_edge he
    obtain ⟨s,_,hsf⟩ := M.native_piece_for_edge hf
    obtain ⟨c,d,hcd,hce,hdf⟩ := disjoint_two_crossings (M.attachment P hP) r.property s.property
      (M.attachment_piece_mem P hP hre) (M.attachment_piece_mem P hP hsf)
    exact KeepsTwo.of_subdivisions _ _ (M.native_witness_exterior P hP c)
      (M.native_witness_exterior P hP d) hce hdf hcd
  exact ⟨Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.empty_subset _),
    fun _ he => (both he he).left,fun _ _ _ he hf => both he hf⟩

#print axioms head
#print axioms adjacent
#print axioms separated
end
end Kuratowski.OnePart.Five
