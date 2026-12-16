import Kuratowski.MarkedRename
import K33NativeCut

/-! Literal one-path payments on K₃,₃ after carrier normalisation. -/
namespace Kuratowski.OnePart.Six
open Classical K33NativeCut K33Attachments K33Attachments.Expanded
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
abbrev Edge := Kind.K33.Edge
abbrev Node := Kind.K33.Vertex
variable {W F : Type} {G : Graph W F} {D : Subdivision Kind.K33.graph G}
variable {x y : W} {T : Finset F}

theorem head (hx : (D.wire (markP .head)).Interior x)
    (h : Link D (D.branch (.inl 0 : Fin 3 ⊕ Fin 3)) x T) :
    Keeps G D.edges T ∅ ∧ ∀ {i : Edge} {e}, i.1 ≠ 0 → e ∈ (D.wire i).edges →
      Keeps G D.edges T {e} := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  let M : Marks D .head := ⟨i,0,h₀,h₁,fun hn => (hn rfl).elim,fun hn => (hn rfl).elim⟩
  change Link D M.start M.finish T at h
  obtain ⟨P,rfl,hP⟩ := h
  refine ⟨Keeps.of_subdivision _ (M.native_witness_exterior P hP 0) (Finset.empty_subset _),?_⟩
  intro j e ho he
  obtain ⟨B,hbe,hb⟩ := M.native_head_crossing P hP ho he
  exact Keeps.of_subdivision B hb (Finset.singleton_subset_iff.mpr hbe)

theorem marked {s : Shape} (hs : s ≠ .head) (hx : (D.wire (markP s)).Interior x)
    (hy : (D.wire (markQ s)).Interior y) (h : Link D x y T) :
    Offers D T (fun _ => True) := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  obtain ⟨j,g₀,g₁,rfl⟩ := interior_index hy
  let M : Marks D s := ⟨i,j,h₀,h₁,fun _ => g₀,fun _ => g₁⟩
  have ha : M.start = (D.wire (markP s)).vertex i := by
    cases s
    · contradiction
    · rfl
    · rfl
  have hb : M.finish = (D.wire (markQ s)).vertex j := by
    cases s
    · contradiction
    · rfl
    · rfl
  rw [← ha,← hb] at h
  obtain ⟨P,rfl,hP⟩ := h
  have pos : 0 < variants s := by cases s <;> decide
  refine ⟨Keeps.of_subdivision _ (M.native_witness_exterior P hP ⟨0,pos⟩)
    (Finset.empty_subset _),?_,?_⟩
  · intro l e _ he
    obtain ⟨B,hbe,hb⟩ := M.native_marks_one_crossing P hP hs he
    exact Keeps.of_subdivision B hb (Finset.singleton_subset_iff.mpr hbe)
  · intro l m e f _ _ hn he hf
    obtain ⟨B,C,hbc,hbe,hcf,hb,hc⟩ := M.native_marks_two_crossings P hP hs hn he hf
    exact KeepsTwo.of_subdivisions B C hb hc hbe hcf hbc

#print axioms head
#print axioms marked
end
end Kuratowski.OnePart.Six
