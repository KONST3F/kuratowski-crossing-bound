import Kuratowski.SeamMap
import Kuratowski.SeamBook

/-! Forget the typed vertices and recover a spherical coloured scene.
A coloured dart is always represented by an actual labelled edge,
including when the Euler witness contains extra unlabelled pairs. -/
namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
variable {V E : Type} {G : Graph V E} {F : Finset E}

theorem of_decorated (D : Decorated G F) : Real (D.fs.map (List.map D.read.colour)) := by
  let : DecidableEq D.α := D.deq
  have hc (a : D.α) (ha : a ∈ D.fs.flatten) (hn : D.read.colour a ≠ none) :
      a ∈ pairedDarts (D.tree ++ D.chords) ∧
      D.read.colour a = D.read.colour (treeMate (D.tree ++ D.chords) a) := by
    obtain ⟨t,ht⟩ := D.read.covered a ha hn
    have hu := D.darts.ribbon t
    constructor
    · rcases hu with hs | hs
      · exact List.mem_flatMap.mpr ⟨_,hs,by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using ht⟩
      · exact List.mem_flatMap.mpr ⟨_,hs,by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using ht.symm⟩
    · rcases ht with rfl | rfl
      · rw [treeMate_of_chord D.book.ribbons_nodup hu]
        exact D.read.paired t
      · rw [treeMate_of_chord D.book.ribbons_nodup (hu.elim Or.inr Or.inl)]
        exact (D.read.paired t).symm
  have hp (p : D.α × D.α) (h : p ∈ D.tree ++ D.chords) :
      D.read.colour p.1 = D.read.colour p.2 := by
    obtain ⟨x,y⟩ := p
    have he := D.book.ends_admissible _ h
    by_cases h₁ : D.read.colour x = none
    · by_cases h₂ : D.read.colour y = none
      · exact h₁.trans h₂.symm
      have hh := (hc y he.2.1 h₂).2
      rw [treeMate_right_of_mem D.book.ribbons_nodup h] at hh
      exact hh.symm
    · have hh := (hc x he.1 h₁).2
      rw [treeMate_left_of_mem D.book.ribbons_nodup h] at hh
      exact hh
  let S : Scene D.α F :=
    { W := D.fs
      ps := D.tree ++ D.chords
      faces := D.book.faces
      ink := D.read.colour
      clean := D.book.wordNodup
      words := D.book.words_nonempty
      live := by
        intro h
        have hn := D.book.spanning_count
        rw [h,List.length_nil] at hn
        omega
      fresh := D.book.ribbons_nodup
      fit := D.book.ends_admissible
      conn := Seam.connected_via D.book (fun p h => .edge h)
      ne := D.book.faces_nonempty
      arcs := D.book.successor_rel
      euler := D.book.euler_two
      paired := hp
      covered := fun a ha hn => (hc a ha hn).1 }
  exact S.real

#print axioms of_decorated
end
end Kuratowski.Rotation.Painted
