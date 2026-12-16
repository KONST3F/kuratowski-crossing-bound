import Kuratowski.SupportMass

/-!
Preservation of inseparability under the two induction steps internal to
a block. Consequently rotation-system surgery, if used, never needs
isolated components or a disjoint-union operation.
-/
namespace Kuratowski.SupportCuts
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F A B : Finset E}

theorem Thin.flip (h : Thin G A B) : Thin G B A :=
  fun x y h₁ h₂ h₃ h₄ => h x y h₂ h₁ h₄ h₃

theorem NoThin.parallel_erase (h : NoThin G F) {a b : E} (ha : a∈F) (hb : b∈F)
    (hne : a≠b) (hp : G.Parallel a b) : NoThin G (F.erase b) := by
  have move {x} (hx : G.Incident b x) : G.Incident a x := by
    rcases hp with he|he <;> rw [Graph.Incident,he]
    · exact hx
    · exact Or.symm hx
  have first {X Y : Finset E} (hu : X ∪ Y = F.erase b)
      (hd : Disjoint X Y) (hy : Y.Nonempty) (hx : a∈X) (ht : Thin G X Y) : False := by
    have hu' : insert b X ∪ Y = F := by
      rw [Finset.insert_union,hu,Finset.insert_erase hb]
    have hd' : Disjoint (insert b X) Y := by
      refine Finset.disjoint_insert_left.mpr ⟨?_,hd⟩
      intro hi
      have hm : b ∈ X ∪ Y := Finset.mem_union_right _ hi
      rw [hu] at hm
      exact (Finset.notMem_erase _ _) hm
    have lift {x} : Touch G (insert b X) x → Touch G X x := by
      rintro ⟨e,he,hi⟩
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨a,hx,move hi⟩
      · exact ⟨e,he,hi⟩
    exact h _ _ hu' hd' (Finset.insert_nonempty _ _) hy
      (fun x y h₁ h₂ h₃ h₄ => ht x y (lift h₁) h₂ (lift h₃) h₄)
  intro X Y hu hd hx hy ht
  have ia : a∈X ∪ Y := hu.symm ▸ Finset.mem_erase.mpr ⟨hne,ha⟩
  rcases Finset.mem_union.mp ia with hax|hay
  · exact first hu hd hy hax ht
  · exact first ((Finset.union_comm _ _).trans hu) hd.symm hx hay ht.flip

def raw (A : Finset E) (C : Finset (Option E)) := A.filter fun e => some e ∈ C

theorem raw_sub {C : Finset (Option E)} : raw A C ⊆ A := Finset.filter_subset _ _

theorem raw_touch {C : Finset (Option E)} {s t x : V}
    (hx : Touch G (raw A C) x) : Touch (G.addVirtual s t) C x := by
  obtain ⟨e,he,hi⟩ := hx
  exact ⟨some e,(Finset.mem_filter.mp he).2,hi⟩

theorem NoThin.augment_left (h : NoThin G (A ∪ B)) (hd : Disjoint A B)
    (hb : B.Nonempty) {s t : V} (hc : ∀ x, Touch G A x → Touch G B x → x=s ∨ x=t) :
    NoThin (G.addVirtual s t) (augmented A) := by
  have first {X Y : Finset (Option E)} (hu : X ∪ Y = augmented A)
      (hxy : Disjoint X Y) (hy : Y.Nonempty) (hx : none∈X)
      (ht : Thin (G.addVirtual s t) X Y) : False := by
    have hu' : raw A X ∪ B ∪ raw A Y = A ∪ B := by
      have eq : raw A X ∪ raw A Y = A := by
        ext e
        have inc (he : e∈A) : some e ∈ X ∪ Y := by
          rw [hu]; simp [augmented,someEmbedding,he]
        simp only [raw,Finset.mem_union,Finset.mem_filter]
        exact ⟨fun he => he.elim And.left And.left, fun he =>
          (Finset.mem_union.mp (inc he)).imp (And.intro he) (And.intro he)⟩
      rw [Finset.union_right_comm,eq]
    have hd' : Disjoint (raw A X ∪ B) (raw A Y) := by
      refine Finset.disjoint_union_left.mpr ⟨?_,hd.symm.mono_right raw_sub⟩
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.disjoint_left.mp hxy
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hy' : (raw A Y).Nonempty := by
      obtain ⟨_|e,he⟩ := hy
      · exact (Finset.disjoint_left.mp hxy hx he).elim
      have hh : some e ∈ augmented A := hu ▸ Finset.mem_union_right X he
      exact ⟨e, Finset.mem_filter.mpr ⟨by simpa [augmented,someEmbedding] using hh,he⟩⟩
    have lift {x} (l : Touch G (raw A X ∪ B) x) (r : Touch G (raw A Y) x) :
        Touch (G.addVirtual s t) X x := by
      obtain ⟨e,he,hi⟩ := l
      rcases Finset.mem_union.mp he with hl|hr
      · exact raw_touch (A:=A) ⟨e,hl,hi⟩
      obtain ⟨d,hD,hI⟩ := r
      exact ⟨none,hx,(hc x ⟨d,raw_sub hD,hI⟩ ⟨e,hr,hi⟩).imp Eq.symm Eq.symm⟩
    exact h _ _ hu' hd' (hb.mono Finset.subset_union_right) hy'
      (fun x y h₁ h₂ h₃ h₄ => ht x y (lift h₁ h₂) (raw_touch h₂) (lift h₃ h₄) (raw_touch h₄))
  intro X Y hunion hxy hx hy ht
  have hu : X ∪ Y = augmented A := by
    ext e
    have he := Finset.ext_iff.mp hunion e
    simp only [Finset.mem_union] at he ⊢
    exact he
  have hn : none∈X ∪ Y := by rw [hu]; simp [augmented]
  rcases Finset.mem_union.mp hn with hl|hr
  · exact first hu hxy hy hl ht
  · exact first ((Finset.union_comm _ _).trans hu) hxy.symm hx hr ht.flip

#print axioms NoThin.parallel_erase
#print axioms NoThin.augment_left
end
end Kuratowski.SupportCuts
