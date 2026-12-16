import Kuratowski.RealBase
import Kuratowski.RealSide
import RealSplit

/-! All two-terminal reductions are performed with the specified real tariffs;
path sums determine the prices of virtual edges on the opposite sides. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem block_real (z : ZeroBook) (m : MarkedBook) (expand : RExpand) (splice : RSplice)
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {F : Finset E}
    (hG : G.Loopless) (hn : F.Nonempty) (h : NoThin G F)
    (w : E→ℝ) (hw : ∀ e, 1≤w e) : RBook G F w (realWeightedCount G w F) := by
  suffices H : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E]
      (G : Graph V E) (F : Finset E), G.Loopless → F.card=n → F.Nonempty →
      NoThin G F → ∀ w : E→ℝ, (∀ e,1≤w e) → RBook G F w (realWeightedCount G w F) from
    H F.card G F hG rfl hn h w hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ G F hG hcard hn h w hw
    by_cases hs : SimpleOn G F
    · by_cases hc : ActiveThree G F
      · exact generate_real z m G F hG hn hs hc w hw
      obtain ⟨Z,hjoin,ha,hb,hls,hrs,hlt,hrt⟩ := split_of_not_activeThree h hc
      subst F
      have hloop : (G.addVirtual Z.s Z.t).Loopless := by
        rintro (_|e)
        · exact Z.distinct
        · exact hG e
      have hn₁ : Z.left.Nonempty := Finset.card_pos.mp (by omega)
      have hn₂ : Z.right.Nonempty := Finset.card_pos.mp (by omega)
      have hsum := Finset.card_union_of_disjoint Z.apart
      have hA := h.augment_left Z.apart hn₂ Z.common
      have h' : NoThin G (Z.right ∪ Z.left) := by rwa [Finset.union_comm]
      have hB := h'.augment_left Z.apart.symm hn₁ (s:=Z.s) (t:=Z.t)
        (fun x ha hb => Z.common x hb ha)
      obtain ⟨hp,hps,hpt⟩ := side_real hG h rfl Z.apart hn₂ Z.common hls w hw
      obtain ⟨hq,hqs,hqt⟩ := side_real hG h (Finset.union_comm _ _) Z.apart.symm
        hn₁ (s:=Z.s) (t:=Z.t) (fun x ha hb => Z.common x hb ha) hrs w hw
      have d₁ := ih (augmented Z.left).card (by rw [augmented_card]; omega)
        _ _ hloop rfl (Finset.insert_nonempty _ _) hA _
        (virtual_lower hq hw)
      have d₂ := ih (augmented Z.right).card (by rw [augmented_card]; omega)
        _ _ hloop rfl (Finset.insert_nonempty _ _) hB _
        (virtual_lower hp hw)
      exact RBook.mono (splice hG Z w h hw hls hrs hlt hrt hp hq hps hpt hqs hqt d₁ d₂)
        (split_real Z w hw)
    · unfold SimpleOn at hs
      push Not at hs
      obtain ⟨a,ha,b,hb,hp,hne⟩ := hs
      have d := ih (F.erase b).card ((Finset.card_erase_lt_of_mem hb).trans_eq hcard)
        G _ hG rfl ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩⟩ (h.parallel_erase ha hb hne hp)
        _ (merge_lower a b hw)
      rw [redirect_real ha hb hne hp w hw]
      exact expand hG h ha hb hne hp w hw d

#print axioms block_real
end
end Kuratowski.SupportCuts.Prices
