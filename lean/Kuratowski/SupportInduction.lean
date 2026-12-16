import Kuratowski.SupportPersistence
import Kuratowski.SupportPolePaths
import Kuratowski.SupportRestriction

/-! Native strong induction inside a block. This is polymorphic in the
drawing representation: one may retain an Euler embedding for all the
recursive calls and extract piecewise-linear arcs only after this step.
It does not assume a decomposition tree, a list of representatives, path
coverage, cardinality decreases, or any of the mass inequalities. -/
namespace Kuratowski.SupportCuts
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Device := ∀ {V E : Type}, Graph V E → Finset E → (E→ℕ) → ℕ → Prop

def Increases (P : Device) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {F : Finset E} {w : E→ℕ} {a b : ℕ}, P G F w a → a ≤ b → P G F w b

def Generate (P : Device) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (F : Finset E),
    G.Loopless → F.Nonempty → NoThin G F → SimpleOn G F → ActiveThree G F →
    ∀ w : E→ℕ, (∀ e∈F, 1 ≤ w e) → P G F w (weightedCount G w F)

def Expand (P : Device) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ {F : Finset E}, NoThin G F → ∀ {a b : E}, a∈F → b∈F → a≠b → G.Parallel a b →
    ∀ w : E→ℕ, (∀ e∈F,1≤w e) → ∀ {k : ℕ},
      P G (F.erase b) (Bundles.weight (redirect a b) F w) k → P G F w k

/-- Only geometric data: in particular the two budgets are arbitrary.
No comparison of Kuratowski counts belongs in this rule. -/
def Splice (P : Device) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ (Z : TwoPole G) (w : E→ℕ), NoThin G (Z.left ∪ Z.right) →
    (∀ e ∈ Z.left ∪ Z.right, 1≤w e) →
    Touch G Z.left Z.s → Touch G Z.right Z.s → Touch G Z.left Z.t → Touch G Z.right Z.t →
    ∀ {p q : ℕ}, 1≤p → 1≤q →
    starWeight G Z.left w Z.s ≤ p → starWeight G Z.left w Z.t ≤ p →
    starWeight G Z.right w Z.s ≤ q → starWeight G Z.right w Z.t ≤ q →
    ∀ {k₁ k₂ : ℕ},
    P (G.addVirtual Z.s Z.t) (augmented Z.left) (augmentedWeight w q) k₁ →
    P (G.addVirtual Z.s Z.t) (augmented Z.right) (augmentedWeight w p) k₂ →
    P G (Z.left ∪ Z.right) w (k₁+k₂)

theorem block_induction {P : Device} (mono : Increases P) (base : Generate P)
    (expand : Expand P) (splice : Splice P)
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {F : Finset E}
    (hG : G.Loopless) (hn : F.Nonempty) (h : NoThin G F)
    (w : E→ℕ) (hw : ∀ e∈F, 1≤w e) : P G F w (weightedCount G w F) := by
  suffices H : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E]
      (G : Graph V E) (F : Finset E), G.Loopless → F.card=n → F.Nonempty →
      NoThin G F → ∀ w : E→ℕ, (∀ e∈F,1≤w e) → P G F w (weightedCount G w F) from
    H F.card G F hG rfl hn h w hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ G F hG hcard hn h w hw
    by_cases hs : SimpleOn G F
    · by_cases hc : ActiveThree G F
      · exact base G F hG hn h hs hc w hw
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
      obtain ⟨hp,hps,hpt⟩ := same_side_bounds hG h rfl Z.apart hn₂ Z.common hls w hw
      obtain ⟨hq,hqs,hqt⟩ := same_side_bounds hG h (Finset.union_comm _ _) Z.apart.symm
        hn₁ (s:=Z.s) (t:=Z.t) (fun x ha hb => Z.common x hb ha) hrs w hw
      have d₁ := ih (augmented Z.left).card (by rw [augmented_card]; omega)
        _ _ hloop rfl (Finset.insert_nonempty _ _) hA _
        (augmented_positive hq (w:=w) (fun e he => hw e (Finset.mem_union_left _ he)))
      have d₂ := ih (augmented Z.right).card (by rw [augmented_card]; omega)
        _ _ hloop rfl (Finset.insert_nonempty _ _) hB _
        (augmented_positive hp (w:=w) (fun e he => hw e (Finset.mem_union_right _ he)))
      exact mono (splice hG Z w h hw hls hrs hlt hrt hp hq hps hpt hqs hqt d₁ d₂)
        (Z.weighted_split w)
    · unfold SimpleOn at hs
      push Not at hs
      obtain ⟨a,ha,b,hb,hp,hne⟩ := hs
      have d := ih (F.erase b).card ((Finset.card_erase_lt_of_mem hb).trans_eq hcard)
        G _ hG rfl ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩⟩ (h.parallel_erase ha hb hne hp)
        _ (weight_positive ha hb hne w hw)
      rw [redirect_mass ha hne hp w]
      exact expand hG h ha hb hne hp w hw d

#print axioms block_induction
end
end Kuratowski.SupportCuts
