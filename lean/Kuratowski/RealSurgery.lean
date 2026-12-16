import Kuratowski.RealPrices

/-! Block surgery signatures with real tariffs. -/
namespace Kuratowski.SupportCuts.Prices
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

def RBook (G : Graph V E) (F : Finset E) (w : E→ℝ) (k : ℝ) : Prop :=
  ∃ D : Decorated (native G F) Finset.univ, D.realBill (fun e => w e.val) ≤ k

def RExpand : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ {F : Finset E}, NoThin G F → ∀ {a b : E}, a∈F → b∈F → a≠b → G.Parallel a b →
    ∀ w : E→ℝ, (∀ e,1≤w e) → ∀ {k : ℝ},
      RBook G (F.erase b) (merge a b w) k → RBook G F w k

def RSplice : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ (Z : TwoPole G) (w : E→ℝ), NoThin G (Z.left ∪ Z.right) →
    (∀ e, 1≤w e) →
    Touch G Z.left Z.s → Touch G Z.right Z.s → Touch G Z.left Z.t → Touch G Z.right Z.t →
    ∀ {p q : ℝ}, 1≤p → 1≤q →
    star G Z.left w Z.s ≤ p → star G Z.left w Z.t ≤ p →
    star G Z.right w Z.s ≤ q → star G Z.right w Z.t ≤ q →
    ∀ {k₁ k₂ : ℝ},
    RBook (G.addVirtual Z.s Z.t) (augmented Z.left) (virtual w q) k₁ →
    RBook (G.addVirtual Z.s Z.t) (augmented Z.right) (virtual w p) k₂ →
    RBook G (Z.left ∪ Z.right) w (k₁+k₂)

end
end Kuratowski.SupportCuts.Prices
