import SpliceSetup
import SeamSplit

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section

def Move : Prop :=
  ∀ {A : Type} (w : A → ℕ) (g : A) (a b : List (Option A)) (P : Bag A)
    (bs : List (Option A)) (ts : List (Option A × Option A)),
    (∀ x∈a++b++P.flatten,x≠some g) →
    rowCost w a ≤ w g →
    (∀ t∈ts, proper t) →
    Real ((some g::a)::(some g::b)::(P++bs.map bend++ts.map turn)) →
    ∃ (c bs' : List (Option A)) (ts' : List (Option A × Option A)), c.Perm (List.replicate (c.length-(a++b).length) none ++ (a++b)) ∧
      (∀ t∈ts',proper t) ∧ tab w ts' ≤ tab w ts ∧ Real (c::(P++bs'.map bend++ts'.map turn))

variable {V E : Type} {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) {p q kl kr : ℕ}

theorem detach_iface : Detach := @detach

theorem realMove (hG : G.Loopless) (move : Move)
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr)
    (lp : starWeight G Z.left w Z.t ≤ p) (rq : starWeight G Z.right w Z.t ≤ q) :
    ∃ (c bs : List (Option (Option (SumEdges Z))))
      (ts : List (Option (Option (SumEdges Z)) × Option (Option (SumEdges Z)))),
      (∃ n, c.Perm (List.replicate n none ++ (L.b++R.b))) ∧
      (∀ t ∈ ts, proper t) ∧
      tab (fun x : Option (SumEdges Z) => x.elim (min p q) (fun y => w y.val)) ts ≤ kl+kr ∧
      Real (c::(midRows Z w L R ++ bs.map bend ++ ts.map turn)) := by
  let price : Option (SumEdges Z) → ℕ := fun x => x.elim (min p q) (fun y => w y.val)
  have initial := initial_seam Z w detach_iface L R
  have quiet := initial_quiet Z w L R
  have proper₀ := initial_proper Z w L R
  have cost := initial_cost Z w L R
  rcases cheaper_star Z w lp rq with hl|hr
  · have hL : rowCost price L.b ≤ price none := by
      change rowCost price L.b ≤ min p q
      unfold price
      rw [side_star Finset.subset_union_left Z.t L.b hG w L.b_quiet L.b_incidences]
      exact hl
    obtain ⟨c,bs,ts,hc,hp,hk,hh⟩ := move price none L.b R.b (midRows Z w L R)
      (commonBends Z w L R) (commonTurns Z w L R) quiet hL proper₀ initial
    exact ⟨c,bs,ts,⟨_,hc⟩,hp,hk.trans cost,hh⟩
  · have hR : rowCost price R.b ≤ price none := by
      change rowCost price R.b ≤ min p q
      unfold price
      rw [side_star Finset.subset_union_right Z.t R.b hG w R.b_quiet R.b_incidences]
      exact hr
    have q' : ∀ x∈R.b++L.b++(midRows Z w L R).flatten,x≠some none := by
      intro x hx
      simp only [List.mem_append] at hx ⊢
      apply quiet
      simp only [List.mem_append]
      tauto
    obtain ⟨c,bs,ts,hc,hp,hk,hh⟩ := move price none R.b L.b (midRows Z w L R)
      (commonBends Z w L R) (commonTurns Z w L R) q' hR proper₀
      (initial.perm (List.Perm.swap _ _ _))
    exact ⟨c,bs,ts,⟨_,hc.trans ((List.Perm.refl _).append List.perm_append_comm)⟩,hp,hk.trans cost,hh⟩

end
end Kuratowski.Rotation.Painted
