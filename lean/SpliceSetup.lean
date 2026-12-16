import SplicePrepare
import Kuratowski.SeamWedge

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
variable {V E : Type}

def Detach : Prop :=
  ∀ {A : Type} (g : A) (U : List (Option A)) (P : Bag A)
    ( _ : Real ((some g::some g::U)::P)), Real ((none::U)::turn (some g,none)::P)

variable {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) {p q kl kr : ℕ}

abbrev SumEdges := ↥(Z.left ∪ Z.right)

def centerRow
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    List (Option (Option (SumEdges Z))) := none :: (R.a ++ L.a)

def midRows
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    Bag (Option (SumEdges Z)) := centerRow Z w L R :: (L.mid.map L.row ++ R.mid.map R.row)

def commonBends
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    List (Option (Option (SumEdges Z))) := L.bs ++ R.bs

def commonTurns
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    List (Option (Option (SumEdges Z)) × Option (Option (SumEdges Z))) :=
      (some none,none) :: (L.ts ++ R.ts)

theorem initial_seam (d : Detach)
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    Real ((some none::L.b)::(some none::R.b)::
      (midRows Z w L R ++ (commonBends Z w L R).map bend ++ (commonTurns Z w L R).map turn)) := by
  have H := wedge L.a R.a (some none) (some none)
    ((some none::L.b)::(L.mid.map L.row ++ L.bs.map bend ++ L.ts.map turn))
    ((some none::R.b)::(R.mid.map R.row ++ R.bs.map bend ++ R.ts.map turn))
    L.realised R.realised
  have D := d none (R.a ++ L.a) _ H
  apply D.perm
  apply Multiset.coe_eq_coe.mp
  simp only [midRows,commonBends,commonTurns,centerRow,List.map_append,List.map_cons,List.cons_append,
    ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
  abel

theorem initial_quiet
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    ∀ x ∈ L.b ++ R.b ++ (midRows Z w L R).flatten, x ≠ some none := by
  intro x hx he
  subst x
  simp only [midRows,centerRow,List.flatten_cons,List.flatten_append,List.mem_append,List.mem_cons] at hx
  rcases hx with ((h|h)|((h|(h|h))|(h|h)))
  · exact L.b_quiet h
  · exact R.b_quiet h
  · cases h
  · exact R.a_quiet h
  · exact L.a_quiet h
  · obtain ⟨r,hr,h⟩ := List.mem_flatten.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact L.mid_quiet v hv h
  · obtain ⟨r,hr,h⟩ := List.mem_flatten.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact R.mid_quiet v hv h

theorem initial_proper
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    ∀ t ∈ commonTurns Z w L R, proper t := by
  intro t ht
  simp only [commonTurns,List.mem_cons,List.mem_append] at ht
  rcases ht with rfl|(h|h)
  · intro e _ hh
    cases hh
  · exact L.proper_turns t h
  · exact R.proper_turns t h

theorem initial_cost
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr) :
    tab (fun x : Option (SumEdges Z) => x.elim (min p q) (fun y => w y.val))
      (commonTurns Z w L R) ≤ kl+kr := by
  change fee (fun x : Option (SumEdges Z) => x.elim (min p q) (fun y => w y.val)) (some none,none) +
    tab (fun x : Option (SumEdges Z) => x.elim (min p q) (fun y => w y.val)) (L.ts ++ R.ts) ≤ _
  rw [tab_append]
  simp only [fee, Option.elim_some,Option.elim_none,Nat.mul_zero,zero_add]
  exact Nat.add_le_add ((fee_guide_le w (min_le_right p q) L.ts).trans L.affordable)
    ((fee_guide_le w (min_le_left p q) R.ts).trans R.affordable)

end
end Kuratowski.Rotation.Painted
