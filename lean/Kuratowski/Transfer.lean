import Kuratowski.LiftSubdivision

/-! Any actual topological drawing model must separately produce its
crossing ledger and the correct geometric surgery operations. -/
namespace Kuratowski
open scoped BigOperators
open Classical
universe u v w

namespace WeightedCrossing
variable {E : Type v}

/-- A point ledger; equal pairs may represent distinct crossing points.
Equal first and second IDs are allowed in intermediate cleanup ledgers.
An arbitrary ledger is not asserted to come from geometric curves. -/
structure Certificate (F : Finset E) where
  events : List (E × E)
  supported : ∀ p∈events, p.1∈F ∧ p.2∈F

def Certificate.cost {F : Finset E} (D : Certificate F) (w : E→ℕ) : ℕ :=
  (D.events.map (fun p => w p.1 * w p.2)).sum

theorem Certificate.cost_one {F : Finset E} (D : Certificate F) :
    D.cost (fun _ => 1)=D.events.length := by
  unfold Certificate.cost
  induction D.events with
  | nil => rfl
  | cons p xs ih =>
    change 1 * 1 + (xs.map (fun _ => 1*1)).sum = (p::xs).length
    simp_all [Nat.add_comm]

/-- Relation supplied by a drawing construction, not inferred from a ledger.
The intended instance is the transverse-point record of a spherical drawing. -/
structure Model (F : Finset E) where
  Drawing : Type w
  certificate : Drawing → Certificate F

def Model.cost {F : Finset E} (M : Model F) (w : E→ℕ) (D : M.Drawing) : ℕ :=
  (M.certificate D).cost w

variable {V : Type u} {G : Graph V E} [Fintype E]

/-- Pure transfer given actual drawing objects and a cost-nonincreasing
geometric gluing lemma. The weighted subdivision mass premise is proved
on native edge sets, not included in the geometric hypothesis. -/
theorem transfer_two_pole (Z : TwoPole G) (w : E→ℕ)
    (A : Model.{v,w} (augmented Z.left)) (B : Model.{v,w} (augmented Z.right))
    (M : Model.{v,w} (Z.left∪Z.right))
    (hA : ∃ d : A.Drawing, A.cost (augmentedWeight w (pathMass G Z.right w Z.s Z.t)) d ≤
      weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.right w Z.s Z.t)) (augmented Z.left))
    (hB : ∃ d : B.Drawing, B.cost (augmentedWeight w (pathMass G Z.left w Z.s Z.t)) d ≤
      weightedCount (G.addVirtual Z.s Z.t)
        (augmentedWeight w (pathMass G Z.left w Z.s Z.t)) (augmented Z.right))
    (glue : ∀ d e, ∃ d' : M.Drawing, M.cost w d' ≤
      A.cost (augmentedWeight w (pathMass G Z.right w Z.s Z.t)) d +
      B.cost (augmentedWeight w (pathMass G Z.left w Z.s Z.t)) e) :
    ∃ d : M.Drawing, M.cost w d ≤ weightedCount G w (Z.left∪Z.right) := by
  obtain ⟨d,hd⟩ := hA
  obtain ⟨e,he⟩ := hB
  obtain ⟨d',hd'⟩ := glue d e
  exact ⟨d',(hd'.trans (Nat.add_le_add hd he)).trans (Z.weighted_split w)⟩

end WeightedCrossing

namespace Transfer
variable {X : Type u}

/-- The size and count belong to each weighted graph instance. The drawing
type and cost are provided by the concrete geometry. -/
structure System (X : Type u) where
  size : X→ℕ×ℕ
  budget : X→ℕ
  Drawing : X→Type w
  cost : (x : X) → Drawing x→ℕ

namespace System
variable (M : System.{u,w} X)

def Low (y x : X) : Prop := Prod.Lex (·<·) (·<·) (M.size y) (M.size x)

def HasBudget (x : X) : Prop := ∃ d : M.Drawing x, M.cost x d≤M.budget x

/-- Single and paired reductions are successful only if both the counting
and geometric cost inequalities hold. This is separate from finding the
standard loop/parallel/block/two-cut reduction in a concrete graph. -/
inductive Step (x : X) : Prop where
  | basic : M.HasBudget x → Step x
  | single (y : X) : M.Low y x → M.budget y≤M.budget x →
      (∀ d : M.Drawing y, ∃ D : M.Drawing x, M.cost x D≤M.cost y d) → Step x
  | pair (y z : X) : M.Low y x → M.Low z x → M.budget y + M.budget z ≤ M.budget x →
      (∀ d : M.Drawing y, ∀ e : M.Drawing z,
        ∃ D : M.Drawing x, M.cost x D ≤ M.cost y d + M.cost z e) → Step x

theorem low_wf : WellFounded M.Low :=
  InvImage.wf M.size (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

theorem solve (cover : ∀ x, M.Step x) : ∀ x, M.HasBudget x := by
  intro x
  induction x using M.low_wf.induction with
  | h x ih =>
    rcases cover x with hb|⟨y,hlt,hb,lift⟩|⟨y,z,hy,hz,hb,glue⟩
    · exact hb
    · obtain ⟨d,hd⟩ := ih y hlt
      obtain ⟨D,hD⟩ := lift d
      exact ⟨D,(hD.trans hd).trans hb⟩
    · obtain ⟨d,hd⟩ := ih y hy
      obtain ⟨e,he⟩ := ih z hz
      obtain ⟨D,hD⟩ := glue d e
      exact ⟨D,(hD.trans (Nat.add_le_add hd he)).trans hb⟩

end System
end Transfer
end Kuratowski

