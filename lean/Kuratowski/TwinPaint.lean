import Kuratowski.TwinSurface

/-! Local paint on a spherical surface, allowing invisible auxiliary
slots. A real dart has a distinct partner of the same colour, in a
different vertex word. -/
namespace Kuratowski.Twin
open Rotation PlanarizationSeed SupportCuts PL.FragmentRecovery
open scoped Classical
noncomputable section

structure Quad (α : Type) where
  x : α
  y : α
  z : α
  t : α

variable {α V E : Type}

def Quad.word (q : Quad α) := [q.x,q.y,q.z,q.t]

def Quad.good {F : Finset E} (φ : α → Option F) (q : Quad α) :=
  φ q.z = φ q.x ∧ φ q.t = φ q.y ∧ (∀ e : F,φ q.x=some e → φ q.y≠some e)

def Quad.price {F : Finset E} (φ : α → Option F) (w : E→ℕ) (q : Quad α) :=
  Pieces.ticket F w (φ q.x) * Pieces.ticket F w (φ q.y)

def ValidPaint [DecidableEq α] {F : Finset E} (W : FaceBook α) (R : List (α×α)) (φ : α→Option F) :=
  ∀ d ∈ W.flatten, φ d≠none →
    (treeMate R d ≠ d ∧ φ (treeMate R d) = φ d ∧ ¬SameWord W d (treeMate R d))

def Ends (G : Graph V E) (F : Finset E) (φ : α → Option F) (vertex : V→List α) :=
  ∀ v (e : F), TaggedVertices.hits F φ e (vertex v) =
    (if (G.ends e.val).1=v then 1 else 0) + (if (G.ends e.val).2=v then 1 else 0)

def Render : Prop :=
  ∀ {α V E : Type} [DecidableEq α] [Fintype V] {G : Graph V E} {F : Finset E}
    (O : FaceBook α) (T : List (Quad α)) (R : List (α×α))
    (φ : α→Option F) (vertex : V→List α),
    Surface (O++T.map Quad.word) R → ValidPaint (O++T.map Quad.word) R φ →
    (Finset.univ.toList.map vertex).Perm O → Ends G F φ vertex →
    (∀ q∈T,Quad.good φ q) →
    ∃ B : Decorated G F, ∀ w : E→ℕ, B.bill w = (T.map (Quad.price φ w)).sum

end
end Kuratowski.Twin
