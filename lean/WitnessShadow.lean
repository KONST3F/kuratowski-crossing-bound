import WitnessFour
import Kuratowski.LaneSplits

/-! A crossing in minimal lanes must persist in parity in any test
order. We refute exceptional pairs by trying the two constant orders on
the strips, computing the four slot comparisons at each shared room. -/
namespace Kuratowski.OnePart
open CoreBridges FiniteWitness Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536
variable {k : Kind}

namespace Pass
instance (e : k.Edge) (b d : Site k) (bc bd : Prop) [Decidable bc] [Decidable bd] :
    Decidable (Straight e b d bc bd) := by
  cases b <;> cases d <;> simp only [Straight] <;> infer_instance

def Permit (e : k.Edge) (b : Site k) (f : k.Edge) (d : Site k)
    (bc bd : Bool) : Prop :=
  (localAt e b → saves e f d) ∧ (localAt f d → saves f e b) ∧
  (e=f → localAt e b → localAt f d → Straight e b d bc bd)

instance (e : k.Edge) (b : Site k) (f : k.Edge) (d : Site k) (bc bd : Bool) :
    Decidable (Permit e b f d bc bd) := by unfold Permit; infer_instance

def clearBits (F : Bool → Bool → Bool) : Bool :=
  ((F false false != F true false) == (F false true != F true true))
end Pass

namespace Mode
open Pass
variable (M : Mode k)

def shadow (i : ℕ) (x y : M.Landing) (lane front : Bool) : Bool :=
  if M.spot i x = M.spot i y then
    match x with
    | .inr (_,a) => lane != a
    | .inl (.inr j) => M.readUp j == front
    | .inl (.inl _) => false
  else decide (M.spot i x < M.spot i y)

def sight (a b c d : Site k) (bc bd lane : Bool) (i : ℕ) (u v : Bool) : Bool :=
  M.shadow i (M.arrival a b (M.route a b) i u) (M.arrival c d (M.route c d) i v)
    lane (if u then (if v then bd else bc) else true)

def still (a b c d : Site k) (bc bd lane : Bool) : Bool :=
  (M.route a b).all fun i =>
    !(M.route c d).contains i || clearBits (M.sight a b c d bc bd lane i)

def passTest (e : k.Edge) (b : Site k) (f : k.Edge) (d : Site k)
    (bc bd : Bool) : Prop :=
  Permit e b f d bc bd ∨
    M.still (.inr e) b (.inr f) d bc bd true = true ∨
    M.still (.inr e) b (.inr f) d bc bd false = true

instance (e : k.Edge) (b : Site k) (f : k.Edge) (d : Site k) (bc bd : Bool) :
    Decidable (M.passTest e b f d bc bd) := by unfold passTest; infer_instance

def corridorTest (e f : k.Edge) : Prop := ∀ b d : Site k, notSameNode b d →
  (localAt e b ∨ localAt f d) →
  M.passTest e b f d true true ∧ M.passTest e b f d false true ∧ M.passTest e b f d false false

instance (e f : k.Edge) : Decidable (M.corridorTest e f) := by
  cases k <;> unfold corridorTest <;> infer_instance

end Mode
end
end Kuratowski.OnePart
