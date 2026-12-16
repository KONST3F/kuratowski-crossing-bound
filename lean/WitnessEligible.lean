import WitnessOffer5
import WitnessOffer6
import WitnessIndex5
import WitnessIndex6

/-! Selection and unconditional local checking of a two-path certificate.
No correctness assumption is made about the indexing or the proposal.
`eligible` tests the node and carrier labels, repeated-mark equalities, and
oriented orders on every repeatedly marked carrier. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
variable {k : Kind}

def mainTable : Kind → ℕ → ℕ
  | .K5 => main5
  | .K33 => main6

def secondary : Kind → ℕ → ℕ
  | .K5 => branch5
  | .K33 => branch6

def guess (a b c d : Site k) (cmp : Compare) : ℕ :=
  let v := word (mainTable k) (key a b c d)
  if v < 524288 then v else word (secondary k) (v - 524288 + extra a b c d cmp)

def offer : (k : Kind) → ℕ → Row k
  | .K5 => offer5
  | .K33 => offer6

def relabel : (k : Kind) → ℕ → Aut k
  | .K5 => relabel5
  | .K33 => relabel6

def eligible (a b c d : Site k) (cmp : Compare) : Bool :=
  let n := guess a b c d cmp
  let f := flip n
  let R := offer k (n / 1024)
  let A := relabel k (n / 8 % 128)
  n != 0 && decide (R.aligned A (four a b c d ∘ f) (fun i j => cmp (f i) (f j)))

end
end Kuratowski.OnePart.Pass
