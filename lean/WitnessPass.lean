import Kuratowski.MarkedDiagram
import WitnessArms

/-! A four-terminal certificate and its small checker. A certificate
selects a checked two-path replacement and a change of old node names.
Only the four sites and the equalities/orders of repeated marks enter
the check. In particular it has no access to the second graph. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
variable {k : Kind}

def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def exchange : Fin 4 → Fin 4 := four 2 3 0 1
def reverseA : Fin 4 → Fin 4 := four 1 0 2 3
def reverseB : Fin 4 → Fin 4 := four 0 1 3 2
def flip (n : ℕ) : Fin 4 → Fin 4 :=
  (if n/4%2=1 then exchange else id) ∘
  (if n/2%2=1 then reverseA else id) ∘ (if n%2=1 then reverseB else id)

structure Row (k : Kind) where
  m : ℕ
  l : ℕ
  C : Cut k m l
  ports : Fin 4 → Address k m
  slot : Fin m → Fin 4
  reappear : ∀ j, ports (slot j) = .inr j
  menu : Menu C (together (one (ports 0) (ports 1)) (one (ports 2) (ports 3))) 1

def forward (A : Aut k) (e : k.Edge) : Prop :=
  k.graph.ends (A.e e) = (A.v (k.graph.ends e).1,A.v (k.graph.ends e).2)
instance (A : Aut k) (e : k.Edge) : Decidable (forward A e) := by
  unfold forward; infer_instance

abbrev Compare := Fin 4 → Fin 4 → Ordering

def Row.host (R : Row k) (A : Aut k) (i : Fin 4) : Site k :=
  Sum.elim (fun v => .inl (A.v v)) (fun j => .inr (A.e (R.C.carrier j))) (R.ports i)

def Row.same (R : Row k) (cmp : Compare) (i : Fin 4) : Prop :=
  Sum.elim (fun _ => True) (fun j => cmp (R.slot j) i = .eq) (R.ports i)
instance (R : Row k) (cmp : Compare) (i : Fin 4) : Decidable (R.same cmp i) := by
  unfold Row.same
  cases R.ports i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> infer_instance

def Row.rank (R : Row k) (A : Aut k) (cmp : Compare) (i j : Fin R.m) : Prop :=
  R.C.carrier i = R.C.carrier j → i.val < j.val →
    cmp (R.slot i) (R.slot j) = if forward A (R.C.carrier i) then .lt else .gt
instance (R : Row k) (A : Aut k) (cmp : Compare) (i j : Fin R.m) :
    Decidable (R.rank A cmp i j) := by unfold Row.rank; infer_instance

def Row.aligned (R : Row k) (A : Aut k) (s : Fin 4 → Site k) (cmp : Compare) : Prop :=
  (∀ i, s i = R.host A i ∧ R.same cmp i) ∧ (∀ i j, R.rank A cmp i j)
instance (R : Row k) (A : Aut k) (s : Fin 4 → Site k) (cmp : Compare) :
    Decidable (R.aligned A s cmp) := by unfold Row.aligned; infer_instance

def code : {k : Kind} → Site k → ℕ
  | .K5, .inl v => v.val
  | .K5, .inr e =>
    let a := e.val.1.val
    let b := e.val.2.val
    5 + a*(9-a)/2 + b-a-1
  | .K33, .inl (.inl v) => v.val
  | .K33, .inl (.inr v) => 3 + v.val
  | .K33, .inr e => 6 + 3*e.1.val + e.2.val

def key (a b c d : Site k) := ((code a * 15 + code b) * 15 + code c) * 15 + code d

def digit (cmp : Compare) (i j : Fin 4) : ℕ :=
  match cmp i j with
  | .lt => 0
  | .eq => 1
  | .gt => 2

def extend (a b : Site k) (cmp : Compare) (i j : Fin 4) (n : ℕ) : ℕ :=
  match a, b with
  | .inr u,.inr v => if u=v then 3*n+digit cmp i j else n
  | _,_ => n

def extra (a b c d : Site k) (cmp : Compare) : ℕ :=
  let n₁ := extend a b cmp 0 1 0
  let n₂ := extend a c cmp 0 2 n₁
  let n₃ := extend a d cmp 0 3 n₂
  let n₄ := extend b c cmp 1 2 n₃
  let n₅ := extend b d cmp 1 3 n₄
  extend c d cmp 2 3 n₅

/-- Auxiliary data are packed as twenty-bit words, sixty-four per block. -/
def word (blocks : ℕ → ℕ) (n : ℕ) : ℕ :=
  (blocks (n / 64) >>> (20*(n%64))) % 1048576

end
end Kuratowski.OnePart.Pass
