import WitnessEligible
import Kuratowski.MarkedPlan

/-! Sufficient incidence-only coverage rules for a path paired with a
nodal path. The only possible repeated marks are the first two sites;
the first of these always precedes the second. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE

def increasing : Compare := fun i j => compare i j

def allow6 (i : Kind.K33.Edge) (j : Site .K33) (x y : Fin 3) : Bool :=
  match j with
  | .inl (.inl a) => x != a || y != i.2
  | .inl (.inr b) => y != b || x != i.1
  | .inr h => i != h

private def tests6 (i : Kind.K33.Edge) : Prop := ∀ (j : Site .K33) (x y : Fin 3),
    allow6 i j x y = true →
    eligible (.inr i) j (.inl (.inl x)) (.inl (.inr y)) increasing = true

private theorem cell6_0 : tests6 (0,0) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_1 : tests6 (0,1) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_2 : tests6 (0,2) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_3 : tests6 (1,0) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_4 : tests6 (1,1) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_5 : tests6 (1,2) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_6 : tests6 (2,0) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_7 : tests6 (2,1) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell6_8 : tests6 (2,2) := by
  unfold tests6 Site Kind.Vertex Kind.Edge; decide +kernel

theorem test6 : ∀ (i : Kind.K33.Edge) (j : Site .K33) (x y : Fin 3),
    allow6 i j x y = true →
    eligible (.inr i) j (.inl (.inl x)) (.inl (.inr y)) increasing = true := by
  intro i
  change tests6 i
  unfold Kind.Edge at i
  rcases i with ⟨a,b⟩;fin_cases a <;> fin_cases b
  all_goals first | exact cell6_0 | exact cell6_1 | exact cell6_2 | exact cell6_3 | exact cell6_4 | exact cell6_5 | exact cell6_6 | exact cell6_7 | exact cell6_8


def host5 (i : Kind.K5.Edge) (c : Fin 5) : Bool :=
  c==i.val.1 || c==i.val.2

def singular5 (i : Kind.K5.Edge) (j : Site .K5) : Bool :=
  match j with
  | .inl a => !host5 i a
  | .inr _ => false

def pair5 (i : Kind.K5.Edge) (j : Site .K5) (x y : Fin 5) : Bool :=
  let u := host5 i x
  let v := host5 i y
  match j with
  | .inl c =>
    if host5 i c then !(u && v)
    else (u && y != c) || (v && x != c) || (x == c && !v) || (y == c && !u)
  | .inr h =>
    if i == h then !(u && v)
    else if host5 i h.val.1 || host5 i h.val.2 then
      (u && host5 h x) || (v && host5 h y) ||
      ((u || host5 h x) != (v || host5 h y))
    else true

theorem pair5_sym : ∀ (i : Kind.K5.Edge) (j : Site .K5) (x y : Fin 5),
    pair5 i j x y = pair5 i j y x := by
  unfold Kind.Edge Site Kind.Vertex
  decide +kernel

theorem pair5_miss : ∀ (i : Kind.K5.Edge) (j : Site .K5) (x y z : Fin 5),
    singular5 i j = false → x≠y → x≠z →
    pair5 i j x y=false → pair5 i j x z=false → y=z := by
  unfold Kind.Edge Site Kind.Vertex
  decide +kernel

private def tests5 (i : Kind.K5.Edge) : Prop := ∀ (j : Site .K5) (x y : Fin 5),
    x < y → pair5 i j x y = true →
    eligible (.inr i) j (.inl x) (.inl y) increasing = true

private theorem cell5_0 : tests5 ⟨(0,1),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_1 : tests5 ⟨(0,2),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_2 : tests5 ⟨(0,3),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_3 : tests5 ⟨(0,4),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_4 : tests5 ⟨(1,2),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_5 : tests5 ⟨(1,3),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_6 : tests5 ⟨(1,4),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_7 : tests5 ⟨(2,3),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_8 : tests5 ⟨(2,4),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel
private theorem cell5_9 : tests5 ⟨(3,4),by decide⟩ := by
  unfold tests5 Site Kind.Vertex Kind.Edge; decide +kernel

theorem test5 : ∀ (i : Kind.K5.Edge) (j : Site .K5) (x y : Fin 5),
    x < y → pair5 i j x y = true →
    eligible (.inr i) j (.inl x) (.inl y) increasing = true := by
  intro i
  change tests5 i
  unfold Kind.Edge at i
  fin_cases i
  all_goals first | exact cell5_0 | exact cell5_1 | exact cell5_2 | exact cell5_3 | exact cell5_4 | exact cell5_5 | exact cell5_6 | exact cell5_7 | exact cell5_8 | exact cell5_9

end Kuratowski.OnePart.Pass
