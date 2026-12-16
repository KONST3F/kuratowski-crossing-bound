import WitnessCutBank

/-! The four triangle-side certificates. The side is 0--2. An exterior
path starts at p on 0--1; its opposite end is vertex 3 or a point q on
one of the three wires entering 3. Each row is checked as an actual
subdivision in the compressed graph, including both exterior edges. -/
namespace Kuratowski.OnePart.RibBook
open FiniteWitness FiniteWitness.Bank
attribute [local instance] FiniteWitness.edgeDE
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def east : Cut .K33 2 11 where
  carrier := fun i => if i.val = 0 then (0,0) else (2,1)
  segment := fun i => ([
    ⟨(0,0),.start,.mark 0⟩, ⟨(0,0),.mark 0,.finish⟩,
    ⟨(0,1),.start,.finish⟩, ⟨(0,2),.start,.finish⟩,
    ⟨(1,0),.start,.finish⟩, ⟨(1,1),.start,.finish⟩, ⟨(1,2),.start,.finish⟩,
    ⟨(2,0),.start,.finish⟩, ⟨(2,1),.start,.mark 1⟩, ⟨(2,1),.mark 1,.finish⟩,
    ⟨(2,2),.start,.finish⟩] : List (Segment .K33 2)).getD i.val (⟨(0,0),.start,.mark 0⟩)

def old (j : Fin 3) : Cut .K33 2 11 := if j = 0 then old50 else if j = 1 then old79 else east

theorem old_ok : ∀ j, Valid (old j) := by decide +kernel
theorem carrier₀ : ∀ j, (old j).carrier 0 = (0,0) := by
  rintro ⟨j,hj⟩
  have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases he with rfl|rfl|rfl <;> rfl
theorem carrier₁ : ∀ j, (old j).carrier 1 = (j,1) := by
  rintro ⟨j,hj⟩
  have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases he with rfl|rfl|rfl <;> rfl

abbrev side (m : ℕ) : Exterior .K33 m 0 1 := one (.inl (.inl 0)) (.inl (.inl 1))
abbrev path : Exterior .K33 1 0 1 := one (.inr 0) (.inl (.inr 1))
abbrev bridge : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)

private abbrev V (m : ℕ) := Slot .K33 m 0
private abbrev L {m : ℕ} (a : Fin 3) : V m := .inl (.inl (.inl a))
private abbrev R {m : ℕ} (a : Fin 3) : V m := .inl (.inl (.inr a))
private abbrev p {m : ℕ} [NeZero m] : V m := .inl (.inr 0)
private abbrev q : V 2 := .inl (.inr 1)
private abbrev wire {m l : ℕ} (j : Fin l) : Word (V m) (Piece l 2) := ⟨[],[.inl j]⟩
private abbrev extra {m l : ℕ} (j : Fin 2) : Word (V m) (Piece l 2) := ⟨[],[.inr j]⟩

def node : Book old10 (together path (side 1)) :=
  book old10 (together path (side 1)) .K33 (L 0) (.inl 0)
    [p,L 1,L 2,R 0,R 1,L 0]
    [wire 1, extra 0, wire 0, wire 4, wire 5, extra 1,
      wire 7, wire 8, ⟨[R 2],[.inl 9,.inl 3]⟩]

def mark (j : Fin 3) : Book (old j) (together bridge (side 2)) :=
  book (old j) (together bridge (side 2)) .K33 (L 0) (.inl 0)
    (if j = 0 then [q,L 1,L 2,R 0,R 1,L 0] else [p,L 1,L 2,R 0,q,L 0])
    (if j = 0 then
      [⟨[p],[.inr 0,.inl 1]⟩, wire 3, wire 2, wire 5, wire 6, extra 1,
        wire 8, wire 9, ⟨[R 2],[.inl 10,.inl 4]⟩]
    else if j = 1 then
      [wire 1, extra 0, wire 0, wire 4, wire 5, extra 1,
        wire 8, ⟨[R 1],[.inl 9,.inl 6]⟩, ⟨[R 2],[.inl 10,.inl 3]⟩]
    else
      [wire 1, extra 0, wire 0, wire 4, ⟨[R 1],[.inl 5,.inl 9]⟩, extra 1,
        wire 7, wire 8, ⟨[R 2],[.inl 10,.inl 3]⟩])

theorem node_ok : node.Check := by decide +kernel
theorem mark_ok : ∀ j, (mark j).Check := by decide +kernel

def node_menu := menuSingle old10_ok node node_ok
def mark_menu (j : Fin 3) := menuSingle (old_ok j) (mark j) (mark_ok j)
#print axioms node_ok
#print axioms mark_ok
end Kuratowski.OnePart.RibBook
