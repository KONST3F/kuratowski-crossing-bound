import ArcConcatenate

/-! Exact finite PL-chain constructor. Concatenation preserves membership
of all original traces and proper open-piece events, and adds only the
recorded join points to interior trace. -/
namespace Kuratowski.PL.Arc
open Classical
noncomputable section

def Trace (A : Arc) (x : Plane) : Prop := ∃ t, A.point t=x

def firstPoint : List Arc→Option Plane
  | [] => none
  | A::_ => some (A.point zeroT)

def lastPoint : List Arc→Option Plane
  | [] => none
  | [A] => some (A.point oneT)
  | _::B::xs => lastPoint (B::xs)

def junctions : List Arc→List Plane
  | [] => []
  | [_] => []
  | A::B::xs => A.point oneT :: junctions (B::xs)

/-- The only quadratic condition at each join is strict separation of
the prefix arc from the entire tail, not any numerical tolerance. -/
inductive Glue : List Arc → Arc → Prop where
  | one (A : Arc) : Glue [A] A
  | cons (A B : Arc) {rest : List Arc} (tail : Glue rest B)
      (join : A.point oneT=B.point zeroT) (only : A.OnlyJoin B) :
      Glue (A::rest) (concatSeparated A B join only)

namespace Glue
variable {xs : List Arc} {A : Arc} (G : Glue xs A)
include G

theorem nonempty : xs ≠ [] := by cases G <;> simp

theorem first : firstPoint xs=some (A.point zeroT) := by
  cases G with
  | one A => rfl
  | cons A B G hJ hO => simp [firstPoint]

theorem last : lastPoint xs=some (A.point oneT) := by
  induction G with
  | one A => rfl
  | @cons A B rest G hJ hO ih =>
    cases rest with
    | nil => exact (G.nonempty rfl).elim
    | cons b r =>
      rw [lastPoint,concatSeparated_last]
      exact ih

theorem trace {X : Plane} : A.Trace X ↔ ∃ U∈xs, U.Trace X := by
  induction G with
  | one A => simp [Trace]
  | cons A B G hJ hO ih =>
    rw [Trace,concatSeparated_trace]
    change A.Trace X ∨ B.Trace X ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (ha|⟨U,hu,h⟩)
      · exact ⟨A,Or.inl rfl,ha⟩
      · exact ⟨U,Or.inr hu,h⟩
    · rintro ⟨U,(rfl|hu),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨U,hu,h⟩

theorem interior {X : Plane} : A.interiorContains X ↔
    (∃ U∈xs, U.interiorContains X) ∨ X∈junctions xs := by
  induction G with
  | one A => simp [junctions]
  | @cons A B rest G hJ hO ih =>
    cases rest with
    | nil => exact (G.nonempty rfl).elim
    | cons b r =>
      rw [concatSeparated_interior,ih,junctions]
      simp only [List.mem_cons]
      constructor
      · rintro (h|h|⟨U,hu,h⟩|h)
        · exact Or.inl ⟨A,Or.inl rfl,h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨U,Or.inr hu,h⟩
        · exact Or.inr (Or.inr h)
      · rintro (⟨U,(rfl|hu),h⟩|(h|h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl ⟨U,hu,h⟩))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))

theorem proper_left (B : Arc) (X : Plane) :
    A.ProperBetween B X ↔ ∃ U∈xs, U.ProperBetween B X := by
  induction G with
  | one A => simp
  | cons A C G hJ hO ih =>
    rw [concatSeparated_properBetween,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (ha|⟨U,hu,h⟩)
      · exact ⟨A,Or.inl rfl,ha⟩
      · exact ⟨U,Or.inr hu,h⟩
    · rintro ⟨U,(rfl|hu),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨U,hu,h⟩

theorem proper_right (B : Arc) (X : Plane) :
    B.ProperBetween A X ↔ ∃ U∈xs, B.ProperBetween U X := by
  rw [properBetween_swap,G.proper_left]
  exact ⟨fun ⟨U,hu,h⟩ => ⟨U,hu,(properBetween_swap U B X).mp h⟩,
    fun ⟨U,hu,h⟩ => ⟨U,hu,(properBetween_swap U B X).mpr h⟩⟩

theorem proper_both {ys : List Arc} {B : Arc} (H : Glue ys B) (X : Plane) :
    A.ProperBetween B X ↔ ∃ U∈xs, ∃ V∈ys, U.ProperBetween V X := by
  rw [G.proper_left]
  constructor
  · rintro ⟨U,hu,h⟩
    exact ⟨U,hu,(H.proper_right U X).mp h⟩
  · rintro ⟨U,hu,h⟩
    exact ⟨U,hu,(H.proper_right U X).mpr h⟩

end Glue

/-- Enough local data to construct a simple chain: adjacent arcs meet
only at their shared endpoint, and every nonadjacent arc has disjoint
trace. This applies to alternating exterior wires and patch diagonals. -/
inductive Linked : List Arc→Prop where
  | one (A : Arc) (injective : Function.Injective A.point) : Linked [A]
  | cons (A B : Arc) {xs : List Arc} (tail : Linked (B::xs))
      (join : A.point oneT=B.point zeroT) (only : A.OnlyJoin B)
      (apart : ∀ U∈xs, ∀ s t : UnitInterval, A.point s≠U.point t) :
      Linked (A::B::xs)

theorem Linked.make {xs : List Arc} (H : Linked xs) :
    ∃ B, Glue xs B ∧ Function.Injective B.point := by
  induction H with
  | one A inj => exact ⟨A,Glue.one A,inj⟩
  | @cons A B xs tail join only apart ih =>
    obtain ⟨U,G,hu⟩ := ih
    have H₀ : B.point zeroT=U.point zeroT := Option.some.inj G.first
    have hJoin := join.trans H₀
    have hOnly : A.OnlyJoin U := by
      intro s t h
      obtain ⟨x,hx,u,he⟩ := G.trace.mp ⟨t,h.symm⟩
      rcases List.mem_cons.mp hx with (rfl|hr)
      · obtain ⟨hs,hU⟩ := only s u he.symm
        exact ⟨hs,hu (h.symm.trans ((hs.symm ▸ hJoin) : A.point s=U.point zeroT))⟩
      · exact (apart x hr s u he.symm).elim
    exact ⟨concatSeparated A U hJoin hOnly,Glue.cons A U G hJoin hOnly,
      gluedPoint_injective A U hJoin hOnly⟩

end
end Kuratowski.PL.Arc

#print axioms Kuratowski.PL.Arc.Linked.make
#print axioms Kuratowski.PL.Arc.Glue.interior
#print axioms Kuratowski.PL.Arc.Glue.proper_both

