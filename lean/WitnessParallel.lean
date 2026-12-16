import WitnessReversed
import Kuratowski.MarkedContour
import Kuratowski.LanePredict

/-! Coincident terminals cannot charge a pair of outgoing legs twice:
the reverse final packet keeps even parity on the two identical routes.
This includes the two ends of a local path on a single marked side. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

theorem mirror : ∀ (M : Mode k) (s t : Site k), M.valid s t → ∀ x y : Bool,
    (M.events s t s t true (corners x y (!y) (!x))).length % 2 = 0 := by
  intro M
  rintro (a|a) (b|b) <;> revert a b <;> cases M <;> simp only [valid] <;> decide +kernel
end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

theorem order_pair {β : Type} {x y : β} {l : List β} (hx : x ∈ l)
    (hy : y ∈ l) (d : x ≠ y) : [x,y].Sublist l ∨ [y,x].Sublist l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|hx₀
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr ((List.mem_cons.mp hy).resolve_left d.symm)))
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr hx₀))
    exact (ih hx₀ hy).imp (.cons _) (.cons _)

def Seating.ahead (U : P.Seating) (r s : P.Thread) : Prop :=
  [P.deck r,P.deck s].Sublist U.order ∨ (P.deck r=P.deck s ∧ P.portRank r<P.portRank s)

theorem Seating.ahead_total (U : P.Seating) {r s : P.Thread} (d : r ≠ s) :
    U.ahead r s ∨ U.ahead s r := by
  by_cases h : P.deck r=P.deck s
  · rcases lt_or_gt_of_ne (show P.portRank r ≠ P.portRank s
      from fun g => d (P.portRank_injective h g)) with h₁|h₁
    · exact .inl (.inr ⟨h,h₁⟩)
    · exact .inr (.inr ⟨h.symm,h₁⟩)
  · exact (order_pair (U.full _) (U.full _) h).imp Or.inl Or.inl

def lamp (P : Plan G F k) (x y : On P.D) : Bool :=
  match site P.D x with
  | .inl _ => false
  | .inr j => decide (if P.M.readUp j then x.val < y.val else y.val < x.val)

theorem lamp_flip {x y : On P.D} (ne : x ≠ y) (eq : site P.D x=site P.D y) :
    P.lamp y x = !P.lamp x y := by
  have hn : x.val ≠ y.val := fun h => ne (Subtype.ext h)
  have hx := lives P.D x
  have hy := lives P.D y
  rw [← eq] at hy
  unfold lamp
  rw [← eq]
  cases e : site P.D x with
  | inl v =>
    rw [e] at hx hy
    exact (hn (Eq.trans (Eq.symm hx) hy)).elim
  | inr j =>
    cases h : P.M.readUp j <;> rcases lt_or_gt_of_ne hn with w|w <;> simp [h,w,w.not_gt]

namespace Address.Sketch
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (sk : A.Sketch U) {i : ℕ} {r s : P.Thread} {b c : Bool}
include sk

theorem lamp_cmp
    (hr : A.tag (.inl (r,b)) ∈ A.words i) (hs : A.tag (.inl (s,c)) ∈ A.words i)
    (ne : P.stump r b ≠ P.stump s c) (eq : site P.D (P.stump r b) = site P.D (P.stump s c)) :
    P.lamp (P.stump r b) (P.stump s c) = true ↔
      A.rank i (.inl (r,b)) < A.rank i (.inl (s,c)) := by
  have hn : (P.stump r b).val ≠ (P.stump s c).val := fun h => ne (Subtype.ext h)
  have hx := lives P.D (P.stump r b)
  have hy := lives P.D (P.stump s c)
  rw [← eq] at hy
  unfold lamp
  cases e : site P.D (P.stump r b) with
  | inl v =>
    rw [e] at hx hy
    exact (hn (Eq.trans (Eq.symm hx) hy)).elim
  | inr j =>
    have e' := eq.symm.trans e
    rw [decide_eq_true_iff]
    refine ⟨sk.marks i r b s c j hr hs e e',?_⟩
    intro ht
    by_contra ht'
    apply (sk.marks i s c r b j hs hr e' e ?_).not_gt ht
    split at ht' <;> split <;> first | exact lt_of_le_of_ne (le_of_not_gt ht') hn |
      exact lt_of_le_of_ne (le_of_not_gt ht') hn.symm | contradiction

theorem ahead_lt (src : P.source r = P.source s) (h : U.ahead r s)
    (hr : A.tag (.inl (r,false)) ∈ A.words i) (hs : A.tag (.inl (s,false)) ∈ A.words i) :
    A.rank i (.inl (r,false)) < A.rank i (.inl (s,false)) := by
  rcases h with q|⟨q,q'⟩
  · exact sk.mouth i r false s false hr hs src q
  · exact sk.inner i r s hr hs q q'

theorem end_bits (rev : U.Reversed) (d : r ≠ s)
    (src : P.source r = P.source s) (tgt : P.target r = P.target s) :
    ∃ x : Bool, ∀ (i : ℕ) (b : Bool),
      A.tag (.inl (r,b)) ∈ A.words i → A.tag (.inl (s,b)) ∈ A.words i →
      ((if b then !x else x) = true ↔ A.rank i (.inl (r,b)) < A.rank i (.inl (s,b))) := by
  rcases U.ahead_total d with h|h
  · refine ⟨true,?_⟩
    rintro i (_|_) hr hs
    · exact iff_of_true rfl (sk.ahead_lt src h hr hs)
    · exact iff_of_false Bool.false_ne_true
        (sk.mouth i s true r true hs hr tgt.symm (rev r s d src tgt h)).not_gt
  · refine ⟨false,?_⟩
    rintro i (_|_) hr hs
    · exact iff_of_false Bool.false_ne_true (sk.ahead_lt src.symm h hs hr).not_gt
    · exact iff_of_true rfl
        (sk.mouth i r true s true hr hs tgt (rev s r d.symm src.symm tgt.symm h))

theorem parallel_bits (rev : U.Reversed) (d : r ≠ s)
    (src : P.source r = P.source s) (tgt : P.target r = P.target s) :
    ∃ x y : Bool, A.Respects r s (Mode.corners x y (!y) (!x)) := by
  obtain ⟨x,hx⟩ := sk.end_bits rev d src tgt
  have ne : P.source r ≠ P.target r := fun g => (P.trace_link r).ne (congrArg Subtype.val g)
  refine ⟨x,P.lamp (P.source r) (P.target r),?_⟩
  intro i b c hr hs er es eq
  have mr := A.fixed r i b hr er
  have ms := A.fixed s i c hs es
  cases b <;> cases c
  · exact hx i false mr ms
  · have hh := sk.lamp_cmp mr ms (show P.source r ≠ P.target s by rw [← tgt]; exact ne) eq
    change P.lamp (P.source r) (P.target s) = true ↔ _ at hh
    rwa [← tgt] at hh
  · have hh := sk.lamp_cmp mr ms (show P.target r ≠ P.source s by rw [← src]; exact ne.symm) eq
    change P.lamp (P.target r) (P.source s) = true ↔ _ at hh
    change site P.D (P.target r)=site P.D (P.source s) at eq
    rw [← src] at hh eq
    rwa [lamp_flip ne eq.symm] at hh
  · exact hx i true mr ms

theorem parallel {st : P.Lanes} (hg : A.Good st)
    (rev : U.Reversed) (d : r ≠ s) (src : P.source r = P.source s)
    (tgt : P.target r = P.target s) : ∀ i, ¬ A.Alt st i r s := by
  obtain ⟨x,y,h⟩ := sk.parallel_bits rev d src tgt
  intro i hi
  have parity := (sk.predict hg d true h).mp ⟨i,hi⟩
  have f : P.fromSite s=P.fromSite r := congrArg (site P.D) src.symm
  have t : P.toSite s=P.toSite r := congrArg (site P.D) tgt.symm
  rw [f,t,P.M.mirror _ _ (P.valid r) x y] at parity
  contradiction

#print axioms parallel

end Address.Sketch
end Plan
end
end Kuratowski.OnePart
