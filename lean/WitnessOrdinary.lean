import WitnessShadowCheck
import WitnessShadowSlots
import WitnessChecks5
import WitnessChecks6

/-! From four distinct terminals of two marked owners to a native
subdivision whose extra edge set is exactly their two physical paths. -/
namespace Kuratowski.OnePart
open Classical CoreBridges FiniteWitness Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Pass
theorem all_checks (e f : k.Edge) : Check e f := by
  cases k
  · exact five _ _
  · exact six _ _

theorem corridor (M : Mode k) {e f : k.Edge} {b d : Site k}
    (hne : notSameNode b d) {bc bd : Bool} (h : bc=true → bd=true) :
    M.passTest e b f d bc bd := by
  by_cases hh : localAt e b ∨ localAt f d
  · obtain ⟨hl,hm,hr⟩ := M.checked e f b d hne hh
    cases bc <;> cases bd
    · exact hr
    · exact hm
    · exact (Bool.false_ne_true (h rfl)).elim
    · exact hl
  · exact .inl ⟨fun h₀ => (hh (.inl h₀)).elim,fun h₀ => (hh (.inr h₀)).elim,
      fun _ h₀ => (hh (.inl h₀)).elim⟩

end Pass

namespace Plan.Address
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}

theorem Alt.reversed {st : P.Lanes} {i : ℕ} {r s : P.Thread} (h : A.Alt st i r s)
    (d : r ≠ s) : A.Alt st i s r := by
  have ne (u v : Bool) : A.slot st i r u ≠ A.slot st i s v :=
    fun e => d (A.slot_injective st h.1 h.2.1 e).1
  refine ⟨h.2.1,h.1,?_⟩
  have hf := ne false false
  have hg := ne false true
  have hi := ne true false
  have hj := ne true true
  have halt := h.2.2
  unfold alternate inside at halt ⊢
  omega

namespace Sketch
variable (sk : A.Sketch U)
include sk
theorem ordinary_ordered {st : P.Lanes} (hg : A.Good st)
    (pick : P.Pick) (r s : P.Thread) (d : P.componentOf r ≠ P.componentOf s)
    (hm : MarkOf P.D (P.source r).val) (hn : MarkOf P.D (P.source s).val)
    (ac : (P.source r).val < (P.source s).val)
    (d3 : P.target r ≠ P.source s) (d4 : P.target r ≠ P.target s)
    (hex : ∃ i,A.Alt st i r s) : ∃ S,P.MixedProof pick r s S := by
  have ne : r ≠ s := fun h => d (congrArg _ h)
  have ab := P.marked_ascends r ((P.marked_iff r).mpr hm)
  have cd := P.marked_ascends s ((P.marked_iff s).mpr hn)
  have ad := lt_trans ac cd
  have h : Pass.Forward P.D (P.source r) (P.target r) (P.source s) (P.target s) :=
    ⟨ab,ac,cd,fun e => d3 (Subtype.ext e),fun e => d4 (Subtype.ext e)⟩
  obtain ⟨e,he⟩ := P.marked_origin r ((P.marked_iff r).mpr hm)
  obtain ⟨f,hf⟩ := P.marked_origin s ((P.marked_iff s).mpr hn)
  have distinct (u v : Bool) : P.stump r u ≠ P.stump s v := by
    cases u <;> cases v
    · exact fun g => ac.ne (congrArg Subtype.val g)
    · exact fun g => ad.ne (congrArg Subtype.val g)
    · exact d3
    · exact d4
  let bc := decide ((P.target r).val < (P.source s).val)
  let bd := decide ((P.target r).val < (P.target s).val)
  have order (u v : Bool) : (P.stump r u).val < (P.stump s v).val ↔
      (if u then (if v then bd else bc) else true) = true := by
    cases u <;> cases v
    · exact iff_of_true ac rfl
    · exact iff_of_true ad rfl
    · exact decide_eq_true_iff.symm
    · exact decide_eq_true_iff.symm
  have bridge : bc=true → bd=true := fun g =>
    decide_eq_true_iff.mpr (lt_trans (of_decide_eq_true g) cd)
  have forbid (lane : Bool) : ¬ P.M.still (.inr e) (P.toSite r) (.inr f)
      (P.toSite s) bc bd lane = true := by
    intro g
    rw [← he,← hf] at g
    obtain ⟨i,hi⟩ := hex
    exact sk.shadow_refute hg ne distinct order g i hi
  have hne : Pass.notSameNode (P.toSite r) (P.toSite s) :=
    Pass.distinct_node (X:=P.D) (b:=P.target r) (d:=P.target s) h.bd
  have test := Pass.corridor P.M (e:=e) (f:=f) hne bridge
  obtain ⟨one,two,both⟩ := test.resolve_right (not_or.mpr ⟨forbid true,forbid false⟩)
  apply P.pair_matched pick r s d
  refine h.four_match P.ord he hf one two ?_ (Pass.all_checks e f)
  simpa only [bc,bd,decide_eq_true_iff,Plan.toSite] using both

theorem ordinary {st : P.Lanes} (hg : A.Good st) (pick : P.Pick)
    (r s : P.Thread) (d : P.componentOf r ≠ P.componentOf s)
    (hm : MarkOf P.D (P.source r).val) (hn : MarkOf P.D (P.source s).val)
    (d1 : P.source r ≠ P.source s) (d2 : P.source r ≠ P.target s)
    (d3 : P.target r ≠ P.source s) (d4 : P.target r ≠ P.target s)
    (hex : ∃ i,A.Alt st i r s) : ∃ S,P.MixedProof pick r s S := by
  rcases lt_or_gt_of_ne (show (P.source r).val ≠ (P.source s).val
      from fun g => d1 (Subtype.ext g)) with ac|ca
  · exact sk.ordinary_ordered hg pick r s d hm hn ac d3 d4 hex
  · obtain ⟨i,hi⟩ := hex
    obtain ⟨S,hS⟩ := sk.ordinary_ordered hg pick s r d.symm hn hm ca d2.symm d4.symm
      ⟨i,hi.reversed (fun h => d (congrArg _ h))⟩
    exact ⟨S,P.mixed_flip hS⟩

#print axioms ordinary
end Sketch
end Plan.Address
end
end Kuratowski.OnePart
