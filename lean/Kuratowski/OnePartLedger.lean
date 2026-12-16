import Kuratowski.WeightedLedger
import Kuratowski.PortCoordinates

/-! Native one-part budgets for the weighted crossing argument.

The path assignment preserves prescribed singleton paths. The old-edge
charges use the actual retained labels, including an independently
recognizable second witness when a second old edge is crossed.
No route, admissible C3 span, or subdivision construction is inferred
from its charge. -/
namespace Kuratowski.OnePartLedger

open scoped BigOperators
open WeightedLedger
universe u v q r t
variable {V : Type u} {E : Type v} {Q : Type q} {R : Type r} {T : Type t}
variable [DecidableEq E]

omit [DecidableEq E] in
theorem edgeMass_mono (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    {A B : Finset E} (h : A ⊆ B) : edgeMass w A ≤ edgeMass w B :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun e _ _ => hw e)

theorem edgeMass_pair (w : E → ℕ) {e f : E} (h : e ≠ f) :
    edgeMass w {e,f} = w e * w f :=
  Finset.prod_pair h

/-- Integer I3 without a truncated subtraction on the right. When the
path mass is reserved first, only the indicated surcharge is spent. -/
theorem reserved_mass_plus_first_surcharge (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    {need path witness : Finset E} {f : E} (need_path : need ⊆ path)
    (fresh : f ∉ path) (retain : insert f path ⊆ witness) :
    edgeMass w path + (w f - 1) * edgeMass w need ≤ edgeMass w witness := by
  calc
    _ ≤ edgeMass w path + (w f - 1) * edgeMass w path :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (edgeMass_mono w hw need_path)) _
    _ = edgeMass w (insert f path) := by
      have hins : edgeMass w (insert f path) = w f * edgeMass w path :=
        Finset.prod_insert fresh
      rw [hins]
      calc
        _ = 1 * edgeMass w path + (w f - 1) * edgeMass w path := by simp
        _ = (1 + (w f - 1)) * edgeMass w path := (Nat.add_mul ..).symm
        _ = _ := by rw [Nat.add_comm 1, Nat.sub_add_cancel (hw f)]
    _ ≤ _ := edgeMass_mono w hw retain

theorem first_surcharge_le_residual_mass (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    {need path witness : Finset E} {f : E} (need_path : need ⊆ path)
    (fresh : f ∉ path) (retain : insert f path ⊆ witness) :
    (w f - 1) * edgeMass w need ≤ edgeMass w witness - edgeMass w path :=
  Nat.le_sub_of_add_le (by
    simpa only [Nat.add_comm] using
      reserved_mass_plus_first_surcharge w hw need_path fresh retain)

structure Bill (E : Type v) [DecidableEq E] (Q : Type q) (R : Type r) (T : Type t) where
  core : Finset E
  reserved : Set Q
  fixed : reserved → R
  need : Q → Finset E
  path : R → Finset E
  first : Q → Option E
  laterRoot : T ↪ reserved
  laterEdge : T → E
  main : R → Finset E
  later : T → Finset E
  decode : Finset E → Finset E → Option R
  protects_first : ∀ x e, first x = some e → x ∈ reserved
  root_singleton : ∀ x : reserved, ∃ e, need x.val = {e}
  main_path : ∀ p, path p ⊆ main p
  first_old : ∀ (x : reserved) e, first x.val = some e → e ∈ core
  first_fresh : ∀ (x : reserved) e, first x.val = some e → e ∉ path (fixed x)
  main_retains : ∀ (x : reserved) e, first x.val = some e → e ∈ main (fixed x)
  later_old : ∀ t, laterEdge t ∈ core
  later_fresh : ∀ t, laterEdge t ∉ path (fixed (laterRoot t))
  later_retains : ∀ t, insert (laterEdge t) (path (fixed (laterRoot t))) ⊆ later t
  main_read : ∀ p, decode (externalTrace core (main p)) (main p ∩ core) = some p
  later_read : ∀ t, decode (externalTrace core (later t)) (later t ∩ core) = some (fixed (laterRoot t))
  separate : ∀ t, main (fixed (laterRoot t)) ≠ later t

omit [DecidableEq E] in
theorem sum_le_of_embedding [Fintype Q] [Fintype R] (p : Q → ℕ) (u : R → ℕ)
    (g : Q ↪ R) (h : ∀ x, p x ≤ u (g x)) : ∑ x, p x ≤ ∑ y, u y := by
  calc
    _ ≤ ∑ x, u (g x) := Finset.sum_le_sum fun x _ => h x
    _ = ∑ y ∈ Finset.univ.map g, u y := (Finset.sum_map _ g u).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

namespace Bill

variable (b : Bill E Q R T)

def demand (b : Bill E Q R T) : Q ⊕ T → Finset E
  | .inl x => (b.first x).elim (b.need x) (fun f => insert f (b.need x))
  | .inr t => insert (b.laterEdge t) (b.need (b.laterRoot t).val)

def witness (b : Bill E Q R T) (g : Q ↪ R) : Q ⊕ T → Finset E
  | .inl x => b.main (g x)
  | .inr t => b.later t

def readPath (S : Finset E) : Option R :=
  b.decode (externalTrace b.core S) (S ∩ b.core)

theorem demand_subset (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (j : Q ⊕ T) :
    b.demand j ⊆ b.witness g j := by
  cases j with
  | inl x =>
    cases h : b.first x with
    | none =>
      change ((b.first x).elim _ _) ⊆ b.main (g x)
      rw [h]
      exact (matched x).trans (b.main_path (g x))
    | some e =>
      let a : b.reserved := ⟨x,b.protects_first x e h⟩
      change ((b.first x).elim _ _) ⊆ b.main (g x)
      rw [h]
      change insert e (b.need x) ⊆ b.main (g x)
      have hkeep : e ∈ b.main (g x) := by
        have hfix := fixed a
        change g x = b.fixed a at hfix
        rw [hfix]
        exact b.main_retains a e h
      exact Finset.insert_subset_iff.mpr ⟨hkeep,
        (matched x).trans (b.main_path (g x))⟩
  | inr t =>
    let a := b.laterRoot t
    have h : b.need a.val ⊆ b.path (b.fixed a) := fixed a ▸ matched a.val
    exact (Finset.insert_subset_insert _ h).trans (b.later_retains t)

theorem witness_injective (g : Q ↪ R)
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) : Function.Injective (b.witness g) := by
  have fixedInjective : Function.Injective b.fixed := by
    intro x y heq
    exact Subtype.ext (g.injective ((fixed x).trans (heq.trans (fixed y).symm)))
  intro x y heq
  have h := congrArg b.readPath heq
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h' : some (g x) = some (g y) :=
        (b.main_read (g x)).symm.trans (h.trans (b.main_read (g y)))
      exact congrArg Sum.inl (g.injective (Option.some.inj h'))
    | inr y =>
      have h' : g x = b.fixed (b.laterRoot y) := Option.some.inj
        ((b.main_read (g x)).symm.trans (h.trans (b.later_read y)))
      change b.main (g x) = b.later y at heq
      exact False.elim (b.separate y (h' ▸ heq))
  | inr x =>
    cases y with
    | inl y =>
      have h' : b.fixed (b.laterRoot x) = g y := Option.some.inj
        ((b.later_read x).symm.trans (h.trans (b.main_read (g y))))
      change b.later x = b.main (g y) at heq
      exact False.elim (b.separate x (h'.symm ▸ heq.symm))
    | inr y =>
      have h' : b.fixed (b.laterRoot x) = b.fixed (b.laterRoot y) := Option.some.inj
        ((b.later_read x).symm.trans (h.trans (b.later_read y)))
      exact congrArg Sum.inr (b.laterRoot.injective (fixedInjective h'))

def firstExtra (w : E → ℕ) (x : Q) : ℕ :=
  (b.first x).elim 0 (fun f => (w f - 1) * edgeMass w (b.need x))

theorem first_primary_price (g : Q ↪ R)
    (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ)
    {x : Q} {f : E} (h : b.first x = some f) :
    ∃ e, b.need x = {e} ∧ e ≠ f ∧ edgeMass w (b.demand (.inl x)) = w e * w f := by
  let a : b.reserved := ⟨x,b.protects_first x f h⟩
  have hn : f ∉ b.need x := by
    intro hm
    have hg : g x = b.fixed a := fixed a
    exact b.first_fresh a f h (hg ▸ matched x hm)
  obtain ⟨e,he⟩ := b.root_singleton a
  change b.need x = {e} at he
  have hef : e ≠ f := by
    intro hh
    apply hn
    simp [he,hh]
  refine ⟨e,he,hef,?_⟩
  simp only [demand,h,Option.elim_some,he]
  rw [edgeMass_pair w hef.symm, Nat.mul_comm]

theorem second_primary_price (g : Q ↪ R)
    (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ) (t : T) :
    ∃ e, b.need (b.laterRoot t).val = {e} ∧ e ≠ b.laterEdge t ∧
      edgeMass w (b.demand (.inr t)) = w e * w (b.laterEdge t) := by
  let a := b.laterRoot t
  have hn : b.laterEdge t ∉ b.need a.val := by
    intro hm
    exact b.later_fresh t (fixed a ▸ matched a.val hm)
  obtain ⟨e,he⟩ := b.root_singleton a
  change b.need (b.laterRoot t).val = {e} at he
  have hef : e ≠ b.laterEdge t := by
    intro hh
    apply hn
    change b.laterEdge t ∈ b.need (b.laterRoot t).val
    simp [he,hh]
  refine ⟨e,he,hef,?_⟩
  simp only [demand,he]
  rw [edgeMass_pair w hef.symm, Nat.mul_comm]

theorem primary_price_eq_reserve_plus_extra (g : Q ↪ R)
    (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ)
    (hw : ∀ e, 1 ≤ w e) (x : Q) :
    edgeMass w (b.demand (.inl x)) = edgeMass w (b.need x) + b.firstExtra w x := by
  cases h : b.first x with
  | none => simp [demand,firstExtra,h]
  | some f =>
    let a : b.reserved := ⟨x,b.protects_first x f h⟩
    have hn : f ∉ b.need x := by
      intro hm
      have hg : g x = b.fixed a := fixed a
      exact b.first_fresh a f h (hg ▸ matched x hm)
    simp only [demand,firstExtra,h,Option.elim_some]
    have hins : edgeMass w (insert f (b.need x)) = w f * edgeMass w (b.need x) :=
      Finset.prod_insert hn
    rw [hins]
    calc
      _ = (1 + (w f - 1)) * edgeMass w (b.need x) := by
        rw [Nat.add_comm 1, Nat.sub_add_cancel (hw f)]
      _ = _ := by rw [Nat.add_mul, one_mul]

theorem first_extra_le_residual (g : Q ↪ R)
    (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ)
    (hw : ∀ e, 1 ≤ w e) (x : Q) :
    b.firstExtra w x ≤ edgeMass w (b.main (g x)) - edgeMass w (b.path (g x)) := by
  cases h : b.first x with
  | none => simp [firstExtra,h]
  | some f =>
    let a : b.reserved := ⟨x,b.protects_first x f h⟩
    have hg : g x = b.fixed a := fixed a
    simp only [firstExtra,h,Option.elim_some]
    rw [hg]
    exact first_surcharge_le_residual_mass w hw (hg ▸ matched x) (b.first_fresh a f h)
      (Finset.insert_subset_iff.mpr ⟨b.main_retains a f h,b.main_path (b.fixed a)⟩)

section Finite

variable [Fintype Q] [Fintype T]

def witnessSet (g : Q ↪ R) : Finset (Finset E) := Finset.univ.image (b.witness g)

theorem sum_demand_le_witness_mass (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    (∑ j : Q ⊕ T, edgeMass w (b.demand j)) ≤ ∑ H ∈ b.witnessSet g, edgeMass w H := by
  calc
    _ ≤ ∑ j : Q ⊕ T, edgeMass w (b.witness g j) :=
      Finset.sum_le_sum fun j _ => edgeMass_mono w hw (b.demand_subset g matched fixed j)
    _ = _ := (Finset.sum_image (b.witness_injective g fixed).injOn).symm

omit [Fintype T] in
/-- I3 alternative: reserve every unmodified path mass first and use
only the residual portion for its first old-edge crossing. The two
terms recombine exactly to the mass of each primary witness. -/
theorem sum_primary_demand_le_by_surplus [Fintype R]
    (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    (∑ x : Q, edgeMass w (b.demand (.inl x))) ≤ ∑ p : R, edgeMass w (b.main p) := by
  have base : (∑ x, edgeMass w (b.need x)) ≤ ∑ p, edgeMass w (b.path p) :=
    sum_le_of_embedding _ _ g (fun x => edgeMass_mono w hw (matched x))
  have extra : (∑ x, b.firstExtra w x) ≤
      ∑ p, (edgeMass w (b.main p) - edgeMass w (b.path p)) :=
    sum_le_of_embedding _ _ g (b.first_extra_le_residual g matched fixed w hw)
  calc
    _ = ∑ x, (edgeMass w (b.need x) + b.firstExtra w x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact b.primary_price_eq_reserve_plus_extra g matched fixed w hw x
    _ = (∑ x, edgeMass w (b.need x)) + ∑ x, b.firstExtra w x := Finset.sum_add_distrib
    _ ≤ (∑ p, edgeMass w (b.path p)) + ∑ p,
        (edgeMass w (b.main p) - edgeMass w (b.path p)) := Nat.add_le_add base extra
    _ = ∑ p, edgeMass w (b.main p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      exact Nat.add_sub_of_le (edgeMass_mono w hw (b.main_path p))

def allWitness (b : Bill E Q R T) : R ⊕ T → Finset E :=
  Sum.elim b.main b.later

omit [Fintype Q] [Fintype T] in
theorem allWitness_injective (fixedInj : Function.Injective b.fixed) :
    Function.Injective b.allWitness := by
  intro x y heq
  have h := congrArg b.readPath heq
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      exact congrArg Sum.inl (Option.some.inj
        ((b.main_read x).symm.trans (h.trans (b.main_read y))))
    | inr y =>
      have h' : x = b.fixed (b.laterRoot y) := Option.some.inj
        ((b.main_read x).symm.trans (h.trans (b.later_read y)))
      change b.main x = b.later y at heq
      exact False.elim (b.separate y (h' ▸ heq))
  | inr x =>
    cases y with
    | inl y =>
      have h' : b.fixed (b.laterRoot x) = y := Option.some.inj
        ((b.later_read x).symm.trans (h.trans (b.main_read y)))
      change b.later x = b.main y at heq
      exact False.elim (b.separate x (h'.symm ▸ heq.symm))
    | inr y =>
      have h' : b.fixed (b.laterRoot x) = b.fixed (b.laterRoot y) := Option.some.inj
        ((b.later_read x).symm.trans (h.trans (b.later_read y)))
      exact congrArg Sum.inr (b.laterRoot.injective (fixedInj h'))

def allWitnessSet [Fintype R] : Finset (Finset E) := Finset.univ.image b.allWitness

/-- Full I3 alternative: spend a first surplus per reserved standard
path and a wholly separate witness per second request. The image
is over actual graph edge sets, not over duplicated path names. -/
theorem sum_demand_le_all_witnesses_by_surplus [Fintype R]
    (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    (∑ j : Q ⊕ T, edgeMass w (b.demand j)) ≤ ∑ H ∈ b.allWitnessSet, edgeMass w H := by
  have hi : Function.Injective b.fixed := by
    intro x y h
    exact Subtype.ext (g.injective ((fixed x).trans (h.trans (fixed y).symm)))
  rw [Fintype.sum_sum_type]
  calc
    _ ≤ (∑ p : R, edgeMass w (b.main p)) + ∑ t : T, edgeMass w (b.later t) :=
      Nat.add_le_add (b.sum_primary_demand_le_by_surplus g matched fixed w hw)
        (Finset.sum_le_sum fun t _ => edgeMass_mono w hw (b.demand_subset g matched fixed (.inr t)))
    _ = ∑ j : R ⊕ T, edgeMass w (b.allWitness j) :=
      (Fintype.sum_sum_type (fun j : R ⊕ T => edgeMass w (b.allWitness j))).symm
    _ = _ := (Finset.sum_image (b.allWitness_injective hi).injOn).symm

variable {G : Graph V E} {F : Finset E}

abbrev Event (D : PL.Drawing G F) (tag : Fin D.crossings → Family) :=
  {i : Fin D.crossings // tag i = .onePart}

def crossingEdges (D : PL.Drawing G F) (i : Fin D.crossings) : Finset E :=
  {(D.event i).first.val, (D.event i).second.val}

/-- Every point is billed by actual edge IDs; injectivity prevents
two points from drawing on the same primary or second ticket. -/
theorem drawing_charge_le_demand (D : PL.Drawing G F) (tag : Fin D.crossings → Family)
    (pay : Event D tag ↪ (Q ⊕ T))
    (cover : ∀ i, crossingEdges D i.val ⊆ b.demand (pay i))
    (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    drawingCharge D w tag .onePart ≤ ∑ j : Q ⊕ T, edgeMass w (b.demand j) := by
  classical
  let : Fintype (Event D tag) := Fintype.ofFinite _
  let price (i : Fin D.crossings) := w (D.event i).first.val * w (D.event i).second.val
  have hsub : (∑ i ∈ Finset.univ with tag i = .onePart, price i) =
      ∑ i : Event D tag, price i.val :=
    Finset.sum_subtype _ (fun i => by simp) _
  change (∑ i ∈ Finset.univ with tag i = .onePart, price i) ≤ _
  rw [hsub]
  calc
    _ ≤ ∑ i : Event D tag, edgeMass w (b.demand (pay i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (D.event i.val).first.val ≠ (D.event i.val).second.val :=
        fun e => (D.event i.val).distinct (Subtype.ext e)
      have hp : edgeMass w (crossingEdges D i.val) = price i.val := edgeMass_pair w h
      rw [← hp]
      exact edgeMass_mono w hw (cover i)
    _ = ∑ j ∈ Finset.univ.map pay, edgeMass w (b.demand j) :=
      (Finset.sum_map (Finset.univ : Finset (Event D tag)) pay
        (fun j => edgeMass w (b.demand j))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem drawing_charge_le_witness_mass (D : PL.Drawing G F) (tag : Fin D.crossings → Family)
    (pay : Event D tag ↪ (Q ⊕ T))
    (cover : ∀ i, crossingEdges D i.val ⊆ b.demand (pay i))
    (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    drawingCharge D w tag .onePart ≤ ∑ H ∈ b.witnessSet g, edgeMass w H :=
  (b.drawing_charge_le_demand D tag pay cover w hw).trans
    (b.sum_demand_le_witness_mass g matched fixed w hw)


/-- This predicate has just the information required by the one-part
fibre of WeightedLedger. No mass from another fibre is spent. -/
def Certifies (D : PL.Drawing G F) (tag : Fin D.crossings → Family)
    {P : Type*} [DecidableEq P] (core chords : Finset E) (owner : E → P)
    (uses : Finset (Finset E)) : Prop :=
  (∀ H ∈ uses, H ⊆ F ∧ IsKuratowski G H ∧ familyOf core chords owner H = some .onePart) ∧
  (∀ w : E → ℕ, (∀ e ∈ F, 1 ≤ w e) →
    drawingCharge D w tag .onePart ≤ ∑ H ∈ uses, edgeMass w H)

theorem certifies_one_part (D : PL.Drawing G F) (tag : Fin D.crossings → Family)
    (pay : Event D tag ↪ (Q ⊕ T))
    (cover : ∀ i, crossingEdges D i.val ⊆ b.demand (pay i))
    (g : Q ↪ R) (matched : ∀ x, b.need x ⊆ b.path (g x))
    (fixed : ∀ x : b.reserved, g x.val = b.fixed x)
    {P : Type*} [DecidableEq P] (chords : Finset E) (owner : E → P)
    (validMain : ∀ r, b.main r ⊆ F ∧ IsKuratowski G (b.main r) ∧
      familyOf b.core chords owner (b.main r) = some .onePart)
    (validLater : ∀ t, b.later t ⊆ F ∧ IsKuratowski G (b.later t) ∧
      familyOf b.core chords owner (b.later t) = some .onePart) :
    Certifies D tag b.core chords owner (b.witnessSet g) := by
  have hW : ∀ H ∈ b.witnessSet g,
      H ⊆ F ∧ IsKuratowski G H ∧ familyOf b.core chords owner H = some .onePart := by
    intro H hH
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hH
    cases j with
    | inl x => exact validMain (g x)
    | inr t => exact validLater t
  refine ⟨hW,?_⟩
  intro w hw
  let w' (e : E) := if e ∈ F then w e else 1
  have hw' : ∀ e, 1 ≤ w' e := by
    intro e
    by_cases h : e ∈ F
    · simpa [w',h] using hw e h
    · simp [w',h]
  have hc : drawingCharge D w' tag .onePart = drawingCharge D w tag .onePart := by
    unfold drawingCharge subtotal
    apply Finset.sum_congr rfl
    intro i _
    simp [w', (D.event i).first.property, (D.event i).second.property]
  have hm : (∑ H ∈ b.witnessSet g, edgeMass w' H) = ∑ H ∈ b.witnessSet g, edgeMass w H := by
    apply Finset.sum_congr rfl
    intro H hH
    unfold edgeMass
    apply Finset.prod_congr rfl
    intro e he
    simp [w', (hW H hH).1 he]
  simpa only [hc,hm] using b.drawing_charge_le_witness_mass D tag pay cover g matched fixed w' hw'

end Finite
end Bill

omit [DecidableEq E] in
theorem real_weight_eq_native_cast (w : E → ℕ) (H : Finset E) :
    PortMatching.weight (fun e => (w e : ℝ)) H = (edgeMass w H : ℝ) :=
  (Nat.cast_prod w H).symm

section FromC3

universe c k
variable {C : Type c} [LinearOrder C] {K : Type k} [Field K]
variable {ret : Set C} {allowed : C → C → Prop}
variable [Fintype (PortCoordinates.Query ret allowed)] [Fintype R]

open PortCoordinates in
/-- I1/I2 specialized to the exact free-coordinate requests. The matching
is obtained with all-one tariffs, and then used for every integral
tariff. The C3 input and protected singleton rows are explicit. -/
theorem match_of_free_C3
    (b : Bill E (Query ret allowed) R T) (inc : C ↪ E)
    (needEq : ∀ x, b.need x = x.support.map inc)
    (legs : Finset C) (hret : ∀ i ∈ ret, i ∈ legs)
    (hs : ∀ i j, allowed i j ↔ allowed j i)
    (spanC3 : ∀ A : C → C → K, admissible legs ret allowed A →
      A ∈ Submodule.span K (Set.range (fun p => square (freeIndicator inc (b.path p)))))
    (hfix : ∀ x : b.reserved, ∃ d : {c : C // c ∉ ret}, x.val = Sum.inl d ∧
      ∀ i, inc i ∈ b.path (b.fixed x) ↔ i = d.val) :
    ∃ g : Query ret allowed ↪ R, (∀ x, b.need x ⊆ b.path (g x)) ∧
      (∀ x : b.reserved, g x.val = b.fixed x) ∧
      (∀ w : E → ℕ, (∀ e, 1 ≤ w e) →
        (∑ x : Query ret allowed, edgeMass w (b.need x)) ≤ ∑ p, edgeMass w (b.path p)) := by
  obtain ⟨g,hm,hf,_⟩ := paths_matched legs hret hs inc b.path spanC3
    b.reserved b.fixed hfix (fun _ => 1) (fun _ => le_rfl)
  have matched : ∀ x, b.need x ⊆ b.path (g x) := fun x => (needEq x).symm ▸ hm x
  exact ⟨g,matched,hf,fun w hw => sum_le_of_embedding _ _ g
    (fun x => edgeMass_mono w hw (matched x))⟩

open PortCoordinates in
/-- Native one-part budget from C3, actual witnesses, and exact point
billing. The resulting finite family works for all positive weights. -/
theorem one_part_budget_of_free_C3 [Fintype T] {G : Graph V E} {F : Finset E}
    (b : Bill E (Query ret allowed) R T) (inc : C ↪ E)
    (needEq : ∀ x, b.need x = x.support.map inc)
    (legs : Finset C) (hret : ∀ i ∈ ret, i ∈ legs)
    (hs : ∀ i j, allowed i j ↔ allowed j i)
    (spanC3 : ∀ A : C → C → K, admissible legs ret allowed A →
      A ∈ Submodule.span K (Set.range (fun p => square (freeIndicator inc (b.path p)))))
    (hfix : ∀ x : b.reserved, ∃ d : {c : C // c ∉ ret}, x.val = Sum.inl d ∧
      ∀ i, inc i ∈ b.path (b.fixed x) ↔ i = d.val)
    (D : PL.Drawing G F) (tag : Fin D.crossings → Family)
    (pay : Bill.Event D tag ↪ (Query ret allowed ⊕ T))
    (cover : ∀ i, Bill.crossingEdges D i.val ⊆ b.demand (pay i))
    {P : Type*} [DecidableEq P] (chords : Finset E) (owner : E → P)
    (validMain : ∀ r, b.main r ⊆ F ∧ IsKuratowski G (b.main r) ∧
      familyOf b.core chords owner (b.main r) = some .onePart)
    (validLater : ∀ t, b.later t ⊆ F ∧ IsKuratowski G (b.later t) ∧
      familyOf b.core chords owner (b.later t) = some .onePart) :
    ∃ uses : Finset (Finset E), Bill.Certifies D tag b.core chords owner uses := by
  obtain ⟨g,hm,hg,_⟩ := match_of_free_C3 b inc needEq legs hret hs spanC3 hfix
  exact ⟨b.witnessSet g, b.certifies_one_part D tag pay cover g hm hg chords owner validMain validLater⟩

end FromC3
end Kuratowski.OnePartLedger
