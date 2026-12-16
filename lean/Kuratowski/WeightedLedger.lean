import Kuratowski.PLDrawing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Final budget aggregation on the native graph's labelled edge sets.

The four families supply actual subdivision supports and independent
within-family budget inequalities. The same edge set must not be used by
two witnesses, even if they have different descriptive constructions.
No geometric existence or crossing classification is asserted here. -/
namespace Kuratowski.WeightedLedger

open scoped BigOperators
universe u v i p d
variable {V : Type u} {E : Type v} {I : Type i}

inductive Family where
  | base
  | onePart
  | twoPart
  | crossedChord
  deriving DecidableEq

instance : Fintype Family :=
  ⟨{.base, .onePart, .twoPart, .crossedChord}, by intro x; cases x <;> decide⟩

/-- Summation over the exact fibre of a family label. Repeated geometric
crossings remain distinct when the index is a crossing number index. -/
def subtotal [Fintype I] (tag : I → Family) (price : I → ℕ) (f : Family) : ℕ :=
  ∑ x ∈ Finset.univ with tag x = f, price x

theorem subtotal_sum [Fintype I] (tag : I → Family) (price : I → ℕ) :
    ∑ f, subtotal tag price f = ∑ x, price x := by
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := tag)
    (fun x _ => Finset.mem_univ (tag x)) price

section DisjointFamilies

variable [Fintype E] {G : Graph V E} {F : Finset E}

/-- Disjoint collections of actual edge-set occurrences can all be paid
from the occurrence count, with no division by the number of labels. -/
theorem disjoint_families_mass_le (w : E → ℕ)
    (uses : Family → Finset (Finset E))
    (valid : ∀ f S, S ∈ uses f → S ⊆ F ∧ IsKuratowski G S)
    (disjoint : Pairwise (fun a b => Disjoint (uses a) (uses b))) :
    (∑ f, ∑ S ∈ uses f, edgeMass w S) ≤ weightedCount G w F := by
  classical
  calc
    (∑ f, ∑ S ∈ uses f, edgeMass w S) =
        ∑ S ∈ Finset.univ.biUnion uses, edgeMass w S :=
      (Finset.sum_biUnion
        (s := Finset.univ) (t := uses) (f := edgeMass w)
        (fun a _ b _ h => disjoint h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro S h
      obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp h
      exact (mem_kuratowskiSets G F S).mpr (valid f S hf))

/-- Individual representatives can instead be indexed by any finite type,
provided equality of genuine supports cannot identify two indices. -/
theorem distinct_representatives_mass_le [Fintype I] (w : E → ℕ)
    (support : I → Finset E) (inj : Function.Injective support)
    (valid : ∀ x, support x ⊆ F ∧ IsKuratowski G (support x)) :
    (∑ x, edgeMass w (support x)) ≤ weightedCount G w F := by
  classical
  calc
    (∑ x, edgeMass w (support x)) =
        ∑ S ∈ Finset.univ.image support, edgeMass w S :=
      (Finset.sum_image (s := Finset.univ) (f := edgeMass w) inj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro S h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact (mem_kuratowskiSets G F _).mpr (valid x))

theorem aggregate_disjoint (w : E → ℕ) (total : ℕ) (charge : Family → ℕ)
    (uses : Family → Finset (Finset E))
    (valid : ∀ f S, S ∈ uses f → S ⊆ F ∧ IsKuratowski G S)
    (disjoint : Pairwise (fun a b => Disjoint (uses a) (uses b)))
    (perFamily : ∀ f, charge f ≤ ∑ S ∈ uses f, edgeMass w S)
    (covered : total ≤ ∑ f, charge f) :
    total ≤ weightedCount G w F :=
  covered.trans ((Finset.sum_le_sum fun f _ => perFamily f).trans
    (disjoint_families_mass_le w uses valid disjoint))

theorem aggregate_injective [Fintype I] (w : E → ℕ) (total : ℕ) (charge : Family → ℕ)
    (tag : I → Family) (support : I → Finset E) (inj : Function.Injective support)
    (valid : ∀ x, support x ⊆ F ∧ IsKuratowski G (support x))
    (perFamily : ∀ f, charge f ≤ subtotal tag (fun x => edgeMass w (support x)) f)
    (covered : total ≤ ∑ f, charge f) :
    total ≤ weightedCount G w F := by
  apply covered.trans
  calc
    (∑ f, charge f) ≤ ∑ f, subtotal tag (fun x => edgeMass w (support x)) f :=
      Finset.sum_le_sum fun f _ => perFamily f
    _ = ∑ x, edgeMass w (support x) := subtotal_sum _ _
    _ ≤ _ := distinct_representatives_mass_le w support inj valid

end DisjointFamilies

section TraceKeys

variable {P : Type p} {Variant : Type d} [DecidableEq E] [DecidableEq P]

def externalTrace (core support : Finset E) : Finset E := support \ core

def realChordTrace (core chords support : Finset E) : Finset E :=
  externalTrace core support ∩ chords

/-- Only external, nonchord labels contribute parts. Thus an auxiliary
geometric side never contributes unless it is an actual edge label. -/
def partTrace (core chords : Finset E) (owner : E → P) (support : Finset E) : Finset P :=
  (externalTrace core support \ chords).image owner

/-- The four allowed trace patterns: no exterior, one part, two parts,
or one part with one actual crossed chord. Reject all other patterns. -/
def familyOf (core chords : Finset E) (owner : E → P) (support : Finset E) : Option Family :=
  let c := (realChordTrace core chords support).card
  let p := (partTrace core chords owner support).card
  if c = 0 then
    if p = 0 then some .base else
    if p = 1 then some .onePart else
    if p = 2 then some .twoPart else none
  else if c = 1 ∧ p = 1 then some .crossedChord else none

theorem familyOf_base (core chords : Finset E) (owner : E → P) {S : Finset E}
    (inside : S ⊆ core) : familyOf core chords owner S = some .base := by
  have hoff : externalTrace core S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨hS,hC⟩
    exact hC (inside hS)
  simp [familyOf, realChordTrace, partTrace, hoff]

theorem familyOf_onePart (core chords : Finset E) (owner : E → P) (S : Finset E)
    (hc : (realChordTrace core chords S).card = 0)
    (hp : (partTrace core chords owner S).card = 1) :
    familyOf core chords owner S = some .onePart := by simp [familyOf, hc, hp]

theorem familyOf_twoPart (core chords : Finset E) (owner : E → P) (S : Finset E)
    (hc : (realChordTrace core chords S).card = 0)
    (hp : (partTrace core chords owner S).card = 2) :
    familyOf core chords owner S = some .twoPart := by simp [familyOf, hc, hp]

theorem familyOf_crossedChord (core chords : Finset E) (owner : E → P) (S : Finset E)
    (hc : (realChordTrace core chords S).card = 1)
    (hp : (partTrace core chords owner S).card = 1) :
    familyOf core chords owner S = some .crossedChord := by simp [familyOf, hc, hp]

/-- Family reconstruction is a sufficient disjointness certificate even
before witnesses within the same family have been deduplicated. -/
theorem families_disjoint_of_trace (core chords : Finset E) (owner : E → P)
    (uses : Family → Finset (Finset E))
    (recover : ∀ f S, S ∈ uses f → familyOf core chords owner S = some f) :
    Pairwise (fun a b => Disjoint (uses a) (uses b)) := by
  intro a b hab
  exact Finset.disjoint_left.mpr (fun S ha hb =>
    hab (Option.some.inj ((recover a S ha).symm.trans (recover b S hb))))

/-- Recovering the actual exterior edge labels and then the variant ID
from the remaining old-edge trace makes the representatives injective.
For example retaining different old branches must be observable in the
edge set, not just asserted by the name of the construction. -/
theorem injective_of_trace_keys (core chords : Finset E) (owner : E → P)
    (tag : I → Family) (support exterior : I → Finset E) (variant : I → Variant)
    (decode : Finset E → Finset E → Option Variant)
    (unique : Function.Injective fun x => (tag x, exterior x, variant x))
    (recoverFamily : ∀ x, familyOf core chords owner (support x) = some (tag x))
    (recoverExterior : ∀ x, externalTrace core (support x) = exterior x)
    (recoverVariant : ∀ x,
      decode (externalTrace core (support x)) (support x ∩ core) = some (variant x)) :
    Function.Injective support := by
  intro x y heq
  have hf : tag x = tag y := Option.some.inj ((recoverFamily x).symm.trans
    ((congrArg (familyOf core chords owner) heq).trans (recoverFamily y)))
  have hE : exterior x = exterior y := (recoverExterior x).symm.trans
    ((congrArg (externalTrace core) heq).trans (recoverExterior y))
  have hv : variant x = variant y := Option.some.inj ((recoverVariant x).symm.trans
    ((congrArg (fun S => decode (externalTrace core S) (S ∩ core)) heq).trans
      (recoverVariant y)))
  apply unique
  change (tag x, exterior x, variant x) = (tag y, exterior y, variant y)
  rw [hf,hE,hv]

end TraceKeys

section Events

variable {G : Graph V E} {F : Finset E}

def certificateCharge (C : WeightedCrossing.Certificate F) (w : E → ℕ)
    (tag : Fin C.events.length → Family) : Family → ℕ :=
  subtotal tag (fun x => w (C.events.get x).1 * w (C.events.get x).2)

theorem certificateCharge_sum (C : WeightedCrossing.Certificate F) (w : E → ℕ)
    (tag : Fin C.events.length → Family) :
    ∑ f, certificateCharge C w tag f = C.cost w := by
  rw [certificateCharge, subtotal_sum, WeightedCrossing.Certificate.cost,
    ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- A repeated pair in the point ledger is charged once per occurrence,
not once per distinct unordered pair. -/
theorem certificate_cost_le_of_disjoint_families [Fintype E]
    (C : WeightedCrossing.Certificate F) (w : E → ℕ)
    (tag : Fin C.events.length → Family)
    (uses : Family → Finset (Finset E))
    (valid : ∀ f S, S ∈ uses f → S ⊆ F ∧ IsKuratowski G S)
    (disjoint : Pairwise (fun a b => Disjoint (uses a) (uses b)))
    (perFamily : ∀ f, certificateCharge C w tag f ≤ ∑ S ∈ uses f, edgeMass w S) :
    C.cost w ≤ weightedCount G w F :=
  aggregate_disjoint w _ (certificateCharge C w tag) uses valid disjoint perFamily
    (certificateCharge_sum C w tag).ge

def drawingCharge (D : PL.Drawing G F) (w : E → ℕ)
    (tag : Fin D.crossings → Family) : Family → ℕ :=
  subtotal tag (fun x => w (D.event x).first.val * w (D.event x).second.val)

theorem drawingCharge_sum (D : PL.Drawing G F) (w : E → ℕ)
    (tag : Fin D.crossings → Family) :
    ∑ f, drawingCharge D w tag f = D.certificate.cost w := by
  rw [drawingCharge, subtotal_sum, WeightedCrossing.Certificate.cost, PL.Drawing.certificate]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]

theorem drawing_cost_le_of_trace_families [Fintype E]
    {P : Type p} [DecidableEq E] [DecidableEq P]
    (D : PL.Drawing G F) (w : E → ℕ) (eventTag : Fin D.crossings → Family)
    (core chords : Finset E) (owner : E → P)
    (uses : Family → Finset (Finset E))
    (valid : ∀ f S, S ∈ uses f → S ⊆ F ∧ IsKuratowski G S)
    (recover : ∀ f S, S ∈ uses f → familyOf core chords owner S = some f)
    (perFamily : ∀ f, drawingCharge D w eventTag f ≤ ∑ S ∈ uses f, edgeMass w S) :
    D.certificate.cost w ≤ weightedCount G w F :=
  aggregate_disjoint w _ (drawingCharge D w eventTag) uses valid
    (families_disjoint_of_trace core chords owner uses recover)
    perFamily (drawingCharge_sum D w eventTag).ge

/-- Concrete drawing interface. The input must already be an actual PL
drawing; the theorem combines witness families, not the geometry. -/
theorem drawing_cost_le_of_trace_keys [Fintype E] [Fintype I]
    {P : Type p} {Variant : Type d} [DecidableEq E] [DecidableEq P]
    (D : PL.Drawing G F) (w : E → ℕ) (eventTag : Fin D.crossings → Family)
    (core chords : Finset E) (owner : E → P)
    (tag : I → Family) (support exterior : I → Finset E) (variant : I → Variant)
    (decode : Finset E → Finset E → Option Variant)
    (unique : Function.Injective fun x => (tag x, exterior x, variant x))
    (recoverFamily : ∀ x, familyOf core chords owner (support x) = some (tag x))
    (recoverExterior : ∀ x, externalTrace core (support x) = exterior x)
    (recoverVariant : ∀ x,
      decode (externalTrace core (support x)) (support x ∩ core) = some (variant x))
    (valid : ∀ x, support x ⊆ F ∧ IsKuratowski G (support x))
    (perFamily : ∀ f, drawingCharge D w eventTag f ≤
      subtotal tag (fun x => edgeMass w (support x)) f) :
    D.certificate.cost w ≤ weightedCount G w F :=
  aggregate_injective w _ (drawingCharge D w eventTag) tag support
    (injective_of_trace_keys core chords owner tag support exterior variant decode
      unique recoverFamily recoverExterior recoverVariant)
    valid perFamily (drawingCharge_sum D w eventTag).ge

end Events
end Kuratowski.WeightedLedger
