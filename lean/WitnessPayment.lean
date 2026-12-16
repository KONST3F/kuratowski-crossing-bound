import WitnessRealize
import Kuratowski.TwoPartLedger

/-! Payment of two-part charges on literal edge sets. A packet may choose a
different old labelling, cutting, or template for each pair of keys; it cannot
change the physical core. The decoder uses exactly the two exterior zones
and the actual old mask. No subdivision, injectivity, tariff or family tag of
the outputs is a hypothesis.
-/
namespace Kuratowski.FiniteWitness
open WeightedLedger TwoPartLedger
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v x y p
variable {V : Type u} {E : Type v} {G : Graph V E} {core : Finset E}
    {I : Type x} {J : Type y} {P : Type p} {n : ℕ}

structure Packet (G : Graph V E) (core : Finset E) (n : ℕ) where
  {K : Kind}
  {m l c t : ℕ}
  D : Subdivision K.graph G
  same : D.edges = core
  {C : Cut K m l}
  {F : Exterior K m c t}
  M : Marks D C
  A : Placement M F
  T : Menu C F n

namespace Packet

variable (R : Packet G core n)
def trace := R.A.trace
def output := R.A.results R.T

theorem kuratowski (i : Fin n) : IsKuratowski G (R.output i) :=
  R.A.results_kuratowski R.T i

theorem outside [de : DecidableEq E] (i : Fin n) : R.output i \ core = R.trace := by
  have he : de = Classical.typeDecidableEq E := Subsingleton.elim _ _
  subst de
  have h := R.A.results_trace R.T i
  rw [R.same] at h
  exact h

theorem unique [de : DecidableEq E] :
    Function.Injective (fun i => R.output i ∩ core) := by
  have he : de = Classical.typeDecidableEq E := Subsingleton.elim _ _
  subst de
  intro i j h
  by_contra hn
  apply R.A.results_distinguish R.T i j hn R.A
  rw [R.same]
  exact h

end Packet

/-- A path or tripod ledger on one physical zone. Only the *inputs* to
the construction have to be distinct. For instance, distinguishing the
chosen two (or three) legs is enough; no old mask is needed here. -/
structure Domain (core : Finset E) (I : Type x) where
  keys : Finset I
  zone : Finset E
  external : Disjoint zone core
  support : I → Finset E
  inside : ∀ i ∈ keys, support i ⊆ zone
  nonempty : ∀ i ∈ keys, (support i).Nonempty
  distinguish : Set.InjOn support ↑keys

structure Batch (G : Graph V E) (core : Finset E) (I : Type x) (J : Type y)
    (n : ℕ) [DecidableEq E] where
  left : Domain core I
  right : Domain core J
  apart : Disjoint left.zone right.zone
  take : ∀ i ∈ left.keys, ∀ j ∈ right.keys, Packet G core n
  trace : ∀ i hi j hj, (take i hi j hj).trace = left.support i ∪ right.support j

variable [DecidableEq E]

def readKey (f : I → Finset E) (K : Finset I) (s : Finset E) : Option I :=
  if h : ∃ i∈K, f i = s then some (Classical.choose h) else none

theorem readKey_self {f : I → Finset E} {K : Finset I} (h : Set.InjOn f ↑K)
    {i : I} (hi : i ∈ K) : readKey f K (f i) = some i := by
  have hw : ∃ j∈K, f j = f i := ⟨i,hi,rfl⟩
  rw [readKey,dite_eq_left hw]
  exact congrArg some (h (Classical.choose_spec hw).1 hi (Classical.choose_spec hw).2)

theorem readZone {S L R Z W : Finset E}
    (outside : S \ core = L ∪ R) (hL : L ⊆ Z) (hR : R ⊆ W)
    (he : Disjoint Z core) (hw : Disjoint Z W) : S ∩ Z = L := by
  ext e
  constructor
  · intro h
    obtain ⟨hs,hz⟩ := Finset.mem_inter.mp h
    have hu : e ∈ S \ core :=
      Finset.mem_sdiff.mpr ⟨hs,Finset.disjoint_left.mp he hz⟩
    rw [outside] at hu
    exact (Finset.mem_union.mp hu).resolve_right (fun hr => Finset.disjoint_left.mp hw hz (hR hr))
  · intro h
    have hu : e ∈ S \ core := by rw [outside]; exact Finset.mem_union_left _ h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1,hL h⟩

namespace Batch
variable (B : Batch G core I J n)

def outputs (i : I) (j : J) : Fin n → Finset E :=
  if hi : i ∈ B.left.keys then
    if hj : j ∈ B.right.keys then (B.take i hi j hj).output
    else fun _ => ∅
  else fun _ => ∅

theorem outputs_eq {i : I} {j : J} (hi : i ∈ B.left.keys) (hj : j ∈ B.right.keys) :
    B.outputs i j = (B.take i hi j hj).output := by
  rw [outputs,dite_eq_left hi,dite_eq_left hj]

theorem outside {i : I} {j : J} (hi : i ∈ B.left.keys) (hj : j ∈ B.right.keys) (k : Fin n) :
    B.outputs i j k \ core = B.left.support i ∪ B.right.support j := by
  rw [B.outputs_eq hi hj,Packet.outside,B.trace]

theorem left_exact {i : I} {j : J} (hi : i ∈ B.left.keys) (hj : j ∈ B.right.keys) (k : Fin n) :
    B.outputs i j k ∩ B.left.zone = B.left.support i :=
  readZone (B.outside hi hj k) (B.left.inside i hi) (B.right.inside j hj)
    B.left.external B.apart

theorem right_exact {i : I} {j : J} (hi : i ∈ B.left.keys) (hj : j ∈ B.right.keys) (k : Fin n) :
    B.outputs i j k ∩ B.right.zone = B.right.support j :=
  readZone ((B.outside hi hj k).trans (Finset.union_comm _ _))
    (B.right.inside j hj) (B.left.inside i hi) B.right.external B.apart.symm

def bank : ProductBank E I J where
  leftKeys := B.left.keys
  rightKeys := B.right.keys
  variants := n
  leftFootprint := B.left.zone
  rightFootprint := B.right.zone
  core := core
  disjoint := B.apart
  leftSupport := B.left.support
  rightSupport := B.right.support
  leftIn := B.left.inside
  rightIn := B.right.inside
  witness := B.outputs
  containsLeft := by
    intro i hi j hj k
    rw [← B.left_exact hi hj k]
    exact Finset.inter_subset_left
  containsRight := by
    intro i hi j hj k
    rw [← B.right_exact hi hj k]
    exact Finset.inter_subset_left
  decodeLeft := readKey B.left.support B.left.keys
  decodeRight := readKey B.right.support B.right.keys
  decodeVariant := fun i j => readKey (fun k => B.outputs i j k ∩ core) Finset.univ
  readLeft := by
    intro i hi j hj k
    rw [B.left_exact hi hj k]
    exact readKey_self B.left.distinguish hi
  readRight := by
    intro i hi j hj k
    rw [B.right_exact hi hj k]
    exact readKey_self B.right.distinguish hj
  readVariant := by
    intro i hi j hj k
    rw [B.outputs_eq hi hj]
    exact readKey_self (B.take i hi j hj).unique.injOn (Finset.mem_univ _)

theorem kuratowski (S : Finset E) (h : S ∈ B.bank.supports) : IsKuratowski G S := by
  obtain ⟨⟨i,j,k⟩,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
  have hj' := (Finset.mem_product.mp hj).1
  change IsKuratowski G (B.outputs i j k)
  rw [B.outputs_eq hi hj']
  exact (B.take i hi j hj').kuratowski k

theorem paid (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    n * bankMass w B.left.keys B.left.support * bankMass w B.right.keys B.right.support ≤
      ∑ S ∈ B.bank.supports, edgeMass w S :=
  B.bank.support_mass_ge w hw

variable [DecidableEq P]
theorem tags (owner : E → P) (a b : P) (hne : a ≠ b)
    (hL : ∀ e ∈ B.left.zone, owner e = a) (hR : ∀ e ∈ B.right.zone, owner e = b)
    (chords : Finset E) (freeL : Disjoint B.left.zone chords) (freeR : Disjoint B.right.zone chords)
    {i : I} {j : J} (hi : i ∈ B.left.keys) (hj : j ∈ B.right.keys) (k : Fin n) :
    realChordTrace core chords (B.outputs i j k) = ∅ ∧
    partTrace core chords owner (B.outputs i j k) = {a,b} ∧
    familyOf core chords owner (B.outputs i j k) = some .twoPart := by
  let S := B.outputs i j k
  have ho : externalTrace core S = B.left.support i ∪ B.right.support j := B.outside hi hj k
  have hf : Disjoint (externalTrace core S) chords := by
    rw [ho,Finset.disjoint_union_left]
    exact ⟨freeL.mono_left (B.left.inside i hi),freeR.mono_left (B.right.inside j hj)⟩
  have hc : realChordTrace core chords S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hf
  have hp : partTrace core chords owner S = {a,b} := by
    rw [partTrace,Finset.sdiff_eq_self_of_disjoint hf,ho]
    ext p
    rw [Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨e,he,rfl⟩
      rcases Finset.mem_union.mp he with hl | hr
      · exact .inl (hL _ (B.left.inside i hi hl))
      · exact .inr (hR _ (B.right.inside j hj hr))
    · rintro (rfl | rfl)
      · obtain ⟨e,he⟩ := B.left.nonempty i hi
        exact ⟨e,Finset.mem_union_left _ he,hL _ (B.left.inside i hi he)⟩
      · obtain ⟨e,he⟩ := B.right.nonempty j hj
        exact ⟨e,Finset.mem_union_right _ he,hR _ (B.right.inside j hj he)⟩
  exact ⟨hc,hp,familyOf_twoPart core chords owner S (by rw [hc]; rfl) (by simp [hp,hne])⟩

theorem supports_valid (owner : E → P) (a b : P) (hne : a ≠ b)
    (hL : ∀ e ∈ B.left.zone, owner e = a) (hR : ∀ e ∈ B.right.zone, owner e = b)
    (chords : Finset E) (freeL : Disjoint B.left.zone chords) (freeR : Disjoint B.right.zone chords)
    {E₀ : Finset E} (hcore : core ⊆ E₀) (hleft : B.left.zone ⊆ E₀) (hright : B.right.zone ⊆ E₀)
    (S : Finset E) (h : S ∈ B.bank.supports) :
    S ⊆ E₀ ∧ IsKuratowski G S ∧ partTrace core chords owner S = {a,b} ∧
      familyOf core chords owner S = some .twoPart := by
  have hk := B.kuratowski S h
  obtain ⟨⟨i,j,k⟩,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
  have hj' := (Finset.mem_product.mp hj).1
  refine ⟨?_,hk,(B.tags owner a b hne hL hR chords freeL freeR hi hj' k).2⟩
  intro e he
  by_cases hc : e ∈ core
  · exact hcore hc
  have ho : e ∈ B.outputs i j k \ core := Finset.mem_sdiff.mpr ⟨he,hc⟩
  rw [B.outside hi hj' k] at ho
  exact (Finset.mem_union.mp ho).elim (fun h => hleft (B.left.inside i hi h))
    (fun h => hright (B.right.inside j hj' h))

#print axioms bank
#print axioms kuratowski
#print axioms paid
#print axioms supports_valid
end Batch
end
end Kuratowski.FiniteWitness

