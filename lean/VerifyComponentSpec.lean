import VerifiedComponents

/-! Additional intermediate statements and sharp examples.
The unconditional drawing bounds are checked in VerifyGlobal. -/
namespace KuratowskiVerifierSpec

open Classical Kuratowski
open scoped BigOperators
noncomputable section

universe u v
variable {V : Type u} {E : Type v}

def occurrenceMass [Fintype E] (G : Graph V E) (F : Finset E) (w : E → ℕ) : ℕ :=
  ∑ S ∈ F.powerset.filter (fun S => IsKuratowski G S), ∏ e ∈ S, w e

def polePathMass (G : Graph V E) (F : Finset E) (w : E → ℕ) (s t : V) : ℕ :=
  ∑ S ∈ F.powerset.filter (fun S => ∃ P : Graph.Path G s t, P.edges = S), ∏ e ∈ S, w e

def addOneLabel (F : Finset E) : Finset (Option E) :=
  insert none (F.map ⟨some, Option.some_injective E⟩)

def labelledWeight (w : E → ℕ) (p : ℕ) : Option E → ℕ
  | none => p
  | some e => w e

private theorem occurrence_eq [Fintype E] (G : Graph V E) (F : Finset E) (w : E → ℕ) :
    occurrenceMass G F w = weightedCount G w F := by
  rfl

private theorem polePath_eq (G : Graph V E) (F : Finset E) (w : E → ℕ) (s t : V) :
    polePathMass G F w s t = pathMass G F w s t := by
  rfl

private theorem addLabel_eq (F : Finset E) : addOneLabel F = augmented F := by
  rfl

private theorem labelled_eq (w : E → ℕ) (p : ℕ) :
    labelledWeight w p = augmentedWeight w p := by
  funext e
  cases e <;> rfl

/-- Two-separation mass with actual edge-set products and an explicit
new label none, rather than an identification of parallel st edges. -/
theorem mass_on_labelled_sides [Fintype E] {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) :
    occurrenceMass (G.addVirtual Z.s Z.t) (addOneLabel Z.left)
      (labelledWeight w (polePathMass G Z.right w Z.s Z.t)) +
    occurrenceMass (G.addVirtual Z.s Z.t) (addOneLabel Z.right)
      (labelledWeight w (polePathMass G Z.left w Z.s Z.t)) ≤
    occurrenceMass G (Z.left ∪ Z.right) w := by
  simpa only [occurrence_eq,addLabel_eq,labelled_eq,polePath_eq] using Z.weighted_split w


/-- The factor on a temporary self event is included: no inequality
or assumption of different edge labels appears in this statement. -/
theorem event_cost_on_two_lists
    (w : E → ℕ) (p : Release.StarCharge.Side → ℕ)
    (stars : Release.StarCharge.Side → Release.StarCharge.Pole → List E)
    (bound : ∀ F v, ((stars F v).map w).sum ≤ p F)
    (oldA oldB : List (Release.StarCharge.OldEvent E)) (after : List (E × E))
    (cleanup : after.Sublist ((oldA ++ oldB).flatMap (Release.StarCharge.emit w stars))) :
    (after.map (fun x => w x.1 * w x.2)).sum ≤
      (oldA.map (Release.StarCharge.oldPrice w p)).sum +
      (oldB.map (Release.StarCharge.oldPrice w p)).sum := by
  exact Release.StarCharge.gluing_budget w p stars bound oldA oldB after cleanup

theorem loop_support_is_excluded {G : Graph V E} {S : Finset E} (hS : IsKuratowski G S)
    {e : E} (he : e ∈ S) : (G.ends e).1 ≠ (G.ends e).2 :=
  isKuratowski_edge_not_loop hS he

/-- The finite Euler equality for a one-vertex ribbon system excludes
alternating paired darts, in either orientation and any cyclic starting slot.
This statement does not assert a drawing with such a rotation exists. -/
theorem rotation_forbids_alternating_pairs {D : Type} [DecidableEq D]
    (word : List D) (pairs : List (D × D)) (faces : List (List D))
    (hword : word.Nodup) (hpair : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (hin : ∀ p ∈ pairs, p.1 ∈ word ∧ p.2 ∈ word ∧ p.1 ≠ p.2)
    (hfaces : faces.flatten.Nodup) (hfaces_ne : ∀ face ∈ faces, face ≠ [])
    (harcs : (Rotation.weave pairs (Rotation.cycleArcs word)).Perm (Rotation.faceArcs faces))
    (heuler : faces.length = pairs.length + 1)
    (a b c d : D) (A B C D' left right : List D)
    (hcut : word = left ++ right)
    (hpattern : right ++ left = a :: (A ++ b :: (B ++ c :: (C ++ d :: D'))))
    (hac : (a,c) ∈ pairs ∨ (c,a) ∈ pairs) (hbd : (b,d) ∈ pairs ∨ (d,b) ∈ pairs) :
    False := by
  exact Rotation.euler₂_noInterleaving word pairs faces hword hpair hin hfaces hfaces_ne harcs heuler
    ⟨a,b,c,d,A,B,C,D',left,right,hcut,hpattern,hac,hbd⟩

/-- An independent explicit strict-order reading of the concrete PL chord
criterion. The two segments are parametrized real line segments. -/
theorem convex_room_crossing_criterion {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (hbd : b ≠ d) :
    let A := PL.parabolaArc a b (ne_of_lt hab)
    let B := PL.parabolaArc c d (ne_of_lt hcd)
    (∃ point, A.onOpenSegment A.firstPiece point ∧ B.onOpenSegment B.firstPiece point ∧
        PL.det (A.direction A.firstPiece) (B.direction B.firstPiece) ≠ 0) ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) :=
  PL.parabola_arcs_proper_cross_iff hab hcd hac hbd

/-- A concrete one-crossing drawing of K5 with the exact labelled
occurrence-mass upper bound. This is a fixed core, not the general theorem. -/
theorem k5_one_crossing_budget (w : Kind.K5.Edge → ℕ) (hw : ∀ e, 1 ≤ w e) :
    ∃ D : PL.Drawing Kind.K5.graph (Finset.univ : Finset Kind.K5.Edge),
      D.crossings = 1 ∧ D.certificate.cost w ≤ occurrenceMass Kind.K5.graph Finset.univ w := by
  refine ⟨PL.BaseK5.drawing, PL.BaseK5.crossing_count, ?_⟩
  calc
    _ ≤ weightedCount Kind.K5.graph w Finset.univ :=
      PL.one_crossing_occurrence_budget PL.BaseK5.drawing
        (le_of_eq PL.BaseK5.crossing_count) (prototype_occurs .K5) w (fun e _ => hw e)
    _ = _ := (occurrence_eq Kind.K5.graph Finset.univ w).symm

/-- The sum runs over the supplied allowable pair labels exactly once.
A nontrivial cut must be crossed by an actual pair joining its sides.
Two terminals are necessary: a heavy singleton has no pair charge. -/
theorem connected_declared_pair_savings {T J : Type} [DecidableEq T] [DecidableEq J]
    (term : Finset T) (allowed : Finset J) (ends : J → T × T)
    (connected : ∀ C ⊆ term, C.Nonempty → C ≠ term →
      ∃ e ∈ allowed, ∃ i ∈ C, ∃ j ∈ term, j ∉ C ∧
        (ends e = (i,j) ∨ ends e = (j,i)))
    (two : 2 ≤ term.card) (mass : T → ℕ) (positive : ∀ i ∈ term, 1 ≤ mass i) :
    (∑ i ∈ term, mass i) - 1 ≤ ∑ e ∈ allowed, mass (ends e).1 * mass (ends e).2 :=
  TwoPartLedger.connected_pair_mass ⟨ends⟩ term allowed connected two mass positive

/-- Same finite support ledger for every tariff: an integer-uniform bound
implies its real counterpart by coefficient comparison, not normalization. -/
theorem integer_to_real_fixed_support {I J : Type} [DecidableEq E]
    (F : Finset E) (A : Finset I) (X : I → Finset E) (D : Finset J) (Y : J → Finset E)
    (hX : ∀ i ∈ A, X i ⊆ F) (hY : ∀ i ∈ D, Y i ⊆ F)
    (h : ∀ w : E → ℕ, (∀ e, 1 ≤ w e) → Coefficient.score A X w ≤ Coefficient.score D Y w) :
    ∀ w : E → ℝ, (∀ e, 1 ≤ w e) → Coefficient.score A X w ≤ Coefficient.score D Y w := by
  apply (Coefficient.score_real_iff F A X D Y hX hY).mpr
  apply (Coefficient.score_nat_shift_iff F A X D Y hX hY).mp
  intro x
  exact h (fun e => x e+1) (fun e => Nat.succ_le_succ (Nat.zero_le (x e)))

section ExplicitC3
open LabelContraction BinaryCycles

universe a b c d
variable {U : Type a} {Labels : Type b} {Inside : Type c} {Feet : Type d}
variable [LinearOrder Labels] [Fintype U] [Fintype Labels] [Fintype Inside] [Fintype Feet]

/-- Independently restated C3: explicit path indicator squares span exactly
the symmetric matrices with vanishing contracted boundary in each column
and no off-diagonal entry between distinct feet of one label. -/
theorem literal_c3 (D : Frame U Labels Inside Feet)
    (simple : (full D).IsSimple) (connected3 : FullConnection D)
    (insideConnected : ∀ a b : U, a ≠ b → Nonempty (D.inside.Path a b))
    (root : U) (three : 3 ≤ Fintype.card Labels)
    (A : (Inside ⊕ Feet) → (Inside ⊕ Feet) → F₂) :
    A ∈ Submodule.span F₂
      {M : (Inside ⊕ Feet) → (Inside ⊕ Feet) → F₂ |
        ∃ (c d : Labels) (Q : (full D).Path (.inr c) (.inr d))
          (S : Finset (Inside ⊕ Feet)),
          (∀ x, Q.Interior x → ∃ u : U, x = .inl u) ∧
          Q.edges = S.map (expandMerged (C:=Labels)) ∧
          M = (fun x y => indicator S x * indicator S y)} ↔
      (∀ x y, A x y = A y x) ∧
      (∀ y, boundary (merged D) (fun x => A x y) = 0) ∧
      (∀ f g : Feet, f ≠ g → (D.foot f).2 = (D.foot g).2 → A (.inr f) (.inr g) = 0) := by
  have generators :
      {M : (Inside ⊕ Feet) → (Inside ⊕ Feet) → F₂ |
        ∃ (c d : Labels) (Q : (full D).Path (.inr c) (.inr d))
          (S : Finset (Inside ⊕ Feet)),
          (∀ x, Q.Interior x → ∃ u : U, x = .inl u) ∧
          Q.edges = S.map (expandMerged (C:=Labels)) ∧
          M = (fun x y => indicator S x * indicator S y)} =
        PortCoordinates.square '' CleanTrace D := by
    ext M
    constructor
    · rintro ⟨a,b,Q,S,hQ,hS,rfl⟩
      exact ⟨indicator S,⟨a,b,Q,S,hQ,hS,rfl⟩,rfl⟩
    · rintro ⟨z,⟨a,b,Q,S,hQ,hS,rfl⟩,rfl⟩
      exact ⟨a,b,Q,S,hQ,hS,rfl⟩
  rw [generators]
  change A ∈ C3Gram D ↔ _
  rw [c3_full D simple connected3 insideConnected root three]
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun f g hfg hlabel => h.2.2 _ _ ⟨f,g,rfl,rfl,hfg,hlabel⟩⟩
  · rintro ⟨hSym,hBound,hLabel⟩
    refine ⟨hSym,hBound,?_⟩
    rintro _ _ ⟨f,g,rfl,rfl,hfg,hlabel⟩
    exact hLabel f g hfg hlabel

end ExplicitC3

/-! The two-sum check concerns connected sides with already certified augmented
books, not the existence of those books from arbitrary planar drawings. -/
theorem connected_real_two_sum_zero
    {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    (G : Graph (Bool ⊕ A) E) (H : Graph (Bool ⊕ B) F)
    (L : Rotation.TwoSum.Side G) (R : Rotation.TwoSum.Side H)
    (hG : G.Loopless) (hH : H.Loopless)
    (hL : ∀ a b, Relation.EqvGen (fun x y => ∃ e, G.Joins e x y) a b)
    (hR : ∀ a b, Relation.EqvGen (fun x y => ∃ e, H.Joins e x y) a b) :
    ∃ P : PL.Drawing (Rotation.TwoSum.graph G H) Finset.univ, P.crossings = 0 :=
  Rotation.TwoSum.drawing_from_sides L R hG hH hL hR

theorem contraction_retains_native_obstruction {V : Type u} {E : Type v}
    [LinearOrder V] (G : Graph V E) {u v : V} (hne : u ≠ v) {e : E}
    (he : G.Joins e u v)
    (h : ∃ S : Finset (SimpleContraction.Edge G hne),
      IsKuratowski (SimpleContraction.graph G hne) S) :
    ∃ T : Finset E, IsKuratowski G T := by
  obtain ⟨S, hS⟩ := h
  exact SimpleContraction.lift_kuratowski_set G hne he hS

theorem sharp_disjoint_cliques (k : ℕ) :
    (kuratowskiSets (PL.Sharp.copies k) Finset.univ).card = k ∧
    (∃ D : PL.Drawing (PL.Sharp.copies k) Finset.univ, D.crossings = k) ∧
    (∀ D : PL.Drawing (PL.Sharp.copies k) Finset.univ, k ≤ D.crossings) :=
  PL.Sharp.sharp_example k

theorem restore_every_loop {V E : Type} [Fintype V] (G : Graph V E) (F : Finset E)
    (D : PL.Drawing G (F.filter fun e => (G.ends e).1 ≠ (G.ends e).2)) :
    ∃ R : PL.Drawing G F, R.certificate.events = D.certificate.events :=
  PL.Loop.restore G F D

theorem simple_zero {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (hG : G.IsSimple) (hc : CoreBridges.ConnectedAfterTwo G Finset.univ)
    (hNo : ∀ S, ¬IsKuratowski G S) :
    ∃ D : PL.Drawing G Finset.univ, D.crossings = 0 :=
  Zero.simple_two_connected G hG hc hNo

end
end KuratowskiVerifierSpec
