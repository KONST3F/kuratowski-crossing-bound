import Kuratowski.SupportInduction
import Kuratowski.SupportDrawing

/-! Promotion from the nonempty block to the actual PL statement.
The final conditional theorem lists only the drawing constructions;
every decomposition and Kuratowski-mass comparison is derived here. -/
namespace Kuratowski.SupportCuts
open Classical PL CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false

def EmptyCurves {V E : Type} [Fintype V] (G : Graph V E) : CurveSystem G ∅ where
  place := ⟨inactivePlace 0, inactive_injective 0⟩
  arc := fun e => (Finset.notMem_empty _ e.property).elim
  begin_at := fun e => (Finset.notMem_empty _ e.property).elim
  end_at := fun e => (Finset.notMem_empty _ e.property).elim
  avoid_vertices := fun e => (Finset.notMem_empty _ e.property).elim

def emptyDrawing {V E : Type} [Fintype V] (G : Graph V E) : Drawing G ∅ where
  curves := EmptyCurves G
  all_meetings_proper := fun e => (Finset.notMem_empty _ e.property).elim
  no_triple := fun e => (Finset.notMem_empty _ e.property).elim
  crossings := 0
  event := Fin.elim0
  no_duplicates := fun {i} => Fin.elim0 i
  all_recorded := fun e => (Finset.notMem_empty _ e.property).elim

theorem cost_zero {V E : Type} {G : Graph V E} {F : Finset E} {D : Drawing G F}
    (hd : D.crossings = 0) (w : E→ℕ) : D.certificate.cost w = 0 := by
  have he : D.certificate.events = [] :=
    List.eq_nil_of_length_eq_zero (by rw [Drawing.certificate,List.length_ofFn,hd])
  rw [WeightedCrossing.Certificate.cost,he]
  rfl

def ThinSurgery : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ A B : Finset E, Disjoint A B → Thin G A B →
    ∀ w : E→ℕ, (∀ e∈A∪B,1≤w e) → ∀ (D₁ : Drawing G A) (D₂ : Drawing G B),
      HasAtMost G (A∪B) w (D₁.certificate.cost w + D₂.certificate.cost w)

def Decode (P : Device) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {F : Finset E},
    G.Loopless → F.Nonempty → NoThin G F → ∀ w : E→ℕ, (∀ e∈F,1≤w e) →
    ∀ {k : ℕ}, P G F w k → HasAtMost G F w k

/-- Neither the decomposition nor positivity of any new weight is a premise. -/
theorem device_transfer {P : Device} (mono : Increases P) (base : Generate P)
    (expand : Expand P) (splice : Splice P) (dec : Decode P) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    WeightedBound G F := by
  suffices H : ∀ n : ℕ, ∀ S : Finset E, S.card = n → WeightedBound G S from H _ F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard w hw
    by_cases hn : S.Nonempty
    · by_cases h : NoThin G S
      · exact dec hG hn h w hw (block_induction (P:=@P) mono base expand splice hG hn h w hw)
      unfold NoThin at h
      push Not at h
      obtain ⟨A,B,hu,hd,ha,hb,ht⟩ := h
      subst S
      rw [Finset.card_union_of_disjoint hd] at hcard
      have pa := Finset.card_pos.mpr ha
      have pb := Finset.card_pos.mpr hb
      obtain ⟨D₁,h₁⟩ := ih A.card (by omega) A rfl w (fun e he => hw e (Finset.mem_union_left _ he))
      obtain ⟨D₂,h₂⟩ := ih B.card (by omega) B rfl w (fun e he => hw e (Finset.mem_union_right _ he))
      obtain ⟨D,hD⟩ := sew hG A B hd ht w hw D₁ D₂
      exact ⟨D,hD.trans ((Nat.add_le_add h₁ h₂).trans (disjoint_mass G hd w))⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨emptyDrawing G,(cost_zero (D:=emptyDrawing G) rfl w).trans_le (Nat.zero_le _)⟩

def ParallelSurgery : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ {F : Finset E} {a b : E}, a∈F → b∈F → a≠b → G.Parallel a b →
    ∀ w : E→ℕ, (∀ e∈F,1≤w e) → ∀ D : Drawing G (F.erase b),
      HasAtMost G F w (D.certificate.cost (Bundles.weight (redirect a b) F w))

def PoleSurgery : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}, G.Loopless →
    ∀ (Z : TwoPole G) (w : E→ℕ), (∀ e∈Z.left ∪ Z.right,1≤w e) →
    ∀ {p q : ℕ}, 1≤p → 1≤q →
    starWeight G Z.left w Z.s ≤ p → starWeight G Z.left w Z.t ≤ p →
    starWeight G Z.right w Z.s ≤ q → starWeight G Z.right w Z.t ≤ q →
    ∀ (D₁ : Drawing (G.addVirtual Z.s Z.t) (augmented Z.left))
      (D₂ : Drawing (G.addVirtual Z.s Z.t) (augmented Z.right)),
    HasAtMost G (Z.left ∪ Z.right) w
      (D₁.certificate.cost (augmentedWeight w q) + D₂.certificate.cost (augmentedWeight w p))

def SimpleThree : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.IsSimple →
    ConnectedAfterTwo G Finset.univ → WeightedBound G Finset.univ

theorem pl_increases : Increases HasAtMost := by
  rintro V E _ _ G F w a b ⟨D,hD⟩ hab
  exact ⟨D,hD.trans hab⟩

theorem pl_transfer (base : SimpleThree) (parallel : ParallelSurgery)
    (pole : PoleSurgery) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    WeightedBound G F := by
  refine device_transfer (P:=@HasAtMost) pl_increases ?_ ?_ ?_ ?_ sew G hG F
  · intro V E _ _ G F hG _ _ hs hc
    exact native_bound G F (base _ (native_simple hG hs) (native_connected hc))
  · rintro V E _ _ G hG F _ a b ha hb hn hp w hw k ⟨D,hD⟩
    exact pl_increases (parallel hG ha hb hn hp w hw D) hD
  · rintro V E _ _ G hG Z w _ hw _ _ _ _ p q hp hq hps hpt hqs hqt k₁ k₂ ⟨D₁,h₁⟩ ⟨D₂,h₂⟩
    exact pl_increases (pole hG Z w hw hp hq hps hpt hqs hqt D₁ D₂) (Nat.add_le_add h₁ h₂)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ H; exact H

def SimpleZero : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.IsSimple →
    ConnectedAfterTwo G Finset.univ → (∀ S, ¬IsKuratowski G S) →
    ∃ D : Drawing G Finset.univ, D.crossings = 0

def SimpleMarked : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.IsSimple →
    ConnectedAfterTwo G Finset.univ → ∀ k : Kind, Subdivision k.graph G →
    ∃ D : Drawing G Finset.univ, ∀ w : E→ℕ, (∀ e,1≤w e) →
      D.certificate.cost w ≤ weightedCount G w Finset.univ

theorem simple_three (zero : SimpleZero) (marked : SimpleMarked) : SimpleThree := by
  intro V E _ _ G hs hc w hw
  by_cases hn : ∀ S, ¬IsKuratowski G S
  · obtain ⟨D,hD⟩ := zero G hs hc hn
    exact ⟨D,(cost_zero hD w).trans_le (Nat.zero_le _)⟩
  push Not at hn
  obtain ⟨_,k,X,_⟩ := hn
  obtain ⟨D,hD⟩ := marked G hs hc k X
  exact ⟨D,hD w (fun e => hw e (Finset.mem_univ _))⟩

theorem marked_zero_transfer (zero : SimpleZero) (marked : SimpleMarked)
    (parallel : ParallelSurgery) (pole : PoleSurgery) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    WeightedBound G F :=
  pl_transfer (simple_three zero marked) parallel pole sew G hG F

theorem unit_transfer (zero : SimpleZero) (marked : SimpleMarked)
    (parallel : ParallelSurgery) (pole : PoleSurgery) (sew : ThinSurgery)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) :
    ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card := by
  obtain ⟨D,hD⟩ := marked_zero_transfer zero marked parallel pole sew G hG Finset.univ
    (fun _ => 1) (fun _ _ => le_rfl)
  exact ⟨D,by rwa [Drawing.cost_one,weightedCount_one] at hD⟩

#print axioms device_transfer
#print axioms pl_transfer
#print axioms marked_zero_transfer
#print axioms unit_transfer
end
end Kuratowski.SupportCuts
