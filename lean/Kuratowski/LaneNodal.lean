import Kuratowski.LaneForbidden
import Kuratowski.MixedGrant

/-! A nodal piece cannot meet a mixed same-carrier mark interval.
If the mixed goal is instead the nodal source, the prescribed gap
also forbids an arrival from the very carrier being followed. -/
namespace Kuratowski.OnePart.Plan.Address
open Classical CoreBridges Arrange RouteCatalogue Lanes CorridorOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}

omit [DecidableEq α] in
theorem endpoint (A : P.Address α) {r : ℕ} {t : P.Thread} {b : Bool}
    (ht : r ∈ P.route t) (hn : neighbour (P.route t) r b = none) :
    A.tag (.inl (t,b)) ∈ A.words r := A.fixed t r b ht hn

namespace Sketch
variable (H : A.Sketch U)
include H

theorem no_local {st : P.Lanes} (hg : A.Good st)
    {t u : P.Thread} {i : k.Edge} {a b : k.Vertex}
    (ht : P.fromSite t = .inr i) (ht' : P.toSite t = .inr i)
    (hu : P.fromSite u = .inl a) (hu' : P.toSite u = .inl b) :
    ∀ r, ¬ A.Alt st r t u := by
  intro r hr
  have ne : t ≠ u := by rintro rfl; rw [ht] at hu; contradiction
  have tie : A.Respects t u (fun _ _ => false) := by
    intro x e f _ _ _ _ h
    unfold fromSite at ht hu
    unfold toSite at ht' hu'
    cases e <;> cases f <;> simp [stump,ht,ht',hu,hu'] at h
  have vv := P.valid u
  rw [hu,hu'] at vv
  have h := (H.predict hg ne true tie).mp ⟨r,hr⟩
  rw [ht,ht',hu,hu',P.M.isolated i a b vv] at h
  contradiction

theorem tied_gap (hgap : U.Gaps)
    {t : P.Thread} {C : P.Com} (l : P.Out C) {i : k.Edge} {a : k.Vertex}
    (ht : P.fromSite t = .inr i) (ht' : P.toSite t = .inl a)
    (hu : site P.D (P.a C).label = .inl a) (hsite : P.target t = (P.a C).label)
    (hi : k.graph.Incident i a) (hne : P.toSite t ≠ P.toSite (.inl ⟨C,l⟩))
    (hcorner : P.M.finish (.inr i) (.inl a) = P.M.start (.inl a) → P.M.gapDemand i a ≠ none) :
    A.Respects t (.inl ⟨C,l⟩) (fun _ _ => (P.M.gapDemand i a).getD false) := by
  let u : P.Thread := .inl ⟨C,l⟩
  intro r e f htroom huroom et eu he
  have hf : P.fromSite u = .inl a := hu
  have hz : P.fromSite t ≠ P.toSite u := by
    intro eq
    have h := P.valid u
    rw [hf,← eq,ht] at h
    have ban (M : Mode k) : ¬ M.valid (.inl a) (.inr i) := by
      cases M <;> simp [Mode.valid]
    exact ban _ h
  cases e <;> cases f
  · have eq : P.fromSite t = P.fromSite u := he
    rw [ht,hf] at eq
    contradiction
  · exact (hz he).elim
  · have x := P.M.oriented _ _ (P.valid t) r htroom true et
    have y := P.M.oriented _ _ (P.valid u) r huroom false eu
    simp only [ht,ht',hf,ite_true,Bool.false_eq_true,ite_false] at x y
    have hg := hcorner (x.symm.trans y)
    have m₁ := A.endpoint htroom et
    have m₂ := A.endpoint huroom eu
    have eq : P.stump t true = P.stump u false := hsite
    cases e : P.M.gapDemand i a with
    | none => exact (hg e).elim
    | some z =>
      have ordered := hgap t C i a z ht ht' hu hi e
      cases z
      · have d : A.rank r (.inl (u,false)) < A.rank r (.inl (t,true)) :=
          H.mouth _ _ _ _ _ m₂ m₁ eq.symm ordered
        exact ⟨fun z => by contradiction,fun h => (not_lt_of_ge d.le h).elim⟩
      · exact ⟨fun _ => H.mouth _ _ _ _ _ m₁ m₂ eq ordered,fun _ => rfl⟩
  · exact (hne he).elim

theorem run (hgap : U.Gaps) {st : P.Lanes} (hg : A.Good st)
    {t : P.Thread} {C : P.Com} {l : P.Out C} {r : ℕ}
    (hn : ¬ mixed P.D F C) (h : A.Alt st r t (.inl ⟨C,l⟩))
    (hne : (P.target t).val ≠ l.val.val.label.val) : P.Run C t l := by
  refine ⟨hne,?_⟩
  rintro rfl
  let u : P.Thread := .inl ⟨C,l⟩
  constructor
  · obtain ⟨a,ha⟩ := nodal P.D F C hn (P.a C)
    obtain ⟨b,hb⟩ := nodal P.D F C hn l.val.val
    intro i hi h'
    exact H.no_local hg (u:=u) hi h' (site_branch _ _ ha) (site_branch _ _ hb) r h
  · intro hgoal i hi a b hab ha hb
    have ht : P.toSite t = .inl a := site_branch P.D _ (ha.trans hgoal.symm)
    have h₁ : P.fromSite u = .inl a := site_branch P.D _ ha
    have h₂ : P.toSite u = .inl b := site_branch P.D _ hb
    have h₃ : P.toSite t ≠ P.toSite u := by
      rw [ht,h₂]
      intro he; have eq := Sum.inl.inj he; subst b
      exact hne (hgoal.trans (ha.symm.trans hb))
    have valid := P.valid u
    rw [h₁,h₂] at valid
    obtain ⟨hf,hc⟩ := P.M.corner i a b hab valid
    have tie := H.tied_gap hgap l hi ht h₁ (Subtype.ext hgoal) hab.incident_left h₃ hc
    have ne : t ≠ u := by intro e; exact h₃ (congrArg P.toSite e)
    have he := (H.predict hg ne true tie).mp ⟨r,h⟩
    change (P.M.events (P.fromSite t) (P.toSite t) (P.fromSite u) (P.toSite u) true _).length % 2 = 1 at he
    rw [hi,ht,h₁,h₂,hf] at he
    contradiction

#print axioms run
end Sketch
end
end Kuratowski.OnePart.Plan.Address
