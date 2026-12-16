import WitnessAgree

/-! When both auxiliary paths run along one carrier, a strictly nested
pair is the only shape omitted. The marks are ordered before the branch
nodes globally, so the two branch ends are treated separately here. -/
namespace Kuratowski.OnePart.Pass
open CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {k : Kind}

def StraightCheck (e : k.Edge) : Prop :=
  let m : Site k := .inr e
  let u : Site k := .inl (k.graph.ends e).1
  let v : Site k := .inl (k.graph.ends e).2
  eligible m m m m inc = true ∧ eligible m m m m mid = true ∧
  eligible m u m m inc = true ∧ eligible m m m v inc = true ∧
  eligible m m m u mid = true ∧ eligible m m m v mid = true ∧
  eligible m u m v inc = true ∧ eligible m v m u inc = true
theorem straight_checks (e : k.Edge) : StraightCheck e := by
  cases k <;> fin_cases e <;> unfold StraightCheck <;> decide +kernel

/-- b and d are the far ends of the first and second link. The
variables bc and bd refer to the order of the four physical labels
a,b,c,d, with a<c and both sources marked. -/
def Straight (e : k.Edge) (b d : Site k) (bc bd : Prop) : Prop :=
  match b,d with
  | .inr _,.inr _ => bd
  | .inl x,.inr _ => x ≠ (k.graph.ends e).2
  | .inr _,.inl y => y ≠ (k.graph.ends e).1 ∨ ¬bc
  | .inl _,.inl _ => True

variable {V E : Type} [LinearOrder V] {G : Graph V E} {X : Subdivision k.graph G}
    {a b c d : On X}

omit [LinearOrder V] in
theorem distinct_node (h : b.val ≠ d.val) :
    notSameNode (site X b) (site X d) := by
  have hb := lives X b
  have hd := lives X d
  cases h₁ : site X b <;> cases h₂ : site X d <;> simp only [notSameNode]
  · rw [h₁] at hb
    rw [h₂] at hd
    intro he
    cases he
    exact h (Eq.trans (Eq.symm hb) hd)

theorem Forward.straight (h : Forward X a b c d) {e : k.Edge}
    (ord : Arrange.Ordered X)
    (ha : site X a = .inr e) (hc : site X c = .inr e)
    (hb : localAt e (site X b)) (hd : localAt e (site X d))
    (ok : Straight e (site X b) (site X d) (b.val < c.val) (b.val < d.val)) :
    Match X a b c d := by
  obtain ⟨mm,mm',um,mv,mu',mv',uv,vu⟩ := straight_checks e
  have hb' := lives X b
  have hd' := lives X d
  have ne := distinct_node (X:=X) (b:=b) (d:=d) h.bd
  unfold Match
  rw [ha,hc]
  cases h₁ : site X b with
  | inl x =>
    rw [h₁] at hb ok ne
    change (k.graph.ends e).1=x ∨ (k.graph.ends e).2=x at hb
    have bc : site X b = site X c → b.val < c.val := by simp [h₁,hc]
    cases h₂ : site X d with
    | inl y =>
      rw [h₂] at hd ne
      change (k.graph.ends e).1=y ∨ (k.graph.ends e).2=y at hd
      change x ≠ y at ne
      have bd : site X b = site X d → b.val < d.val := by simp [h₁,h₂,ne]
      refine ⟨inc,?_,h.agree_inc bc bd⟩
      rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
      · exact (ne rfl).elim
      · exact uv
      · exact vu
      · exact (ne rfl).elim
    | inr j =>
      rw [h₂] at hd ok
      change e=j at hd
      subst j
      change x ≠ (k.graph.ends e).2 at ok
      rw [← hb.resolve_right (Ne.symm ok)]
      exact ⟨inc,um,h.agree_inc bc (by simp [h₁,h₂])⟩
  | inr i =>
    rw [h₁] at hb ok hb'
    change e=i at hb
    subst i
    cases h₂ : site X d with
    | inl y =>
      rw [h₂] at hd ok hd'
      change (k.graph.ends e).1=y ∨ (k.graph.ends e).2=y at hd
      change y ≠ (k.graph.ends e).1 ∨ ¬b.val < c.val at ok
      have bd : b.val < d.val := ord.mark_first ⟨e,hb'⟩ ⟨y,hd'⟩
      rcases lt_or_gt_of_ne h.bc with bc|cb
      · rw [← hd.resolve_left (Ne.symm (ok.resolve_right (not_not.mpr bc)))]
        exact ⟨inc,mv,h.agree_inc (fun _ => bc) (fun _ => bd)⟩
      · refine ⟨mid,?_,h.agree_mid cb bd⟩
        rcases hd with rfl|rfl
        · exact mu'
        · exact mv'
    | inr j =>
      rw [h₂] at hd ok
      change e=j at hd
      subst j
      change b.val < d.val at ok
      rcases lt_or_gt_of_ne h.bc with bc|cb
      · exact ⟨inc,mm,h.agree_inc (fun _ => bc) (fun _ => ok)⟩
      · exact ⟨mid,mm',h.agree_mid cb ok⟩
end
end Kuratowski.OnePart.Pass
