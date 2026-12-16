import Kuratowski.CommonContour
import Kuratowski.CommonFinite

/-! Reduction from geometric intervals to four possible rank patterns.
Only pairs of marks of the same carrier need to be compared. -/
namespace Kuratowski.OnePart.Pass.Common
open CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} [LinearOrder V]
    {X : Subdivision k.graph G} {t x v u : On X}
    {a b c d : ℕ}

def Scale (x y : On X) (a b : ℕ) : Prop :=
  site X x = site X y → compare a b=compare x.val y.val

theorem Scale.flip (h : Scale x u a b) : Scale u x b a := by
  intro e
  have g := h e.symm
  rcases lt_trichotomy a b with h|h|h
  · rw [compare_lt_iff_lt.mpr h] at g
    exact (compare_gt_iff_gt.mpr h).trans (compare_gt_iff_gt.mpr (compare_lt_iff_lt.mp g.symm)).symm
  · rw [h] at g ⊢
    rw [compare_eq_iff_eq.mp (g.symm.trans (compare_eq_iff_eq.mpr rfl))]
    exact (compare_eq_iff_eq.mpr rfl).trans (compare_eq_iff_eq.mpr rfl).symm
  · rw [compare_gt_iff_gt.mpr h] at g
    exact (compare_lt_iff_lt.mpr h).trans (compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp g.symm)).symm

theorem same (x : On X) (a : ℕ) : Scale x x a a :=
  fun _ => (compare_eq_iff_eq.mpr rfl).trans (compare_eq_iff_eq.mpr rfl).symm

theorem before (h : site X x=site X u → x.val < u.val) (i : a < b) : Scale x u a b :=
  fun e => (compare_lt_iff_lt.mpr i).trans (compare_lt_iff_lt.mpr (h e)).symm

theorem agree (h₁ : Scale t x a b) (h₂ : Scale t v a c)
    (h₃ : Scale t u a d) (h₄ : Scale x v b c) (h₅ : Scale x u b d)
    (h₆ : Scale v u c d) :
    Agree X (four t x v u) (cmp a b c d) := by
  intro i j e ha hb
  have h : Scale (four t x v u i) (four t x v u j)
      (four a b c d i) (four a b c d j) := by
    fin_cases i <;> fin_cases j
    · exact same t a
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₁.flip
    · exact same x b
    · exact h₄
    · exact h₅
    · exact h₂.flip
    · exact h₄.flip
    · exact same v c
    · exact h₆
    · exact h₃.flip
    · exact h₅.flip
    · exact h₆.flip
    · exact same u d
  exact h (ha.trans hb.symm)

omit [LinearOrder V] in
theorem not_same {X : Subdivision k.graph G} {x u : On X} (h : x≠u) :
    notSameNode (site X x) (site X u) := by
  have hx := lives X x
  have hu := lives X u
  cases h₁ : site X x with
  | inl a =>
    cases h₂ : site X u with
    | inl b =>
      rw [h₁] at hx; rw [h₂] at hu
      intro he
      subst b
      exact h (Subtype.ext (hx.symm.trans hu))
    | inr _ => trivial
  | inr _ => trivial

theorem band (h : NotSkipped X t x v u) (e : site X x=site X u) :
    site X v=site X x ∧ ((x.val≤v.val ∧ v.val≤u.val) ∨ (u.val≤v.val ∧ v.val≤x.val)) := by
  cases hx : site X x with
  | inr j => simpa [hx] using h.interval j hx (e.symm.trans hx)
  | inl i =>
    have g := not_same h.xu
    rw [← e,hx] at g
    exact (g rfl).elim

def Offer (X : Subdivision k.graph G) (a b c d : On X) :=
  ∃ q : Compare, eligible (site X a) (site X b) (site X c) (site X d) q = true ∧
    Agree X (four a b c d) q

theorem direct_offer (h : NotSkipped X t x v u) (tu : t.val < u.val)
    {e : k.Edge} (he : site X t=.inr e)
    (ok : Direct e (site X u) (site X v)) : Offer X t u t v := by
  have tv (g : site X t = site X v) := (h.early g).1
  by_cases hu : site X u=site X v ∧ u.val<v.val
  · have ne : site X v≠.inr e := by
      intro eq
      exact (lt_asymm hu.2) (h.front (he.trans (hu.1.trans eq).symm)).2
    exact ⟨directRev,by rw [he];exact ok.2 hu.1 ne,
      agree (before (fun _ => tu) (by decide)) (same _ _)
        (before tv (by decide)) (before (fun _ => tu) (by decide)).flip
        (before (fun _ => hu.2) (by decide)) (before tv (by decide))⟩
  have vu : site X v=site X u → v.val<u.val := by
    intro g
    exact lt_of_le_of_ne (le_of_not_gt (fun z => hu ⟨g.symm,z⟩))
      (fun z => h.vu (Subtype.ext z))
  exact ⟨direct,by rw [he];exact ok.1,
    agree (before (fun _ => tu) (by decide)) (same _ _)
      (before tv (by decide)) (before (fun _ => tu) (by decide)).flip
      (before vu (by decide)).flip (before tv (by decide))⟩

theorem alternatives (h : NotSkipped X t x v u) (tx : t.val<x.val) (tu : t.val<u.val)
    {e : k.Edge} (he : site X t=.inr e)
    (test : Test e (site X u) (site X v)) :
    Offer X t u t v ∨ Offer X x u t v ∨ special e (site X x) (site X u) (site X v) := by
  have ts (g : site X t=site X v) := (h.early g).1
  have us (g : site X u=.inr e) : site X v=.inr e :=
    (h.front (he.trans g.symm)).1.trans he
  have vs (g : site X v=.inr e) : site X x=.inr e :=
    (h.early (he.trans g.symm)).2.1.trans he
  rcases test (not_same h.vu.symm) us with ok|ok
  · exact .inl (direct_offer h tu he ok)
  right
  rcases ok (site X x) (not_same h.xu) vs (fun z => (band h z).1) with sp|p
  · exact .inr sp
  left
  have pre (g : site X v=site X u) (gt : u.val<v.val) : site X v≠.inr e := by
    intro z
    exact lt_asymm gt (h.front (he.trans (g.symm.trans z).symm)).2
  by_cases xv : x=v
  · subst x
    have q := p.2 rfl
    by_cases rev : site X v=site X u ∧ u.val<v.val
    · have h₀ : site X u=site X v → u.val<v.val := fun _ => rev.2
      exact ⟨tieRev,by rw [he];exact q.2 (pre rev.1 rev.2) rev.1,
        agree (before h₀ (by decide)).flip (before (fun _ => tx) (by decide)).flip
          (same _ _) (before (fun _ => tu) (by decide)).flip
          (before h₀ (by decide)) (before ts (by decide))⟩
    have h₀ : site X v=site X u → v.val<u.val := fun g =>
      lt_of_le_of_ne (le_of_not_gt (fun z => rev ⟨g,z⟩)) (fun z => h.vu (Subtype.ext z))
    exact ⟨tie,by rw [he];exact q.1,
      agree (before h₀ (by decide)) (before (fun _ => tx) (by decide)).flip
        (same _ _) (before (fun _ => tu) (by decide)).flip
        (before h₀ (by decide)).flip (before ts (by decide))⟩
  have q := p.1 (not_same xv)
  have nxv : x.val≠v.val := fun z => xv (Subtype.ext z)
  have nvu : v.val≠u.val := fun z => h.vu (Subtype.ext z)
  by_cases good : (site X x=site X v → x.val<v.val) ∧ (site X v=site X u → v.val<u.val)
  · have h₀ : site X x=site X u → x.val<u.val := by
      intro g
      have z := (band h g).1
      exact lt_trans (good.1 z.symm) (good.2 (z.trans g))
    exact ⟨plus,by rw [he];exact q.1,
      agree (before h₀ (by decide)) (before (fun _ => tx) (by decide)).flip
        (before good.1 (by decide)) (before (fun _ => tu) (by decide)).flip
        (before good.2 (by decide)).flip (before ts (by decide))⟩
  have bad : (site X v=site X x ∧ v.val<x.val) ∨ (site X v=site X u ∧ u.val<v.val) := by
    by_contra hn
    exact good ⟨fun g => lt_of_le_of_ne (le_of_not_gt (fun z => hn (.inl ⟨g.symm,z⟩))) nxv,
      fun g => lt_of_le_of_ne (le_of_not_gt (fun z => hn (.inr ⟨g,z⟩))) nvu⟩
  have out : site X v≠.inr e := by
    rcases bad with ⟨_,hg⟩|⟨hf,hg⟩
    · exact fun z => (not_lt_of_ge (h.early (he.trans z.symm)).2.2) hg
    · exact pre hf hg
  have alt : site X v=site X x ∨ site X v=site X u :=
    bad.imp And.left And.left
  have back (g : site X x=site X u) : u.val<v.val ∧ v.val<x.val := by
    rcases (band h g).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rcases bad with ⟨_,e₁⟩|⟨_,e₂⟩
      · exact (not_lt_of_ge h₁ e₁).elim
      · exact (not_lt_of_ge h₂ e₂).elim
    · exact ⟨lt_of_le_of_ne h₁ nvu.symm,lt_of_le_of_ne h₂ nxv.symm⟩
  have h₀ (g : site X u=site X x) : u.val<x.val := lt_trans (back g.symm).1 (back g.symm).2
  have h₁ (g : site X v=site X x) : v.val<x.val := by
    rcases bad with ⟨_,H⟩|⟨i,_⟩
    · exact H
    · exact (back (g.symm.trans i)).2
  have h₂ (g : site X u=site X v) : u.val<v.val := by
    rcases bad with ⟨i,_⟩|⟨_,H⟩
    · exact (back (g.trans i).symm).1
    · exact H
  exact ⟨minus,by rw [he];exact q.2 out alt,
    agree (before h₀ (by decide)).flip (before (fun _ => tx) (by decide)).flip
      (before h₁ (by decide)).flip (before (fun _ => tu) (by decide)).flip
      (before h₂ (by decide)) (before ts (by decide))⟩

#print axioms alternatives
end
end Kuratowski.OnePart.Pass.Common
