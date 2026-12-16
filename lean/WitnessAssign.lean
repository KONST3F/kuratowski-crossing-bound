import WitnessPass
import Kuratowski.MarkedApart
import WitnessNodal

/-! Transporting a relative order through a relabelling of a subdivision.
The projected sites and comparisons suffice to construct actual marks. -/
namespace Kuratowski.OnePart.Pass
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] FiniteWitness.edgeDE FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind}

def Agree [LinearOrder V] (X : Subdivision k.graph G) (p : Fin 4 → On X) (cmp : Compare) :
    Prop := ∀ i j e, site X (p i) = .inr e → site X (p j) = .inr e →
       cmp i j = compare (p i).val (p j).val

theorem order_old [LinearOrder V] (X : Subdivision k.graph G) (ord : Arrange.Ordered X)
    (e : k.Edge) (i j : Fin ((X.wire e).length+1))
    (p : 0 < i.val) (q : i.val < (X.wire e).length)
    (r : 0 < j.val) (s : j.val < (X.wire e).length)
    (h : compare ((X.wire e).vertex i) ((X.wire e).vertex j) = .lt) :
    i.val < j.val := by
  have t := ord.comparable i j (fun he => by subst i; exact Nat.lt_irrefl _ p)
    (fun he => by subst i; exact Nat.lt_irrefl _ q)
    (fun he => by subst j; exact Nat.lt_irrefl _ r)
    (fun he => by subst j; exact Nat.lt_irrefl _ s) rfl rfl
  rcases t.mp (compare_lt_iff_lt.mp h) with hn|hn
  · exact False.elim (Nat.lt_irrefl _ hn)
  · exact hn.2

def Matches [LinearOrder V] {s t : V} (W : G.Path s t) (o : Ordering) : Prop :=
  ∀ (i j : Fin (W.length+1)), 0 < i.val → i.val < W.length → 0 < j.val → j.val < W.length →
    compare (W.vertex i) (W.vertex j) = o → i.val < j.val

theorem order_new [LinearOrder V] (X : Subdivision k.graph G) (ord : Arrange.Ordered X)
    (A : Aut k) (e : k.Edge) (i j : Fin (((A.on X).wire e).length+1))
    (p : 0 < i.val) (q : i.val < ((A.on X).wire e).length)
    (r : 0 < j.val) (s : j.val < ((A.on X).wire e).length)
    (h : compare (((A.on X).wire e).vertex i) (((A.on X).wire e).vertex j) =
       if forward A e then .lt else .gt) : i.val < j.val := by
  revert i j
  change Matches (A.wire X e) (if forward A e then .lt else .gt)
  unfold Aut.wire
  by_cases hf : forward A e
  · have h := hf
    unfold forward at h
    rw [dite_eq_left h,ite_eq_left hf]
    intro i j p q r s c
    exact order_old X ord (A.e e) i j p q r s c
  · have h := hf
    unfold forward at h
    rw [dite_eq_right h,ite_eq_right hf]
    intro i j p q r s c
    change compare ((X.wire (A.e e)).vertex i.rev) ((X.wire (A.e e)).vertex j.rev) = .gt at c
    change Fin ((X.wire (A.e e)).length+1) at i j
    change i.val < (X.wire (A.e e)).length at q
    change j.val < (X.wire (A.e e)).length at s
    exact Fin.rev_lt_rev.mp (order_old X ord (A.e e) j.rev i.rev
      (by simp only [Fin.rev]; omega) (by simp only [Fin.rev]; omega)
      (by simp only [Fin.rev]; omega) (by simp only [Fin.rev]; omega)
      (compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp c)))

theorem Row.assign [LinearOrder V] (R : Row k) (A : Aut k)
    (X : Subdivision k.graph G) (ord : Arrange.Ordered X)
    (p : Fin 4 → On X) (cmp : Compare) (agree : Agree X p cmp)
    (valid : R.aligned A (fun i => site X (p i)) cmp) :
    ∃ M : Marks (A.on X) R.C, ∀ i, M.place (R.ports i) = (p i).val := by
  have lab (i : Fin 4) : site X (p i) = R.host A i := (valid.1 i).1
  have slot (j : Fin R.m) : site X (p (R.slot j)) = .inr (A.e (R.C.carrier j)) := by
    rw [lab,Row.host,R.reappear]; rfl
  have inside (j : Fin R.m) : ((A.on X).wire (R.C.carrier j)).Interior
      (p (R.slot j)).val := by
    have h := lives X (p (R.slot j))
    rw [slot] at h
    exact (A.interior X _ _).mpr h
  choose z pos hi place using fun j => interior_index (inside j)
  have so : ∀ i j, R.C.carrier i = R.C.carrier j → i.val < j.val →
      (z i).val < (z j).val := by
    intro i j he hlt
    have hs : site X (p (R.slot j)) = .inr (A.e (R.C.carrier i)) := by rw [slot,he]
    have h := (agree _ _ _ (slot i) hs).symm.trans (valid.2 i j he hlt)
    have ze : ∃ t : Fin (((A.on X).wire (R.C.carrier i)).length+1),
        t.val = (z j).val ∧ 0 < t.val ∧ t.val < ((A.on X).wire (R.C.carrier i)).length ∧
        ((A.on X).wire (R.C.carrier i)).vertex t = (p (R.slot j)).val := by
      rw [he]
      exact ⟨z j,rfl,pos j,hi j,place j⟩
    obtain ⟨t,ht,pt,lt,yt⟩ := ze
    rw [← ht]
    exact order_new X ord A _ (z i) t (pos i) (hi i) pt lt (by rw [place,yt]; exact h)
  let M : Marks (A.on X) R.C := ⟨fun i => (z i).val,pos,hi,so⟩
  refine ⟨M,?_⟩
  intro i
  have l := lives X (p i)
  have same := (valid.1 i).2
  rw [lab,Row.host] at l
  unfold Row.same at same
  cases h : R.ports i with
  | inl v =>
    rw [h] at l
    exact l
  | inr j =>
    rw [h] at same
    have equal : cmp (R.slot j) i = .eq := same
    have hj : site X (p i) = .inr (A.e (R.C.carrier j)) := by
      rw [lab,Row.host,h]; rfl
    have eh := compare_eq_iff_eq.mp ((agree _ _ _ (slot j) hj).symm.trans equal)
    exact (place j).trans eh

end
end Kuratowski.OnePart.Pass
