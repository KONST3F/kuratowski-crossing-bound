import ResumeGeometryTrim
import NativePathReach

/-! Local labels force global original edges. For each physical edge, every
opened joint contributes an even number of ends. Testing the cut of its
source component forces the target into that component. No prescribed
walks, exhaustion of components, or bounds on the number of bends are
needed. Unused fragments disappear by pruning. -/

namespace Kuratowski.PL.FragmentRecovery.Pieces
open Classical
noncomputable section

variable {L A : Type*} {m : ℕ} (P : Pieces L A m)
variable {V E : Type*} (G : Graph V E) (F : Finset E)

def ticket (w : E → ℕ) (e : Option F) : ℕ := e.elim 0 (fun x => w x.val)

structure Incidence [Fintype A] where
  branch : V ↪ L
  own : A → Option F
  proper : ∀ k (e : F), own (P.left k) = some e → own (P.right k) ≠ some e
  allowed : ∀ a v (e : F), P.opened.Incident a (branch v) → own a = some e → G.Incident e.val v
  mono : ∀ x, (∀ v, branch v ≠ x) → ∀ a b, P.opened.Incident a x →
    P.opened.Incident b x → own a = own b
  balance : ∀ (e : F) (c : L → ℕ),
    (∑ a, if own a = some e then c (P.begin a) + c (P.finish a) else 0) % 2 =
      (c (branch (G.ends e.val).1) + c (branch (G.ends e.val).2)) % 2

namespace Incidence
variable {P G F} [Fintype A] (I : P.Incidence G F)

def strand (e : F) : Graph L {a // I.own a = some e} :=
  ⟨fun a => P.opened.ends a.val⟩

theorem loopless (e : F) : (I.strand e).Loopless := by
  intro a he
  have hh : zeroT = oneT := P.injective a.val
    ((P.geometry_begin a.val).trans ((congrArg P.label he).trans (P.geometry_finish a.val).symm))
  exact zero_ne_one (α := ℝ) (congrArg Subtype.val hh)

def reaches (e : F) := Relation.EqvGen ((I.strand e).StepGood (fun _ => True))

theorem reaches_target (e : F) :
    I.reaches e (I.branch (G.ends e.val).1) (I.branch (G.ends e.val).2) := by
  let s := I.branch (G.ends e.val).1
  let t := I.branch (G.ends e.val).2
  let c (x : L) : ℕ := if I.reaches e s x then 1 else 0
  have cs : c s = 1 := ite_eq_left (Relation.EqvGen.refl _)
  have same (a : A) (ha : I.own a = some e) : c (P.begin a) = c (P.finish a) := by
    have hj : I.reaches e (P.begin a) (P.finish a) :=
      Relation.EqvGen.rel _ _ ⟨trivial,trivial,⟨a,ha⟩,Or.inl rfl⟩
    have he : I.reaches e s (P.begin a) ↔ I.reaches e s (P.finish a) :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h hj,
       fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hj)⟩
    exact if_congr he rfl rfl
  let d (a : A) := if I.own a = some e then c (P.begin a) else 0
  have hsum : (∑ a, if I.own a = some e then c (P.begin a) + c (P.finish a) else 0) =
      (∑ a, d a) + ∑ a, d a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : I.own a = some e
    · simp [d,h,same a h]
    · simp [d,h]
  by_contra ht
  have ct : c t = 0 := ite_eq_right ht
  have h := I.balance e c
  rw [hsum] at h
  change _ = (c s + c t) % 2 at h
  rw [cs,ct] at h
  omega

variable (loop : G.Loopless)

include loop in
theorem connected (e : F) :
    Nonempty ((I.strand e).Path (I.branch (G.ends e.val).1) (I.branch (G.ends e.val).2)) := by
  rcases Graph.path_of_eqvgen (I.loopless e) (I.reaches_target e) with h|⟨p,_⟩
  · exact (loop e.val (I.branch.injective h)).elim
  · exact ⟨p⟩

def chosen (e : F) := Classical.choice (I.connected loop e)

def wire (e : F) : P.opened.Path (I.branch (G.ends e.val).1) (I.branch (G.ends e.val).2) where
  length := (I.chosen loop e).length
  positive := (I.chosen loop e).positive
  vertex := (I.chosen loop e).vertex
  edge := (I.chosen loop e).edge.trans ⟨Subtype.val,Subtype.val_injective⟩
  first := (I.chosen loop e).first
  last := (I.chosen loop e).last
  adjacent := (I.chosen loop e).adjacent

theorem owner_mem (e : F) (a : A) (ha : a ∈ (I.wire loop e).edges) : I.own a = some e := by
  obtain ⟨i,rfl⟩ := ((I.wire loop e).mem_edges _).mp ha
  exact ((I.chosen loop e).edge i).property

theorem touching (e : F) (x : L) (hx : (I.wire loop e).Interior x) :
    ∃ a : A, P.opened.Incident a x ∧ I.own a = some e := by
  obtain ⟨i,hi,_,rfl⟩ := hx
  let p := I.wire loop e
  let j := i.pred hi
  refine ⟨p.edge j,?_,I.owner_mem loop e _ ((p.mem_edges _).mpr ⟨j,rfl⟩)⟩
  have h := (p.adjacent j).incident_right
  rwa [show j.succ = i from Fin.succ_pred i hi] at h

theorem avoids (e : F) (v : V) : ¬ (I.wire loop e).Interior (I.branch v) := by
  intro h
  obtain ⟨a,hx,he⟩ := I.touching loop e _ h
  obtain ⟨i,hi,hl,hv⟩ := h
  let p := I.wire loop e
  rcases I.allowed a v e hx he with ha|ha
  · exact hi (p.vertex.injective (hv.trans ((congrArg I.branch ha.symm).trans p.first.symm)))
  · exact hl (p.vertex.injective (hv.trans ((congrArg I.branch ha.symm).trans p.last.symm)))

def routes : Subdivision (activeGraph G F) P.opened where
  branch := I.branch
  wire := I.wire loop
  interior_avoids_branch := I.avoids loop
  internal_disjoint e f h x he hf := by
    obtain ⟨a,ha,ha'⟩ := I.touching loop e x he
    obtain ⟨b,hb,hb'⟩ := I.touching loop f x hf
    have hx : ∀ v, I.branch v ≠ x := fun v hv => I.avoids loop e v (hv.symm ▸ he)
    exact h (Option.some.inj (ha'.symm.trans ((I.mono x hx a b ha hb).trans hb')))
  edge_disjoint e f h := Finset.disjoint_left.mpr fun a ha hb =>
    h (Option.some.inj ((I.owner_mem loop e a ha).symm.trans (I.owner_mem loop f a hb)))

theorem no_self (k : Fin m) (e : F) (h : P.left k ∈ ((I.routes loop).wire e).edges) :
    P.right k ∉ ((I.routes loop).wire e).edges :=
  fun h' => I.proper k e (I.owner_mem loop e _ h) (I.owner_mem loop e _ h')

def drawing : Drawing G F :=
  (Pruned.subdivision (I.routes loop) (I.no_self loop)).recover

theorem weighted (w : E → ℕ) : (I.drawing loop).certificate.cost w ≤
    ∑ k, ticket F w (I.own (P.left k)) * ticket F w (I.own (P.right k)) := by
  apply Pruned.weighted (I.routes loop) (I.no_self loop) w (fun a => ticket F w (I.own a))
  intro e a ha
  rw [I.owner_mem loop e a ha]
  rfl

end Incidence
end
end Kuratowski.PL.FragmentRecovery.Pieces
#print axioms Kuratowski.PL.FragmentRecovery.Pieces.Incidence.weighted
