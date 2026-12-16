import Kuratowski.NodeContour
import Kuratowski.LanePredict

/-! Simultaneous arrivals at a node do not meet. The finite check tests
only crossing parity; the minimization theorem turns this bit into the
absence of every meeting on the actual lanes. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
variable (M : Mode k)

/-- Distinct source sites. The sorted endpoint order removes the odd
parity, whether the tracks share a suffix or merely a room. -/
theorem node_parity : ∀ a s u,
    M.valid s (.inl a) → M.valid u (.inl a) →
    s ≠ .inl a → u ≠ .inl a → s ≠ u →
    (M.events s (.inl a) u (.inl a) true
      (fun _ _ => decide (M.nodeRank a s < M.nodeRank a u))).length % 2 = 0 := by
  rintro a (s|s) (u|u) <;> revert a s u <;> cases M <;>
    simp only [valid] <;> decide +kernel

/-- Two marks on the same initial carrier. The sorted endpoint order
is the reverse of the physical order at the first corner. -/
theorem node_same : ∀ (a : k.Vertex) (i : k.Edge) (e : Bool),
    (M.events (.inr i) (.inl a) (.inr i) (.inl a) true
      (fun b _ => if b then e else !e)).length % 2 = 0 := by
  cases M <;> decide +kernel

#print axioms node_parity
#print axioms node_same
end Mode
end
end Kuratowski.OnePart
namespace Kuratowski.OnePart
open CoreBridges Classical RouteCatalogue Lanes CorridorOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : Kind}

namespace Plan.Address.Sketch
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (H : A.Sketch U)

private theorem same_node {x y : On P.D} {a : k.Vertex}
    (hx : site P.D x = .inl a) (hy : site P.D y = .inl a) : x = y := by
  have tx := lives P.D x
  have ty := lives P.D y
  rw [hx] at tx
  rw [hy] at ty
  exact Subtype.ext (Eq.trans (Eq.symm tx) ty)

private theorem leaves_node {t : P.Thread} {a : k.Vertex} (ht : P.toSite t = .inl a) :
    P.fromSite t ≠ .inl a :=
  fun h => (P.trace_link t).ne (congrArg Subtype.val (same_node (P:=P) h ht))

omit [DecidableEq α] in
private theorem terminal_tag (st : P.Lanes) {r : ℕ} {t : P.Thread} {b : Bool}
    (h : r ∈ P.route t) (hn : neighbour (P.route t) r b = none) :
    A.tag (.inl (t,b)) ∈ A.words r := by
  have h' := A.placed st h b
  rw [key,hn] at h'
  exact h'

include H

private theorem node_distinct (O : U.NodeOrder) (st : P.Lanes) {t u : P.Thread} {a : k.Vertex}
    (ht : P.toSite t = .inl a) (hu : P.toSite u = .inl a) (hs : P.fromSite t ≠ P.fromSite u) :
    A.Respects t u (fun _ _ => decide (P.M.nodeRank a (P.fromSite t) <
      P.M.nodeRank a (P.fromSite u))) := by
  intro r b c mt mu nt nu h
  have et := terminal_tag (A:=A) st mt nt
  have eu := terminal_tag (A:=A) st mu nu
  cases b <;> cases c
  · exact (hs h).elim
  · exact (leaves_node ht (Eq.trans h hu)).elim
  · exact (leaves_node hu (Eq.trans (Eq.symm h) ht)).elim
  have ht' : P.stump t true = P.stump u true := same_node (P:=P) ht hu
  rw [decide_eq_true_iff]
  rcases lt_or_gt_of_ne (fun he => hs (P.M.nodeRank_injective a he)) with hlt | hgt
  · exact ⟨fun _ => H.mouth _ _ _ _ _ et eu ht' (O.ranks t u a ht hu hlt),fun _ => hlt⟩
  · exact ⟨fun h => (not_lt_of_ge hgt.le h).elim,
      fun h => (not_lt_of_ge (H.mouth _ _ _ _ _ eu et ht'.symm (O.ranks u t a hu ht hgt)).le h).elim⟩

private theorem node_marks (O : U.NodeOrder) (st : P.Lanes) {t u : P.Thread} {a : k.Vertex}
    (ht : P.toSite t = .inl a) (hu : P.toSite u = .inl a)
    {i : k.Edge} (hx : P.fromSite t = .inr i) (hy : P.fromSite u = .inr i)
    (hs : P.source t ≠ P.source u) :
    ∃ e : Bool, A.Respects t u (fun b _ => if b then e else !e) := by
  let before := fun v w : P.Thread => if P.M.nodeReadUp a i then (P.source v).val < (P.source w).val
      else (P.source w).val < (P.source v).val
  have ne : (P.source t).val ≠ (P.source u).val := fun e => hs (Subtype.ext e)
  have no : ¬before t u → before u t := by
    unfold before
    split <;> intro h <;> exact lt_of_le_of_ne (le_of_not_gt h) (by first | exact ne | exact ne.symm)
  have rev (v w : P.Thread) (h : before v w) : if P.M.readUp i then
      (P.stump w false).val < (P.stump v false).val else (P.stump v false).val < (P.stump w false).val := by
    cases hi : P.M.readUp i <;> simpa [before,Mode.nodeReadUp,hi,stump] using h
  refine ⟨decide (before t u),?_⟩
  intro r b c mt mu nt nu h
  have et := terminal_tag (A:=A) st mt nt
  have eu := terminal_tag (A:=A) st mu nu
  cases b <;> cases c
  · by_cases bl : before t u
    · have hnot := not_lt_of_ge (H.marks _ u false t false i eu et hy hx (rev t u bl)).le
      simp [bl,hnot]
    · have hlt := H.marks _ t false u false i et eu hx hy (rev u t (no bl))
      simp [bl,hlt]
  · exact (leaves_node ht (Eq.trans h hu)).elim
  · exact (leaves_node hu (Eq.trans (Eq.symm h) ht)).elim
  have ht' : P.stump t true = P.stump u true := same_node (P:=P) ht hu
  by_cases bl : before t u
  · have hlt := H.mouth _ _ _ _ _ et eu ht' (O.marks t u a i ht hu hx hy bl)
    simp [bl,hlt]
  · have hnot := not_lt_of_ge (H.mouth _ _ _ _ _ eu et ht'.symm (O.marks u t a i hu ht hy hx (no bl))).le
    simp [bl,hnot]

/-- Distinct actual sources, a single node target, and no restriction
on whether the sources lie on the same carrier. -/
theorem node_clear (O : U.NodeOrder) {st : P.Lanes} (hg : A.Good st)
    {t u : P.Thread} {a : k.Vertex} (ht : P.toSite t = .inl a) (hu : P.toSite u = .inl a)
    (hs : P.source t ≠ P.source u) {r : ℕ} : ¬ A.Alt st r t u := by
  intro ha
  have ne : t ≠ u := fun h => hs (congrArg P.source h)
  by_cases eq : P.fromSite t = P.fromSite u
  · cases h : P.fromSite t with
    | inl v => exact hs (same_node (P:=P) h (eq.symm.trans h))
    | inr i =>
      obtain ⟨e,he⟩ := H.node_marks O st ht hu h (eq.symm.trans h) hs
      have hh := (H.predict hg ne true he).mp ⟨r,ha⟩
      rw [ht,hu,← eq,h,P.M.node_same a i e] at hh
      contradiction
  · have hh := (H.predict hg ne true (H.node_distinct O st ht hu eq)).mp ⟨r,ha⟩
    have vt := P.valid t
    have vu := P.valid u
    rw [ht] at vt
    rw [hu] at vu
    rw [ht,hu,P.M.node_parity a _ _ vt vu (leaves_node ht) (leaves_node hu) eq] at hh
    contradiction

#print axioms node_clear
end Plan.Address.Sketch
end
end Kuratowski.OnePart

