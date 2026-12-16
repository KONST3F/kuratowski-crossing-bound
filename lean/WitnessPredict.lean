import WitnessTie
import WitnessDirected

/-! Transforming actual room events to a common marked starting
point. The directions at the old ends are arbitrary, not necessarily
the chosen directions of the two physical threads. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Lanes RouteCatalogue
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

theorem stump_contrast (r : P.Thread) (b : Bool) : P.stump r b ≠ P.stump r (!b) := by
  have ne : P.source r ≠ P.target r := fun g => (P.trace_link r).ne (congrArg Subtype.val g)
  cases b
  · exact ne
  · exact ne.symm

theorem stump_sites (r : P.Thread) (b : Bool) {i : k.Edge}
    (hm : site P.D (P.stump r b) = .inr i) :
    P.fromSite r = (if b then site P.D (P.stump r (!b)) else .inr i) ∧
    P.toSite r = (if b then .inr i else site P.D (P.stump r (!b))) := by
  cases b
  · exact ⟨hm,rfl⟩
  · exact ⟨rfl,hm⟩

namespace Address.Sketch
variable {α : Type} [DecidableEq α] {A : P.Address α} {U : P.Seating}
variable (sk : A.Sketch U) {r s : P.Thread} {b c : Bool} {i : k.Edge}
include sk

theorem tie_cmp {q : ℕ}
    (hr : A.tag (.inl (r,b)) ∈ A.words q) (hs : A.tag (.inl (s,c)) ∈ A.words q)
    (ne : P.stump r b ≠ P.stump s c) (eq : site P.D (P.stump r b) = site P.D (P.stump s c)) :
    P.tie (P.stump r b) (P.stump s c) = true ↔
      A.rank q (.inl (r,b)) < A.rank q (.inl (s,c)) := by
  rw [tie,ite_eq_left eq]
  exact sk.lamp_cmp hr hs ne eq

theorem directed_bits
    (he : P.stump r b=P.stump s c)
    (ne : P.stump r (!b)≠P.stump s (!c))
    (hslot : ∀ q, A.tag (.inl (r,b))∈A.words q → A.tag (.inl (s,c))∈A.words q →
      ((!P.M.readUp i) = true ↔ A.rank q (.inl (r,b)) < A.rank q (.inl (s,c)))) :
    A.Respects r s (fun a d => Mode.corners (!P.M.readUp i)
      (P.tie (P.stump r b) (P.stump s (!c)))
      (P.tie (P.stump r (!b)) (P.stump r b))
      (P.tie (P.stump r (!b)) (P.stump s (!c))) (a ^^ b) (d ^^ c)) := by
  let f := Mode.corners (!P.M.readUp i) (P.tie (P.stump r b) (P.stump s (!c)))
    (P.tie (P.stump r (!b)) (P.stump r b)) (P.tie (P.stump r (!b)) (P.stump s (!c)))
  have read (q : ℕ) (u v : Bool)
      (hr : A.tag (.inl (r,u ^^ b))∈A.words q) (hs : A.tag (.inl (s,v ^^ c))∈A.words q)
      (same : site P.D (P.stump r (u ^^ b)) = site P.D (P.stump s (v ^^ c))) :
      f u v = true ↔ A.rank q (.inl (r,u ^^ b)) < A.rank q (.inl (s,v ^^ c)) := by
    cases u <;> cases v <;> simp only [Bool.true_xor,Bool.false_xor] at hr hs same ⊢
    · exact hslot q hr hs
    · exact sk.tie_cmp hr hs (by rw [he]; exact stump_contrast _ _) same
    · have h := sk.tie_cmp hr hs
        (by rw [← he]; exact (stump_contrast _ _).symm) same
      rw [← he] at h
      exact h
    · exact sk.tie_cmp hr hs ne same
  intro q u v hr hs er es eq
  have h := read q (u ^^ b) (v ^^ c)
  simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at h
  exact h (A.fixed r q u hr er) (A.fixed s q v hs es) eq

theorem directed_predict {st : P.Lanes} {z : ℕ} (hg : A.Good st)
    (d : r ≠ s)
    (he : P.stump r b=P.stump s c)
    (hm : site P.D (P.stump r b)=.inr i)
    (ne : P.stump r (!b)≠P.stump s (!c))
    (hslot : ∀ q, A.tag (.inl (r,b))∈A.words q → A.tag (.inl (s,c))∈A.words q →
      ((!P.M.readUp i) = true ↔ A.rank q (.inl (r,b)) < A.rank q (.inl (s,c))))
    (hmeet : A.Alt st z r s) :
    ¬P.M.free i (site P.D (P.stump r (!b))) (site P.D (P.stump s (!c)))
      (P.tie (P.stump r b) (P.stump s (!c)))
      (P.tie (P.stump r (!b)) (P.stump r b))
      (P.tie (P.stump r (!b)) (P.stump s (!c))) := by
  have parity := (sk.predict hg d true (sk.directed_bits he ne hslot)).mp ⟨z,hmeet⟩
  obtain ⟨hr,tr⟩ := stump_sites r b hm
  obtain ⟨hs,ts⟩ := stump_sites s c (he ▸ hm)
  rw [hr,tr,hs,ts,P.M.events_keep] at parity
  unfold Mode.free
  exact ne_of_eq_of_ne parity (by decide)

#print axioms directed_predict
end Address.Sketch
end
end Kuratowski.OnePart.Plan
