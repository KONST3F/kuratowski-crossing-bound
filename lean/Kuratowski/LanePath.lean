import Kuratowski.LaneBoard

/-! A connected intersection in the audited itinerary table gives an
actual simple strip chain for the native board. -/
namespace Kuratowski.OnePart.Plan
open Classical CorridorOrder RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

structure SharedPath (t u : P.Thread) (n : ℕ) where
  room : Fin (n+2) → Fin 9
  simple : Function.Injective room
  active : ∀ i, (room i).val ∈ P.route t ∧ (room i).val ∈ P.route u
  stepAt : ∀ i : Fin (n+1), step (P.route t) (P.route u)
    (room i.castSucc).val (room i.succ).val = true

namespace SharedPath
variable {P} {t u : P.Thread} {n : ℕ} (H : P.SharedPath t u n)

def door (i : Fin (n+1)) : P.M.Segment × Bool :=
  P.M.gate (H.room i.castSucc).val (H.room i.succ).val

theorem crosses (i : Fin (n+1)) :
    P.M.Traversed (H.room i.castSucc).val (H.room i.succ).val :=
  P.traversed t (H.active i.castSucc).1 (first_forward (H.stepAt i)).1

theorem left (i : Fin (n+1)) :
    P.chamber (P.segmentEquiv (H.door i).1) (H.door i).2 = H.room i.castSucc := by
  apply Fin.ext
  rw [P.chamber_at]
  exact (P.M.gate_ok (H.crosses i)).1

theorem right (i : Fin (n+1)) :
    P.chamber (P.segmentEquiv (H.door i).1) (!(H.door i).2) = H.room i.succ := by
  apply Fin.ext
  rw [P.chamber_at]
  exact (P.M.gate_ok (H.crosses i)).2

theorem unique (i j : Fin (n+1)) (h : P.segmentEquiv (H.door i).1 = P.segmentEquiv (H.door j).1) :
    i = j := by
  by_cases hh : (H.door i).2 = (H.door j).2
  · have eq : H.room i.castSucc = H.room j.castSucc := by rw [← H.left,← H.left,h,hh]
    exact Fin.ext (congrArg (@Fin.val (n+2)) (H.simple eq))
  · have h₁ : (H.door i).2 = !(H.door j).2 := by cases hi : (H.door i).2 <;>
      cases hj : (H.door j).2 <;> simp_all
    have e₁ : H.room i.castSucc = H.room j.succ := by rw [← H.left,← H.right,h,h₁]
    have e₂ : H.room i.succ = H.room j.castSucc := by rw [← H.right,← H.left,h,h₁,Bool.not_not]
    have := congrArg Fin.val (H.simple e₁)
    have := congrArg Fin.val (H.simple e₂)
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega

def chain : StripChain P.strips 9 P.chamber n where
  room := H.room
  strip i := P.segmentEquiv (H.door i).1
  side i := (H.door i).2
  roomInjective _ _ hh := H.simple hh
  stripInjective := H.unique
  left_room := H.left
  right_room := H.right

variable {α : Type} [DecidableEq α] (A : P.Address α)

theorem live (r s : Fin 9) (x : P.Thread) (hr : r.val ∈ P.route x)
    (ha : adjacent (P.route x) r.val s.val = true) :
    A.board.live r (P.threadEquiv x) (.mouth
      (P.segmentEquiv (P.M.gate r.val s.val).1) (P.M.gate r.val s.val).2) := by
  refine ⟨A.piece r.val x,A.active _ _ hr,rfl,?_⟩
  rcases adj_iff.mp ha with h | h
  · left; simp [Address.piece,Address.port,h]
  · right; simp [Address.piece,Address.port,h]

theorem both : H.chain.bothTraverse A.board (P.threadEquiv t) (P.threadEquiv u) := by
  intro i x hx
  obtain ⟨A₁,A₂,A₃,A₄⟩ := first_forward (H.stepAt i)
  rcases hx with rfl|rfl
  · refine ⟨live A _ _ _ (H.active i.castSucc).1 A₁,?_⟩
    have h := live A _ _ _ (H.active i.succ).1 A₂
    rw [P.M.gate_back (H.crosses i)] at h
    exact h
  · refine ⟨live A _ _ _ (H.active i.castSucc).2 A₃,?_⟩
    have h := live A _ _ _ (H.active i.succ).2 A₄
    rw [P.M.gate_back (H.crosses i)] at h
    exact h

end SharedPath

theorem path_of_common {t u : P.Thread}
    (hc : (shared (P.route t) (P.route u)).IsChain
      (fun r s => step (P.route t) (P.route u) r s = true))
    {r s : ℕ} (hr : r ∈ shared (P.route t) (P.route u))
    (hs : s ∈ shared (P.route t) (P.route u)) (hne : r ≠ s) :
    ∃ (n : ℕ) (H : P.SharedPath t u n) (i j : Fin (n+2)), (H.room i).val = r ∧
      (H.room j).val = s := by
  let l := shared (P.route t) (P.route u)
  have hl : l.Nodup := (P.route_clean t).filter _
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp hr
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp hs
  have hab : a.val ≠ b.val := fun h => hne (ha.symm.trans ((congrArg l.get (Fin.ext h)).trans hb))
  let n := l.length-2
  have ha' : a.val < l.length := a.isLt
  have hb' : b.val < l.length := b.isLt
  have hlen : l.length = n + 2 := by dsimp [n]; omega
  let atIdx (i : Fin (n+2)) : Fin l.length := i.cast hlen.symm
  have hact (i : Fin (n+2)) : l.get (atIdx i) ∈ P.route t ∧ l.get (atIdx i) ∈ P.route u :=
    mem_shared.mp (l.get_mem _)
  let room (i : Fin (n+2)) : Fin 9 := ⟨l.get (atIdx i),P.room_lt t (hact i).1⟩
  have hsimple : Function.Injective room := by
    intro i j h
    have hh := List.nodup_iff_injective_get.mp hl (show l.get (atIdx i) = l.get (atIdx j)
      from congrArg Fin.val h)
    exact Fin.ext (congrArg (@Fin.val l.length) hh)
  have stepAt (i : Fin (n+1)) : step (P.route t) (P.route u)
      (room i.castSucc).val (room i.succ).val = true := by
    have h : i.val + 1 < l.length := by omega
    exact List.isChain_iff_getElem.mp hc i.val h
  exact ⟨n,⟨room,hsimple,hact,stepAt⟩,a.cast hlen,b.cast hlen,ha,hb⟩

#print axioms SharedPath.both
#print axioms path_of_common
end
end Kuratowski.OnePart.Plan
