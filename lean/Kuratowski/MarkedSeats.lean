import Kuratowski.MarkedLeaders
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Seats
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype E] [Fintype V] [LinearOrder V] (P : Plan G F k)

/-- The order on the original sector before any ports are substituted.
The mark contour is normalized independently of the face's direction. -/
def faceRank (t x : On P.D) (arrive : Bool) : ℕ ×ₗ ℕ :=
  match site P.D t with
  | .inr i => cat (run (P.score i t) (!P.M.readUp i) x) 0
  | .inl a => if arrive then
      cat (P.M.nodeRank a (site P.D x))
        (run (fun z : V => z) (match site P.D x with
          | .inl _ => true
          | .inr i => P.M.nodeReadUp a i) x.val)
    else cat (P.M.gap a) 0

def groupRank (p : P.Part) :=
  cat (P.faceRank (P.station p) (P.target (P.lead p)) false) (cat 0 (Seats.id p))

theorem groupRank_inj : Function.Injective P.groupRank := by
  intro p q h
  exact id_inj (Seats.eq.mp (Seats.eq.mp h).2).2

def outRank (r : P.Thread) := cat (P.groupRank (P.componentOf r)) (P.portRank r)

def approach (r : P.Thread) := cat (P.faceRank (P.target r) (P.source r) true)
    (cat 1 (run P.outRank false r))

def returnRank (C : P.Com) (l : P.Return C) :=
  run (fun t : P.Return C => P.legIndex C t.val) false l + 1

def badge : P.MouthSlot → ((ℕ ×ₗ ℕ) ×ₗ (ℕ ×ₗ ℕ)) ×ₗ ℕ
  | .inl C => cat (P.groupRank (.inl C)) 0
  | .inr (.inl e) => cat (P.groupRank (.inr e)) 0
  | .inr (.inr (.inl r)) => cat (P.approach r) 0
  | .inr (.inr (.inr ⟨C,l⟩)) => cat (P.groupRank (.inl C)) (P.returnRank C l)

def sorted : P.Seating where
  seats := P.chairs
  order := lined P.badge
  clean := clean _
  full := full _
  legal := P.seat_ok

theorem badge_depart (r : P.Thread) : P.badge (P.deck r)=cat (P.groupRank (P.componentOf r)) 0 :=
  by rcases r with ⟨C,l⟩|e <;> rfl
theorem badge_arrive (r : P.Thread) : P.badge (P.person r true)=cat (P.approach r) 0 := rfl
theorem badge_value (r : P.Thread) (b : Bool) :
    (ofLex (ofLex (P.badge (P.person r b))).1).1 =
      P.faceRank (P.stump r b) (P.aim r b) b := by
  cases b
  · rw [show P.person r false=P.deck r from rfl,P.badge_depart]
    change P.faceRank (P.station (P.componentOf r)) _ _ = _
    rw [P.station_eq]; rfl
  · rfl

theorem badge_le {x y : P.MouthSlot} (h : [x,y].Sublist P.sorted.order) :
    P.badge x ≤ P.badge y := lined_le h

theorem deck_lt {r s : P.Thread} (h : [P.deck r,P.deck s].Sublist P.sorted.order) :
    P.groupRank (P.componentOf r) < P.groupRank (P.componentOf s) := by
  have he := P.badge_le h
  rw [P.badge_depart,P.badge_depart,noLater] at he
  refine he.resolve_right (fun g => ?_)
  have eq := P.groupRank_inj g.1
  have d : P.deck r=P.deck s := by rw [← P.desk_eq,← P.desk_eq,eq]
  have no := P.sorted.clean.sublist h
  simp [d] at no

theorem outgoing_lt {r s : P.Thread} (h : [P.deck r,P.deck s].Sublist P.sorted.order ∨
    (P.deck r=P.deck s ∧ P.portRank r<P.portRank s)) :
    P.outRank r < P.outRank s := by
  rcases h with h | ⟨he,h⟩
  · exact before.mpr (.inl (P.deck_lt h))
  have eq := congrArg P.badge he
  rw [P.badge_depart,P.badge_depart] at eq
  exact before.mpr (.inr ⟨(Seats.eq.mp eq).1,h⟩)

theorem reversed : P.sorted.Reversed := by
  intro r s _ hs ht h
  apply lined_pair (f:=P.badge)
  rw [P.badge_arrive,P.badge_arrive,before,approach,approach,before,ht,hs]
  exact .inl (.inr ⟨rfl,before.mpr (.inr ⟨rfl,run_lt (P.outgoing_lt h)⟩)⟩)

theorem face_le {r s : P.Thread} {b c : Bool}
    (h : [P.person r b,P.person s c].Sublist P.sorted.order ∨
       (P.person r b=P.person s c)) :
    P.faceRank (P.stump r b) (P.aim r b) b ≤ P.faceRank (P.stump s c) (P.aim s c) c := by
  rw [← P.badge_value,← P.badge_value]
  have he : P.badge (P.person r b) ≤ P.badge (P.person s c) :=
    h.elim (fun a => P.badge_le a) (fun d => le_of_eq (congrArg P.badge d))
  have he' : (ofLex (P.badge (P.person r b))).1 ≤ (ofLex (P.badge (P.person s c))).1 :=
    (Prod.Lex.le_iff.mp he).elim le_of_lt (fun d => le_of_eq d.1)
  exact (Prod.Lex.le_iff.mp he').elim le_of_lt (fun d => le_of_eq d.1)

theorem gap : P.sorted.Gaps := by
  intro t C i a b hs ht hC hi hg
  have h := P.M.gap_rule i a b hi hg
  change site _ _ = _ at hs ht
  change site P.D (P.station (.inl C)) = _ at hC
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> apply lined_pair (f:=P.badge) <;>
    rw [P.badge_arrive] <;> simp only [badge,approach,groupRank,faceRank,hs,ht,hC,
      Bool.false_eq_true,ite_true,ite_false]
  · exact before.mpr (.inl (before.mpr (.inl (before.mpr (.inl h)))))
  · exact before.mpr (.inl (before.mpr (.inl (before.mpr (.inl h)))))

theorem node_order : P.sorted.NodeOrder := by
  constructor
  · intro r s a hr hs h
    change site _ _ = _ at hr hs
    apply lined_pair (f:=P.badge)
    simp only [badge_arrive,approach,faceRank,hr,hs,ite_true]
    exact before.mpr (.inl (before.mpr (.inl (before.mpr (.inl h)))))
  · intro r s a i hr hs hi hj h
    change site _ _ = _ at hr hs hi hj
    apply lined_pair (f:=P.badge)
    simp only [badge_arrive,approach,faceRank,hr,hs,hi,hj,ite_true]
    exact before.mpr (.inl (before.mpr (.inl (before.mpr (.inr ⟨rfl,run_lt h⟩)))))

#print axioms reversed
#print axioms gap
#print axioms node_order
end
end Kuratowski.OnePart.Plan
