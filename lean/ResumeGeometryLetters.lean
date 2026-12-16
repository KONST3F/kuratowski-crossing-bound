import ResumeGeometryBoundary
import ResumeGeometryGround

/-! The slotted core as an incidence-labelled surface.  The alphabet is the
disjoint union of the subdivided darts, the terminal slots and the two
sides of each window. No Euler characteristic is postulated here. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (n : P.M.Segment → ℕ)

abbrev Label := On P.D ⊕ P.Joint n

def bare : P.Label n → V ⊕ P.Joint n := Sum.map Subtype.val id

theorem bare_inj : Function.Injective (P.bare n) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

def letterInk (W : P.M.Window n → Option F) : P.Letter n → Option F
  | .inl d => P.ink n d
  | .inr (.inl s) => some (P.slotEdge s)
  | .inr (.inr (j,_)) => W j

namespace Seating
variable {P} (A : P.Seating)

def apartment (d : P.Letter n) : P.Floor n :=
  dartVertex (P.M.ground (P.thickness n)) (Sum.elim id (A.posts n).turn.post d)

def inhabitant (d : P.Letter n) := P.bare n ((P.beds n).symm (A.apartment n d))

def portfolio (x : P.Label n) := (A.posts n).turn.word (P.peakWord n (P.beds n x))

theorem lives {x : P.Label n} {d : P.Letter n} :
    d ∈ A.portfolio n x ↔ A.apartment n d = P.beds n x :=
  ((A.posts n).turn.word_iff _ _).trans ((P.M.socket P.D n).contents _ _)

theorem spot_owner {x : P.Label n} {d : P.Letter n}
    (h : d ∈ A.portfolio n x) : A.inhabitant n d = P.bare n x := by
  rw [inhabitant,(A.lives n).mp h,Equiv.symm_apply_apply]

theorem apartment_mouth (s : P.MouthSlot) :
    A.apartment n (.inr (.inl s)) = P.beds n (.inl (P.atSite s)) :=
  A.position_at n s

theorem apartment_window (x : P.Curtains n) :
    A.apartment n (.inr (.inr x)) = P.beds n (.inr (.inr x.1)) :=
  P.shade_seat n x

theorem seat_mouth (s : P.MouthSlot) :
    Sum.inr (.inl s) ∈ A.portfolio n (.inl (P.atSite s)) :=
  (A.lives n).mpr (A.apartment_mouth n s)

theorem seat_window (x : P.Curtains n) :
    Sum.inr (.inr x) ∈ A.portfolio n (.inr (.inr x.1)) :=
  (A.lives n).mpr (A.apartment_window n x)

theorem portfolio_clean (x : P.Label n) : (A.portfolio n x).Nodup :=
  (A.posts n).turn.nodup ((P.M.socket P.D n).nodup _)

theorem all_leaves (d : P.Letter n) : d ∈ (A.leaves n).flatten := by
  apply ((A.posts n).turn.book_iff _ _).mpr
  exact List.mem_flatten.mpr ⟨P.peakWord n (A.apartment n d),
    List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,
    ((P.M.socket P.D n).contents _ _).mpr rfl⟩

theorem live_leaves : ∀ u ∈ A.leaves n, u ≠ [] := by
  apply (A.posts n).turn.live
  intro u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact (P.M.socket P.D n).nonempty v

theorem clean_leaves : (A.leaves n).flatten.Nodup :=
  (A.posts n).turn.book_nodup (P.M.socket P.D n).initial_nodup

theorem joined_leaves : SpanningExtraction.Connected (A.leaves n) (loops (P:=P) n) :=
  (A.posts n).turn.connected (P.M.ground_connected (P.thickness n))

theorem trace_leaves : (weave (loops (P:=P) n) (faceArcs (A.leaves n))).Perm (faceArcs (A.pages n)) :=
  (A.posts n).woven _ (newEdge_nodup _ _ P.M.seg_nodup) (newEdge_complete _ _ P.M.seg_all)
    (P.M.ground_weave (P.thickness n)).1

theorem euler_leaves :
    (A.pages n).length + (A.leaves n).length = (loops (P:=P) n).length + 2 := by
  simp only [pages,leaves,loops,Scatter.book,Scatter.ps,List.length_map]
  exact (P.M.ground_weave (P.thickness n)).2.1

theorem attached_leaves (W : P.M.Window n → Option F) (p)
    (hp : p ∈ loops (P:=P) n) :
    A.inhabitant n p.1 ≠ A.inhabitant n p.2 ∧ P.letterInk n W p.1 = P.letterInk n W p.2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
  refine ⟨fun h => ?_,rfl⟩
  exact P.M.ground_loopless (P.thickness n) e.val
    ((P.beds n).symm.injective (P.bare_inj n h))

theorem distinct_leaves : (pairedDarts (loops (P:=P) n)).Nodup :=
  Scatter.distinct _ (newEdge_nodup _ _ P.M.seg_nodup)

theorem closed (d : P.edgeEnd n) : Sum.inl d ∈ pairedDarts (loops (P:=P) n) :=
  Scatter.paired_left _ (newEdge_complete _ _ P.M.seg_all) d

theorem vacancies (s : P.Gap n) : Sum.inr s ∉ pairedDarts (loops (P:=P) n) := Scatter.free _ s

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.trace_leaves
#print axioms Kuratowski.OnePart.Plan.Seating.attached_leaves
