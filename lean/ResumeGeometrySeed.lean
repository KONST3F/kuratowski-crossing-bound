import ResumeGeometryHouses
import ResumeGeometryContour
import Kuratowski.MarkedFees

/-! The slotted-core constructor and its actual surface after grafting
all component trees. The number of windows per segment is independent
of the lane permutation, so the resulting address table is fixed. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

theorem socket_inj (P : Plan G F k) (n : P.M.Segment → ℕ) :
    Function.Injective (P.socketToGap n) := by
  rintro (a|a) (b|b) h <;> simp only [socketToGap,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  all_goals exact h

theorem adjust_trace {α : Type} {i j : DecidableEq α} {ps : List (α × α)} {vs fs : FaceBook α}
    (h : (@weave α i ps (faceArcs vs)).Perm (faceArcs fs)) :
    (@weave α j ps (faceArcs vs)).Perm (faceArcs fs) := by
  have he : i=j := Subsingleton.elim _ _
  cases he
  exact h

namespace Seating
variable (A : P.Seating)

def ground (n : P.M.Segment → ℕ) (W : P.M.Window n → Option F)
    (hoff : ∀ j e, W j = some e → ¬P.OnBase e) :
    P.Ground (P.Joint n) (P.Letter n) (P.Sockets n) where
  vs := A.leaves n
  fs := A.pages n
  ps := loops (P:=P) n
  clean := A.clean_leaves n
  live := A.live_leaves n
  faces := A.boundary_live n
  connected := A.joined_leaves n
  distinct := distinct_leaves (P:=P) n
  present x _ := A.all_leaves n x
  trace := adjust_trace (A.trace_leaves n)
  euler := A.euler_leaves n
  owner := A.inhabitant n
  colour := P.letterInk n W
  attached := A.attached_leaves n W
  mouth := A.house n
  joints := A.joint n
  nodes := P.citizens
  records := P.register n
  complete := P.citizens_all
  allJ := P.register_all n
  census := A.households n
  seated v _ h := A.spot_owner n (x:=.inl v) h
  jointseat j _ h := A.spot_owner n (x:=.inr j) h
  hits := A.house_hits n W
  turns := A.alternation n W hoff
  anchor C := .inr (.inl (.inl C))
  slot s := .inr (P.socketToGap n s)
  anchors_unique _ _ h := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))
  slots_unique _ _ h := P.socket_inj n (Sum.inr.inj h)
  apart := by rintro c (s|s) e <;> cases e
  anchored c := A.seat_mouth n (.inl c)
  paid _ := rfl
  unpaid _ := vacancies (P:=P) n _
  opened _ := A.all_leaves n _
  exposed _ := vacancies (P:=P) n _
  occupied := by
    rintro (d|(C|r)|w) _ _
    · exact .inl (closed (P:=P) n d)
    · exact .inr (.inl ⟨C,rfl⟩)
    · exact .inr (.inr ⟨.inl r,rfl⟩)
    · exact .inr (.inr ⟨.inr w,rfl⟩)

def mount (hs : A.seats = P.chairs) (W : P.M.Window P.Widths → Option F)
    (hoff : ∀ j e, W j = some e → ¬P.OnBase e) : P.Mounted :=
  let Q := A.ground P.Widths W hoff
  letI : Fintype P.Com := Fintype.ofFinite _
  let cs := (Finset.univ : Finset P.Com).toList
  let hc := Finset.nodup_toList (Finset.univ : Finset P.Com)
  let H := Q.attach_shape P cs hc
  { U := A
    Q := Q
    cs := cs
    hc := hc
    full := fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)
    B := H.choose
    hf := H.choose_spec.2.2
    hv := H.choose_spec.1
    he := H.choose_spec.2.1
    hs := hs
    pages := rfl
    anchor := fun _ => rfl
    slot := fun _ => rfl
    W := W
    rim_owner := fun r => A.spot_owner P.Widths (A.seat_mouth P.Widths (.inr r))
    rim_colour := fun _ => rfl
    track_owner := fun j b => A.spot_owner P.Widths (A.seat_window P.Widths (j,b))
    track_colour := fun _ _ => rfl }

def mounted (hs : A.seats = P.chairs) (st : P.Lanes) : P.Mounted :=
  A.mount hs (P.windowPaint st) (fun _ _ h => P.window_off st h)

theorem constant_address (hs : A.seats = P.chairs) (s t : P.Lanes) :
    (A.mounted hs s).address = (A.mounted hs t).address :=
  (A.mounted hs s).address_eq _ rfl rfl

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.ground
#print axioms Kuratowski.OnePart.Plan.Seating.mounted
#print axioms Kuratowski.OnePart.Plan.Seating.constant_address
