import Kuratowski.MarkedInvoice
import Kuratowski.LaneAddress

/-! Padded corridor windows. There is one possible position per
thread in every strip, with a colour exactly when the itinerary
traverses the strip. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter FiniteRoutes PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 65536
attribute [local instance] feetFintype Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev Pads := P.M.Window (fun _ => P.width)

def unline (st : P.Lanes) (i : P.M.Segment) : P.Thread ≃ Fin P.width :=
  Equiv.ofBijective (P.line st i) (by
    have H := (Fintype.bijective_iff_injective_and_card
      (fun z : Fin P.width => st.lane (P.segmentEquiv i) z)).mpr
      ⟨fun _ _ h => st.lane_injective _ _ _ h,rfl⟩
    exact H.comp P.threadEquiv.bijective)

def rider (st : P.Lanes) (z : P.Pads) : P.Thread := (P.unline st z.1).symm z.2
theorem rider_line (st : P.Lanes) (s : P.M.Segment) (t : P.Thread) :
    P.rider st ⟨s,P.line st s t⟩ = t := (P.unline st s).symm_apply_apply t

theorem pad_inj (st : P.Lanes) {z u : P.Pads} (he : z.1=u.1)
    (ht : P.rider st z=P.rider st u) : z=u := by
  rcases z with ⟨s,i⟩; rcases u with ⟨t,j⟩
  change s=t at he
  subst t
  exact congrArg (Sigma.mk s) ((P.unline st s).symm.injective ht)

def windowPaint (st : P.Lanes) (z : P.Pads) : Option F :=
  if z.1 ∈ P.M.doors (P.route (P.rider st z))
  then some ⟨P.edge (P.rider st z),P.edge_active _⟩ else none

theorem window_live (st : P.Lanes) (s : P.M.Segment) (t : P.Thread)
    (h : s ∈ P.M.doors (P.route t)) :
    P.windowPaint st ⟨s,P.line st s t⟩ = some ⟨P.edge t,P.edge_active _⟩ := by
  simp [windowPaint,rider_line,h]

theorem window_key (st : P.Lanes) (t : P.Thread) {r s : ℕ} (hr : r∈P.route t)
    {b : Bool} (h : Lanes.neighbour (P.route t) r b=some s) :
    let i := (P.M.gate r s).1
    P.windowPaint st ⟨i,P.line st i t⟩ = some ⟨P.edge t,P.edge_active _⟩ :=
  P.window_live _ _ _ (P.M.neighbour_door (P.M.in_catalogue _ _) hr h)

theorem window_info (st : P.Lanes) {z : P.Pads} {e : F} (h : P.windowPaint st z=some e) :
    z.1∈P.M.doors (P.route (P.rider st z)) ∧ P.edge (P.rider st z) = e.val := by
  rw [windowPaint] at h
  split at h
  next h' => exact ⟨h',congrArg Subtype.val (Option.some.inj h)⟩
  next => contradiction

theorem window_off (st : P.Lanes) {z : P.Pads} {e : F} (h : P.windowPaint st z=some e) :
    ¬P.OnBase e := by
  have he := (P.window_info st h).2
  have hz : e.val ∈ P.zone (P.componentOf (P.rider st z)) := he ▸ P.edge_zone _
  exact not_or.mpr ⟨P.zone_fresh hz,P.off_chord _ hz⟩

theorem old_distinct (s t : Site k) (v : P.M.valid s t) : (P.M.old s t).Nodup := by
  have pair {l : List k.Edge} (h : l.length ≤ 1) : l.Nodup := by
    rcases l with _|⟨a,_|⟨b,t⟩⟩
    · simp
    · simp
    · simp at h
  generalize he : P.M = M at *
  clear he
  cases M with
  | cube =>
    rcases s with a|i <;> rcases t with b|j
    · exact pair (Mode.cubeNodes a b).1
    · exact False.elim v
    · exact pair (Mode.cubeHead i b).1
    · exact (Mode.cubeMarks i j).2.1
  | hex =>
    rcases s with a|i <;> rcases t with b|j
    · exact pair (Mode.sixNodes .hex a b).1
    · exact False.elim v
    · exact pair (Mode.sixHead .hex i b).1
    · exact (Mode.sixMarks .hex i j).2.1
  | triangle =>
    rcases s with a|i <;> rcases t with b|j
    · exact pair (Mode.sixNodes .triangle a b).1
    · exact False.elim v
    · exact pair (Mode.sixHead .triangle i b).1
    · exact (Mode.sixMarks .triangle i j).2.1

#print axioms window_key
#print axioms old_distinct
end
end Kuratowski.OnePart.Plan
