import GraftJobCover
import ResumeGeometryContour

namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable {P : Plan G F k} (M : P.Mounted) (st : P.Lanes)

theorem socketSeat : ∀ s, M.Q.owner (M.Q.slot s) = P.socketSeat s := by
  rintro (r|⟨j,b⟩)
  · exact M.rim_owner r
  · exact M.track_owner j b

theorem socketIdeals (hW : M.W = P.windowPaint st) :
    ∀ s, M.Q.colour (M.Q.slot s) = P.socketIdeals st s := by
  rintro (r|⟨j,b⟩)
  · exact M.rim_colour r
  · exact (M.track_colour j b).trans (congrFun hW j)

theorem room_places (r : ℕ) (u : P.RoomJob r) (b : Bool) :
    M.Q.roomEnd P st r (u,b) ∈ M.words r := by
  rcases u with ⟨t,ht⟩|⟨p,hp⟩
  · exact M.address.placed st ht b
  · subst r
    exact M.private_in p b

theorem room_bound (st : P.Lanes) (r : ℕ) (u : P.RoomJob r) : r < M.B.fs.length := by
  by_contra! h
  have hh := M.room_places st r u false
  rw [words,List.getElem?_eq_none h] at hh
  exact List.not_mem_nil hh

variable [Fintype E]

def input (i : Fin M.B.fs.length) : Input P.Script :=
  M.Q.roomInput P st i.val (M.B.fs.get i)
    ((List.nodup_flatten.mp M.words_clean).1 _ (List.get_mem _ i))
    (M.B.faces _ (List.get_mem _ i)) (by
      intro u b
      have hh := M.room_places st i.val u b
      rwa [words,List.getElem?_eq_getElem i.isLt] at hh)

def workrooms (hW : M.W = P.windowPaint st) : Rooms P.Script (Fin M.B.fs.length) (V⊕P.Joint P.Widths) (Option F) where
  room := M.input st
  vertex := M.Q.allOwner P
  colour := M.Q.allColour P
  apart r p hp := by
    obtain ⟨x,rfl⟩ := (M.Q.jobs_iff P st r.val p).mp hp
    exact M.Q.job_apart P M.socketSeat st r.val x
  painted r p hp := by
    obtain ⟨x,rfl⟩ := (M.Q.jobs_iff P st r.val p).mp hp
    exact (P.tagEdge_key st r.val x false M.Q (M.socketIdeals st hW)).trans
      (P.tagEdge_key st r.val x true M.Q (M.socketIdeals st hW)).symm

theorem native_boundaries (hW : M.W = P.windowPaint st) :
    (M.workrooms st hW).boundaries (List.finRange M.B.fs.length) = M.B.fs := by
  change (List.finRange M.B.fs.length).map M.B.fs.get = _
  exact List.map_get_finRange M.B.fs

theorem fresh_rooms (hW : M.W = P.windowPaint st) :
    ∀ r ∈ List.finRange M.B.fs.length, ∀ x ∈ pairedDarts ((M.workrooms st hW).room r).pairs,
      ∃ s, M.Q.allSlots P s = x := by
  intro r _ x hx
  obtain ⟨j,b,rfl⟩ := (M.Q.used_iff P st r.val x).mp hx
  exact ⟨P.tipSocket (P.roomTip st r.val j b),rfl⟩

theorem all_rooms_filled (hW : M.W = P.windowPaint st) :
    ∀ s, (M.workrooms st hW).colour (M.Q.allSlots P s) ≠ none →
      ∃ r ∈ List.finRange M.B.fs.length, M.Q.allSlots P s ∈ pairedDarts ((M.workrooms st hW).room r).pairs := by
  intro s h
  obtain ⟨r,j,b,he⟩ := M.Q.slot_job P st (M.socketIdeals st hW) s h
  let i : Fin M.B.fs.length := ⟨r,M.room_bound st r j⟩
  exact ⟨i,by simp,(M.Q.used_iff P st i.val _).mpr ⟨j,b,he⟩⟩

def blueprint (hW : M.W = P.windowPaint st) : Blueprint (M.workrooms st hW) :=
  M.Q.blueprint P M.cs M.full M.B M.hv M.he (M.workrooms st hW) (List.finRange M.B.fs.length)
    rfl rfl (M.native_boundaries st hW) (M.fresh_rooms st hW)

def roster := M.Q.roster P M.cs M.full M.B M.hv

theorem blueprint_input (hW : M.W = P.windowPaint st) :
    Inscription G F (M.workrooms st hW).colour M.roster ∧ (M.blueprint st hW).Occupied :=
  M.Q.built_blueprint P M.cs M.full M.B M.hv M.he _ _ rfl rfl
    (M.native_boundaries st hW) (M.fresh_rooms st hW) (M.all_rooms_filled st hW)

def jobAt (r : Fin M.B.fs.length) : (M.input st r).Key ≃ P.RoomJob r.val :=
  M.Q.roomIndex P st r.val _ _ _ _

theorem job_colour (hW : M.W = P.windowPaint st) (r : Fin M.B.fs.length) (i : (M.input st r).Key) :
    (M.workrooms st hW).shade r i = some (P.jobEdge r.val (M.jobAt st r i)) := by
  change M.Q.allColour P ((M.input st r).job i).1 = _
  unfold input
  rw [M.Q.job_by_index]
  exact P.tagEdge_key st r.val (M.jobAt st r i) false M.Q (M.socketIdeals st hW)

end
end Kuratowski.OnePart.Plan.Mounted
