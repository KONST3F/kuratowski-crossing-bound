import GraftJobOwners

namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
open FiniteRoutes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}

namespace Mode
variable (M : Mode k)

private theorem all_terminals :
    M.catalogue.all (fun p => [false,true].all fun b =>
      p.any fun r => (neighbour p r b).isNone) = true := by
  cases M <;> decide +kernel

theorem terminal_in {p : Route} (hp : p ∈ M.catalogue) (b : Bool) :
    ∃ r∈p, neighbour p r b = none := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp M.all_terminals _ hp) b (by cases b <;> simp)
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp H
  exact ⟨r,hr,Option.isNone_iff_eq_none.mp h⟩

private theorem all_doors :
    M.catalogue.all (fun p => (M.doors p).all fun i => [false,true].all fun b =>
      p.contains (M.roomId i b) && adjacent p (M.roomId i b) (M.roomId i (!b))) = true := by
  cases M <;> decide +kernel

theorem door_in {p : Route} (hp : p ∈ M.catalogue) {i : M.Segment}
    (hi : i ∈ M.doors p) (b : Bool) :
    M.roomId i b ∈ p ∧ ∃ c, neighbour p (M.roomId i b) c = some (M.roomId i (!b)) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp M.all_doors _ hp) i hi)
    b (by cases b <;> simp)
  obtain ⟨hr,hs⟩ := (Bool.and_eq_true _ _).mp H
  refine ⟨List.contains_iff_mem.mp hr,?_⟩
  rcases adj_iff.mp hs with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable {α : Type} [DecidableEq α]

theorem tipSocket_surj : Function.Surjective P.tipSocket := by
  rintro (((e|t|⟨C,l⟩)|⟨⟨i,j⟩,b⟩)|⟨C,x⟩)
  · exact ⟨.inl (.inl (.inr e,false)),rfl⟩
  · exact ⟨.inl (.inl (t,true)),rfl⟩
  · exact ⟨.inr (.inr ⟨C,l⟩,true),rfl⟩
  · exact ⟨.inl (.inr (i,b,j)),rfl⟩
  · obtain ⟨x,rfl⟩ := P.physicalSlot_surj C x
    rcases x with ⟨e,b⟩|l
    · exact ⟨.inr (.inl ⟨C,e⟩,b),rfl⟩
    · by_cases h : l.val.label.val = (P.a C).label.val
      · exact ⟨.inr (.inr ⟨C,⟨l,h⟩⟩,false),rfl⟩
      · exact ⟨.inl (.inl (.inl ⟨C,⟨l,h⟩⟩,false)),rfl⟩

private theorem window_job (st : P.Lanes) (i : P.M.Segment) (b : Bool) (j : Fin P.width)
    (h : P.windowPaint st ⟨i,j⟩ ≠ none) :
    ∃ (t : {t : P.Thread // P.M.roomId i b ∈ P.route t}) (c : Bool),
      P.roomTip st (P.M.roomId i b) (.inl t) c = .inl (.inr (i,b,j)) := by
  let t := P.rider st ⟨i,j⟩
  obtain ⟨e,he⟩ := Option.ne_none_iff_exists'.mp h
  have H := (P.window_info st he).1
  obtain ⟨hr,c,hn⟩ := P.M.door_in (P.M.in_catalogue _ _) H b
  refine ⟨⟨t,hr⟩,c,?_⟩
  change Sum.inl (P.key st (P.M.roomId i b) t c) = _
  unfold key
  change neighbour (P.route t) (P.M.roomId i b) c = some (P.M.roomId i (!b)) at hn
  rw [hn]
  dsimp only
  rw [P.M.gate_eq]
  have hl : P.line st i t = j := (P.unline st i).apply_symm_apply j
  rw [hl]

theorem Ground.slot_job (st : P.Lanes) (Q : Ground P (P.Joint P.Widths) α (P.Sockets P.Widths))
    (ink : ∀ s, Q.colour (Q.slot s) = P.socketIdeals st s)
    (s : P.SocketKey) (hn : Q.allColour P (Q.allSlots P s) ≠ none) :
    ∃ (r : ℕ) (x : P.RoomJob r) (b : Bool), Q.roomEnd P st r (x,b) = Q.allSlots P s := by
  obtain ⟨g,rfl⟩ := P.tipSocket_surj s
  rcases g with ((⟨t,b⟩|⟨i,b,j⟩)|⟨p,b⟩)
  · obtain ⟨r,hr,h⟩ := P.M.terminal_in (P.M.in_catalogue _ _) b
    refine ⟨r,.inl ⟨t,hr⟩,b,?_⟩
    unfold Ground.roomEnd
    change Q.allSlots P (P.tipSocket (.inl (P.key st r t b))) = _
    unfold key
    change neighbour (P.route t) r b = none at h
    rw [h]
  · have H : P.windowPaint st ⟨i,j⟩ ≠ none := by
      change Q.colour (Q.slot (.inr (⟨i,j⟩,b))) ≠ none at hn
      simpa only [ink,socketIdeals] using hn
    obtain ⟨t,c,h⟩ := P.window_job st i b j H
    exact ⟨_, .inl t, c, by unfold Ground.roomEnd; rw [h]⟩
  · exact ⟨P.privateRoom p, .inr ⟨p,rfl⟩, b, rfl⟩

end Plan
end
end Kuratowski.OnePart
