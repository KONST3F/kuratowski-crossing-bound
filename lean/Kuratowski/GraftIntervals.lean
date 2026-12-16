import GraftJobValues
import Kuratowski.GraftReturns
import ResumeGeometryContour

/-! Convexity of root and return intervals in the actual room words.
The comparison keeps three distinct orders separate: the order of posts,
the order of seats tied to a post, and the order inside a single notch. -/
namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k} (M : P.Mounted)

private theorem consecutive_three {α : Type} {x y z : α} {l : List α} (hn : l.Nodup)
    (h : [x,y].Sublist l) (g : [y,z].Sublist l) : [x,y,z].Sublist l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    have hy : y ∈ l := by
      rcases List.sublist_cons_iff.mp h with h | ⟨l',he,h⟩
      · exact h.subset (by simp)
      · cases he; exact h.subset List.mem_cons_self
    have hg : [y,z].Sublist l := by
      rcases List.sublist_cons_iff.mp g with g | ⟨l',he,_⟩
      · exact g
      · cases he; exact ((List.nodup_cons.mp hn).1 hy).elim
    rcases List.sublist_cons_iff.mp h with h | ⟨l',he,_⟩
    · exact (ih (List.nodup_cons.mp hn).2 h hg).cons _
    · cases he; exact hg.cons_cons _

abbrev rankOf (i : ℕ) (x : P.SocketKey) := P.nativeRank (M.words i) (M.tip x)
abbrev postOf (x : P.SocketKey) := (M.U.posts P.Widths).post (P.footPrint x)
abbrev postRank (i : ℕ) (x : P.SocketKey) := (P.M.leg P.D P.Widths i).idxOf (M.postOf x)

theorem post_here {i : ℕ} {x : P.SocketKey} (hx : M.keyRoom x=i) :
    M.postOf x ∈ P.M.leg P.D P.Widths i := by
  subst i
  exact ((M.U.posts P.Widths).word_iff _ _).mp (M.U.gap_at P.Widths (P.footPrint x))

theorem post_mono {i : ℕ} {x y : P.SocketKey} (hx : M.keyRoom x=i)
    (h : M.rankOf i x < M.rankOf i y) : M.postRank i x ≤ M.postRank i y := by
  by_contra! h'
  have H := M.U.post_pair P.Widths (x:=P.footPrint y) (y:=P.footPrint x)
    (pair_of_addr (M.post_here hx) h')
  exact (not_lt_of_ge h.le) (typed_addr (M.sheet_clean i) (M.strictly_before (x:=y) (y:=x) H))

theorem seat_before {i : ℕ} {x y : P.SocketKey} {s t : P.MouthSlot}
    (hx : M.keyRoom x=i) (hy : M.keyRoom y=i)
    (hs : P.footPrint x=.inl s) (ht : P.footPrint y=.inl t)
    (he : P.atSite s=P.atSite t) (h : [s,t].Sublist M.U.order) :
    M.rankOf i x < M.rankOf i y := by
  rw [keyRoom,hs,Seating.gapRoom] at hx
  rw [keyRoom,ht,Seating.gapRoom] at hy
  apply typed_addr (M.sheet_clean i)
  apply M.strictly_before
  rw [hs,ht,← hx]
  exact M.U.at_tie P.Widths (hx.trans hy.symm) he h

theorem seat_mono {i : ℕ} {x y : P.SocketKey} {s t : P.MouthSlot}
    (hx : M.keyRoom x=i) (hy : M.keyRoom y=i)
    (hs : P.footPrint x=.inl s) (ht : P.footPrint y=.inl t)
    (he : P.atSite s=P.atSite t) (h : M.rankOf i x < M.rankOf i y) :
    M.U.order.idxOf s ≤ M.U.order.idxOf t := by
  by_contra! h'
  exact (not_lt_of_ge h.le) (M.seat_before hy hx ht hs he.symm (pair_of_addr (M.U.full s) h'))

theorem seat_between {i : ℕ} {x z y : P.SocketKey} {s t : P.MouthSlot}
    (hx : M.keyRoom x=i) (hz : M.keyRoom z=i) (hy : M.keyRoom y=i)
    (hs : P.footPrint x=.inl s) (ht : P.footPrint y=.inl t)
    (he : P.atSite s=P.atSite t)
    (h : M.rankOf i x < M.rankOf i z) (g : M.rankOf i z < M.rankOf i y) :
    ∃ a : P.MouthSlot, P.footPrint z=.inl a ∧
      M.U.order.idxOf s ≤ M.U.order.idxOf a ∧ M.U.order.idxOf a ≤ M.U.order.idxOf t := by
  have ep : M.postOf x=M.postOf y := by
    rw [postOf,postOf,hs,ht]
    rw [keyRoom,hs,Seating.gapRoom] at hx
    rw [keyRoom,ht,Seating.gapRoom] at hy
    exact M.U.same_position P.Widths s t (hx.trans hy.symm) he
  have ez : M.postOf x=M.postOf z := by
    apply (List.idxOf_inj (M.post_here hx)).mp
    refine le_antisymm (M.post_mono hx h) ?_
    have h' := M.post_mono hz g
    unfold postRank at h'
    rwa [ep]
  rw [postOf,postOf,hs] at ez
  cases ha : P.footPrint z with
  | inr w =>
    rw [ha] at ez
    cases M.U.post_unique P.Widths w (.inl s) ez
  | inl a =>
    rw [ha] at ez
    have ea := (M.U.position_at P.Widths s).symm.trans
      ((congrArg (P.postAt P.Widths) ez).trans (M.U.position_at P.Widths a))
    have ea' := Sum.inl.inj ((P.beds P.Widths).injective ea)
    exact ⟨a,rfl,M.seat_mono hx hz hs ha ea' h,M.seat_mono hz hy ha ht (ea'.symm.trans he) g⟩

theorem root_between {i : ℕ} {x z y : P.SocketKey} {C : P.Com}
    (hx : M.keyRoom x=i) (hz : M.keyRoom z=i) (hy : M.keyRoom y=i)
    (hs : P.footPrint x=.inl (.inl C)) (ht : P.footPrint y=.inl (.inl C))
    (h : RouteCatalogue.inside (M.rankOf i x) (M.rankOf i y) (M.rankOf i z)) :
    P.footPrint z=.inl (.inl C) := by
  have H : ∃ a : P.MouthSlot, P.footPrint z=.inl a ∧
      M.U.order.idxOf (.inl C) ≤ M.U.order.idxOf a ∧ M.U.order.idxOf a ≤ M.U.order.idxOf (.inl C) := by
    rcases h with ⟨h,g⟩|⟨h,g⟩
    · exact M.seat_between hx hz hy hs ht rfl h g
    · exact M.seat_between hy hz hx ht hs rfl h g
  obtain ⟨a,ha,h₁,h₂⟩ := H
  exact ha.trans (congrArg Sum.inl ((List.idxOf_inj (M.U.full a)).mp (le_antisymm h₂ h₁)))

abbrev closed {C : P.Com} (l : P.Return C) : P.MouthSlot := .inr (.inr (.inr ⟨C,l⟩))
abbrev opener {C : P.Com} (l : P.Return C) := P.tipSocket (.inr (.inr ⟨C,l⟩,false))
abbrev closer {C : P.Com} (l : P.Return C) := P.tipSocket (.inr (.inr ⟨C,l⟩,true))

theorem return_span (hr : M.U.Returns) {i : ℕ} {C : P.Com} (l : P.Return C)
    (hi : M.U.seats (.inl C)=i) :
    M.rankOf i (opener l) < M.rankOf i (closer l) := by
  have h : M.keyRoom (closer l)=i := by
    rw [← hi]
    change M.U.seats (closed l)=_
    rw [M.hs]; rfl
  exact M.seat_before (x:=opener l) (y:=closer l) hi h (s:=.inl C) (t:=closed l)
    rfl rfl rfl (hr C l).1

theorem return_between (hr : M.U.Returns) {i : ℕ} {C : P.Com} (l : P.Return C)
    (hi : M.U.seats (.inl C)=i) {z : P.SocketKey} (hz : M.keyRoom z=i)
    (h : RouteCatalogue.inside (M.rankOf i (opener l)) (M.rankOf i (closer l)) (M.rankOf i z)) :
    P.footPrint z=.inl (.inl C) ∨ ∃ t : P.Return C, P.footPrint z=.inl (closed t) := by
  have h' := M.return_span hr l hi
  obtain ⟨h₁,h₂⟩ := h.resolve_right (by intro hh; omega)
  have hc : M.keyRoom (closer l)=i := by
    rw [← hi]
    change M.U.seats (closed l)=_
    rw [M.hs]; rfl
  obtain ⟨a,ha,h₃,h₄⟩ := M.seat_between (x:=opener l) (y:=closer l) (s:=.inl C)
    (t:=closed l) hi hz hc rfl rfl rfl h₁ h₂
  rcases h₃.eq_or_lt with he|hl
  · exact .inl (ha.trans (congrArg Sum.inl ((List.idxOf_inj (M.U.full a)).mp he.symm)))
  rcases h₄.eq_or_lt with he|hh
  · exact .inr ⟨l,ha.trans (congrArg Sum.inl ((List.idxOf_inj (M.U.full a)).mp he))⟩
  have hh' := consecutive_three M.U.clean (pair_of_addr (M.U.full a) hl)
    (pair_of_addr (M.U.full _) hh)
  obtain ⟨t,he,_⟩ := (hr C l).2 a hh'
  exact .inr ⟨t,ha.trans (congrArg Sum.inl he)⟩

theorem return_nested (hr : M.U.Returns) {i : ℕ} {C : P.Com} {l t : P.Return C}
    (hi : M.U.seats (.inl C)=i) (h : M.U.order.idxOf (closed l) < M.U.order.idxOf (closed t)) :
    M.rankOf i (opener t) < M.rankOf i (opener l) ∧ M.rankOf i (closer l) < M.rankOf i (closer t) := by
  have hg := pair_of_addr (M.U.full _) h
  have hh' := consecutive_three M.U.clean (hr C l).1 hg
  obtain ⟨t',he,hh⟩ := (hr C t).2 (closed l) hh'
  have ee : l=t' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))).2
  subst t'
  have hc (j : P.Return C) : M.keyRoom (closer j)=i := by
    rw [← hi]
    change M.U.seats (closed j)=_
    rw [M.hs]; rfl
  refine ⟨?_,M.seat_before (hc l) (hc t) (s:=closed l) (t:=closed t) rfl rfl rfl hg⟩
  rw [← hi]
  exact typed_addr (M.sheet_clean _) (M.stub_pair C
    (x:=P.physicalSlot C (.inr t.val)) (y:=P.physicalSlot C (.inr l.val)) hh)

theorem return_clear (hr : M.U.Returns) {i : ℕ} {C : P.Com} (l t : P.Return C)
    (hi : M.U.seats (.inl C)=i) :
    ¬alternate (M.rankOf i (opener l)) (M.rankOf i (closer l))
      (M.rankOf i (opener t)) (M.rankOf i (closer t)) := by
  have hl := M.return_span hr l hi
  have ht := M.return_span hr t hi
  rcases lt_trichotomy (M.U.order.idxOf (closed l)) (M.U.order.idxOf (closed t)) with h|h|h
  · have H := M.return_nested hr hi h
    unfold alternate RouteCatalogue.inside
    omega
  · have he := (List.idxOf_inj (M.U.full _)).mp h
    have ee : l=t := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)))).2
    subst t
    unfold alternate RouteCatalogue.inside
    omega
  · have H := M.return_nested hr hi h
    unfold alternate RouteCatalogue.inside
    omega

end
end Kuratowski.OnePart.Plan.Mounted
#print axioms Kuratowski.OnePart.Plan.Mounted.return_clear
