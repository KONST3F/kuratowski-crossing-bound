import ResumeGeometryIntervals

/-! Legal terminal assignments and the two appearances of a corridor
window determine explicit positions on the *subdivided* boundary. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (n : P.M.Segment → ℕ)

abbrev Floor := P.M.Land P.D n
abbrev Curtains := P.M.Window n × Bool
abbrev Gap := P.MouthSlot ⊕ P.Curtains n
abbrev Sockets := P.Rim ⊕ P.Curtains n
abbrev Letter := P.edgeEnd n ⊕ P.Gap n
abbrev Joint := Unit ⊕ P.M.Window n
abbrev beds := P.M.coordinate P.D n
abbrev postAt (x : P.edgeEnd n) := dartVertex (P.M.ground (P.thickness n)) (opposite x)

def landing (v : On P.D) (r : ℕ) (d : P.edgeEnd n) : Prop :=
  match (P.M.positions P.D).symm v with
  | .inl a => ∃ h ∈ P.M.here r, dartVertex P.M.skeleton (opposite h) = .inl a ∧
      d = P.M.travel P.D n h (Fin.last _)
  | .inr ⟨i,j⟩ => r = P.M.markFace i ∧ d = P.M.along P.D n (.inl i)
      (j.castAdd (n (.inl i))) (P.M.markSide i)

theorem legal_corner (x : P.MouthSlot) (r : ℕ) (h : P.legalSocket x r) :
    ∃ d ∈ P.M.leg P.D n r, P.postAt n d = P.M.atCore P.D n (P.atSite x) ∧
      P.landing n (P.atSite x) r d := by
  obtain ⟨z,hz⟩ := (P.M.positions P.D).surjective (P.atSite x)
  unfold legalSocket at h
  rw [←hz] at h ⊢
  rw [P.M.core_tag]
  simp only [landing,Equiv.symm_apply_apply]
  rcases z with v|⟨i,j⟩
  · rw [site_branch _ _ (a:=v) rfl] at h
    obtain ⟨d,hd,he⟩ := P.M.native_corner (v:=v) (r:=r) h
    have H : P.M.travel P.D n d (Fin.last _) ∈ P.M.leg P.D n r :=
      (P.M.rung P.D n hd).mem (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [P.M.end_at] at H
    refine ⟨_,H,?_,d,hd,he,(P.M.end_at _ _ _).symm⟩
    unfold postAt
    rw [Scatter.opposite_twice]
    apply ((P.M.socket P.D n).contents _ _).mp
    change _ ∈ (P.M.socket P.D n).word (.inl (.inl v))
    rw [P.M.socket_node]
    exact List.mem_map.mpr ⟨_,(P.M.ring_contents _ _).mpr he,rfl⟩
  · rw [site_mark _ _ (P.M.mark_interior P.D i j)] at h
    change r = P.M.markFace i at h
    rw [h,←P.M.side_mark i]
    exact ⟨_,P.M.along_in P.D n (.inl i) (j.castAdd (n (.inl i))) (P.M.markSide i),
      P.M.along_loc _ _ _ _ _,P.M.side_mark i,rfl⟩

def shadePost (x : P.Curtains n) : P.edgeEnd n :=
  P.M.along P.D n x.1.1 (x.1.2.natAdd (P.M.span P.D x.1.1)) x.2

theorem shade_seat (x : P.Curtains n) :
    P.postAt n (P.shadePost n x) = P.beds n (.inr (.inr x.1)) :=
  P.M.along_loc _ _ _ _ _

theorem shade_in (x : P.Curtains n) :
    P.shadePost n x ∈ P.M.leg P.D n (P.M.roomId x.1.1 x.2) :=
  P.M.along_in _ _ _ _ _

theorem shade_bit (x : P.Curtains n) : (P.shadePost n x).2 = x.2 := rfl

theorem shade_injective : Function.Injective (P.shadePost n) := by
  intro u v h
  have H := (P.shade_seat n u).symm.trans ((congrArg (P.postAt n) h).trans (P.shade_seat n v))
  exact Prod.ext (Sum.inr.inj (Sum.inr.inj ((P.beds n).injective H))) (congrArg (fun d : P.edgeEnd n => d.2) h)

namespace Seating
variable {P} (A : P.Seating)

def position (s : P.MouthSlot) : P.edgeEnd n :=
  (P.legal_corner n s (A.seats s) (A.legal s)).choose

theorem position_in (s : P.MouthSlot) : A.position n s ∈ P.M.leg P.D n (A.seats s) :=
  (P.legal_corner n s (A.seats s) (A.legal s)).choose_spec.1

theorem position_at (s : P.MouthSlot) :
    P.postAt n (A.position n s) = P.beds n (.inl (P.atSite s)) :=
  (P.legal_corner n s (A.seats s) (A.legal s)).choose_spec.2.1

theorem position_shape (s : P.MouthSlot) :
    P.landing n (P.atSite s) (A.seats s) (A.position n s) :=
  (P.legal_corner n s (A.seats s) (A.legal s)).choose_spec.2.2

def posts : Scatter (P.edgeEnd n) (P.Gap n) where
  supply := A.order.map Sum.inl ++ Finset.univ.toList.map Sum.inr
  clean := List.nodup_append.mpr ⟨A.clean.map Sum.inl_injective,
    (Finset.nodup_toList _).map Sum.inr_injective,by

      intro a ha b hb he
      subst b
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
      simp at hb⟩
  full s := by cases s <;> simp [A.full]
  post := Sum.elim (A.position n) (P.shadePost n)

theorem post_unique (x : P.Curtains n) (y : P.Gap n) :
    (A.posts n).post y = (A.posts n).post (.inr x) → y=.inr x := by
  rcases y with s|u
  · intro h
    have he := (A.position_at n s).symm.trans ((congrArg (P.postAt n) h).trans (P.shade_seat n x))
    cases (P.beds n).injective he
  · exact fun h => congrArg Sum.inr (P.shade_injective n h)

theorem at_centre (x : P.Gap n) :
    P.postAt n ((A.posts n).post x) ≠ P.beds n (.inr (.inl ())) := by
  intro h
  cases x with
  | inl s => cases (P.beds n).injective ((A.position_at n s).symm.trans h)
  | inr s => cases (P.beds n).injective ((P.shade_seat n s).symm.trans h)

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.legal_corner
#print axioms Kuratowski.OnePart.Plan.Seating.post_unique
