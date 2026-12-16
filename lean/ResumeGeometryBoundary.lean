import ResumeGeometryPost

/-! Face registers before grafting the component trees. The order of
slots on one cut is the prescribed order, and the two appearances of a
corridor have strictly opposite orders. No colour data enter the words. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable (n : P.M.Segment → ℕ)

namespace Seating
variable (A : P.Seating)

def boundary (r : ℕ) : List (P.Letter n) := (A.posts n).word (P.M.leg P.D n r)
def pages := (A.posts n).book (P.M.perimeters (P.thickness n))
def leaves := (A.posts n).turn.book (P.M.socket P.D n).initial
def loops := Scatter.ps (P.Gap n) (ribbons (P.M.bands (P.thickness n)))

theorem boundary_eq (r : ℕ) : (A.pages n)[r]?.getD [] = A.boundary n r := by
  rw [pages,Scatter.book,List.getElem?_map,boundary,←P.M.local_leg]
  cases (P.M.perimeters (P.thickness n))[r]? <;> rfl

theorem boundary_live : ∀ u ∈ A.pages n, u ≠ [] :=
  (A.posts n).live (P.M.leg_live P.D n)

theorem clean_pages : (A.pages n).flatten.Nodup := by
  have H := (P.M.ground_weave (P.thickness n)).1
  rw [weave_is_treeMate] at H
  exact (A.posts n).book_nodup ((same_darts_of_src_perm _ _ _ H).nodup
    (P.M.socket P.D n).initial_nodup)

theorem boundary_clean (r : ℕ) : (A.boundary n r).Nodup := by
  rw [←A.boundary_eq]
  cases he : (A.pages n)[r]? with
  | none => exact List.nodup_nil
  | some l =>
    obtain ⟨hl,hh⟩ := List.getElem?_eq_some_iff.mp he
    have hm : l ∈ A.pages n := hh ▸ List.getElem_mem hl
    have hs := (List.singleton_sublist.mpr hm).flatten
    rw [List.flatten_singleton] at hs
    exact A.clean_pages n |>.sublist hs

theorem terminal_in (s : P.MouthSlot) : Sum.inr (.inl s) ∈ A.boundary n (A.seats s) :=
  ((A.posts n).word_iff _ _).mpr (A.position_in n s)

theorem track_in (s : P.M.Segment) (b : Bool) (j : Fin (n s)) :
    Sum.inr (.inr (⟨s,j⟩,b)) ∈ A.boundary n (P.M.roomId s b) :=
  ((A.posts n).word_iff _ _).mpr (P.shade_in n (⟨s,j⟩,b))

theorem post_pair {x y : P.Gap n} {r : ℕ}
    (h : [(A.posts n).post x,(A.posts n).post y].Sublist (P.M.leg P.D n r)) :
    [Sum.inr x,Sum.inr y].Sublist (A.boundary n r) := by
  have step (a : P.Gap n) : [Sum.inr a].Sublist ((A.posts n).atom ((A.posts n).post a)) :=
    List.singleton_sublist.mpr (((A.posts n).atom_iff _ _).mpr rfl)
  have he := h.flatMap (A.posts n).atom
  rw [List.flatMap_cons,List.flatMap_singleton] at he
  exact ((step x).append (step y)).trans he

theorem track_pair (s : P.M.Segment) (b : Bool) (i j : Fin (n s))
    (h : if b then j < i else i < j) :
    [Sum.inr (.inr (⟨s,i⟩,b)),Sum.inr (.inr (⟨s,j⟩,b))].Sublist
      (A.boundary n (P.M.roomId s b)) := by
  apply A.post_pair n
  apply P.M.along_order P.D n s (i.natAdd (P.M.span P.D s)) (j.natAdd (P.M.span P.D s)) b
  cases b
  · exact Nat.add_lt_add_left h _
  · exact Nat.add_lt_add_left h _

theorem same_position (s t : P.MouthSlot) (hr : A.seats s = A.seats t)
    (hv : P.atSite s = P.atSite t) : A.position n s = A.position n t := by
  have hh : (fun d => d ∈ P.M.leg P.D n (A.seats s) ∧
      P.postAt n d = P.M.atCore P.D n (P.atSite s) ∧ P.landing n (P.atSite s) (A.seats s) d) =
      (fun d => d ∈ P.M.leg P.D n (A.seats t) ∧
      P.postAt n d = P.M.atCore P.D n (P.atSite t) ∧ P.landing n (P.atSite t) (A.seats t) d) := by rw [hr,hv]
  exact choose_congr hh _ _
where
  choose_congr {B : Type} {u v : B → Prop} (hu : u=v) (he : ∃ b, u b) (hf : ∃ b, v b) :
      Classical.choose he = Classical.choose hf := by subst v; rfl

theorem at_tie {s t : P.MouthSlot} (hr : A.seats s = A.seats t)
    (hv : P.atSite s = P.atSite t) (h : [s,t].Sublist A.order) :
    [Sum.inr (.inl s),Sum.inr (.inl t)].Sublist (A.boundary n (A.seats s)) := by
  let T := A.posts n
  let a := A.position n s
  have hu : [Sum.inl s,Sum.inl t].Sublist T.supply :=
    List.sublist_append_of_sublist_left (h.map Sum.inl)
  have h₁ : T.post (.inl s) = a := rfl
  have h₂ : T.post (.inl t) = a := (A.same_position n s t hr hv).symm
  have hk : [Sum.inl s,Sum.inl t].Sublist (T.bucket a) := by
    have hg := hu.filter (fun x => decide (T.post x = a))
    simp only [List.filter_cons,h₁,h₂,decide_true,ite_true,List.filter_nil] at hg
    exact hg
  have he := (List.singleton_sublist.mpr (A.position_in n s)).flatMap T.atom
  rw [List.flatMap_singleton] at he
  exact ((hk.map Sum.inr).cons _).trans he

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.at_tie
#print axioms Kuratowski.OnePart.Plan.Seating.track_pair
