import ResumeGeometryCentre
import Kuratowski.MarkedPlan

/-! Every non-carrier side is attached to its actual graph edge, if
present. Absence is represented by the single auxiliary colour. -/
namespace Kuratowski.OnePart
open Classical CoreBridges ModeII
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
variable (M : Mode k)

def ribCode (j : M.Rib) : FiniteRoutes.Side :=
  FiniteRoutes.side (vertexCode _ (M.ribEnds j).1) (vertexCode _ (M.ribEnds j).2)

theorem ribCode_inj : Function.Injective M.ribCode := by cases M <;> decide +kernel

theorem rib_unequal : ∀ j, (M.ribEnds j).1 ≠ (M.ribEnds j).2 := by cases M <;> decide +kernel

theorem rib_of_join (D : Subdivision k.graph G) {e : E} (j : M.Rib)
    (h : G.Joins e (D.branch (M.ribEnds j).1) (D.branch (M.ribEnds j).2)) : chord D e := by
  cases M with
  | cube => exact Fin.elim0 j
  | hex =>
    by_cases h0 : j.val = 0
    · exact ⟨0,1,by decide,.inr (by simpa [ribEnds,h0] using h)⟩
    · exact ⟨0,2,by decide,.inl (by simpa [ribEnds,h0] using h)⟩
  | triangle =>
    by_cases h0 : j.val = 0
    · exact ⟨0,1,by decide,.inl (by simpa [ribEnds,h0] using h)⟩
    by_cases h1 : j.val = 1
    · exact ⟨1,2,by decide,.inl (by simpa [ribEnds,h0,h1] using h)⟩
    · exact ⟨2,0,by decide,.inl (by simpa [ribEnds,h0,h1] using h)⟩

theorem find_rib (D : Subdivision k.graph G) (inside : D.edges ⊆ F) (shape : BaseCase M D F)
    {e : E} (he : e ∈ F) (h : chord D e) :
    ∃ j : M.Rib, G.Joins e (D.branch (M.ribEnds j).1) (D.branch (M.ribEnds j).2) := by
  cases M with
  | cube => exact False.elim h
  | hex =>
    rcases shape.2 e he h with ha|ha
    · exact ⟨⟨1,by decide⟩,ha⟩
    · exact ⟨⟨0,by decide⟩,ha⟩
  | triangle =>
    obtain ⟨h5,⟨C⟩⟩ := shape
    obtain ⟨x,y,hxy,hj|hj⟩ := h
    · have hcover : ∀ a b : Fin 3, a ≠ b → ∃ j : triangle.Rib,
          triangle.ribEnds j = (Six.left a,Six.left b) ∨
          triangle.ribEnds j = (Six.left b,Six.left a) := by decide +kernel
      obtain ⟨j,hj'|hj'⟩ := hcover x y hxy
      · exact ⟨j,by rw [hj']; exact hj⟩
      · exact ⟨j,by rw [hj']; exact hj.symm⟩
    · exact (no_opposite_chord C inside h5 hxy he hj).elim

theorem rib_unique {i j : M.Rib} (D : Subdivision k.graph G) {e : E}
    (hi : G.Joins e (D.branch (M.ribEnds i).1) (D.branch (M.ribEnds i).2))
    (hj : G.Joins e (D.branch (M.ribEnds j).1) (D.branch (M.ribEnds j).2)) : i = j := by
  apply M.ribCode_inj
  rcases hi with h|h <;> rcases hj with g|g <;>
    obtain ⟨a,b⟩ := Prod.mk.inj (h.symm.trans g) <;>
    rw [ribCode,ribCode,D.branch.injective a,D.branch.injective b] <;>
    simp [FiniteRoutes.side,min_comm,max_comm]

end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def rib (j : P.M.Rib) : Option F :=
  if h : ∃ e : F, G.Joins e.val (P.D.branch (P.M.ribEnds j).1) (P.D.branch (P.M.ribEnds j).2)
  then some h.choose else none

theorem rib_iff (j : P.M.Rib) (e : F) :
    P.rib j = some e ↔ G.Joins e.val (P.D.branch (P.M.ribEnds j).1) (P.D.branch (P.M.ribEnds j).2) := by
  rw [rib]
  split
  next h =>
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact h.choose_spec
    · intro he
      apply congrArg some
      apply Subtype.ext
      apply P.simple.2
      rcases he with he|he <;> rw [he]
      · exact h.choose_spec
      · exact h.choose_spec.symm
  next h => exact iff_of_false (by simp) (fun he => h ⟨e,he⟩)

theorem rib_chord {j : P.M.Rib} {e : F} (h : P.rib j = some e) : chord P.D e.val :=
  P.M.rib_of_join P.D j ((P.rib_iff _ _).mp h)

theorem rib_exact (e : F) : (∃ j, P.rib j = some e) ↔ chord P.D e.val := by
  constructor
  · rintro ⟨j,h⟩
    exact P.rib_chord h
  · intro h
    obtain ⟨j,hj⟩ := P.M.find_rib P.D P.inside P.shape e.property h
    exact ⟨_,(P.rib_iff _ _).mpr hj⟩

theorem rib_inj {i j : P.M.Rib} {e : F} (hi : P.rib i = some e) (hj : P.rib j = some e) : i=j :=
  P.M.rib_unique P.D ((P.rib_iff _ _).mp hi) ((P.rib_iff _ _).mp hj)

end Plan
end
end Kuratowski.OnePart
#print axioms Kuratowski.OnePart.Plan.rib_exact
#print axioms Kuratowski.OnePart.Plan.rib_inj
