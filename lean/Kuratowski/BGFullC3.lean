import Kuratowski.BGTripodGram

/-! Fully assembled C3 over an arbitrary finite ambient marked graph. -/
namespace Kuratowski.LabelContraction
open UnitRouting.Stage
open scoped Classical
universe u v w z
noncomputable section
set_option maxHeartbeats 1300000
variable {U : Type u} {C : Type v} {E : Type w} {F : Type z}
variable [LinearOrder C] [Fintype U] [Fintype C] [Fintype E] [Fintype F]
variable (D : Frame U C E F)

/-- Every admissible binary symmetric matrix is a span of squares of actual
clean traces between distinct labels. The full graph is three-vertex-connected,
the interior graph connected, and there is at least one interior vertex. -/
theorem c3_full (hG : (full D).IsSimple) (hc : FullConnection D)
    (hu : ∀ a b : U,a≠b → Nonempty (D.inside.Path a b))
    (r : U) (hC : 3≤Fintype.card C) :
    C3Gram D = C3Target D := by
  let L : LinearOrder (U⊕C) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let : LinearOrder (U⊕C) := L
  let : DecidableEq (U⊕C) := L.toDecidableEq
  let : Fintype (FullEdge (C:=C) (E:=E) (F:=F)) := Fintype.ofFinite _
  have hR : 3≤(ambientLabels (U:=U) (C:=C)).card := by
    rw [ambientLabels,Finset.card_map,Finset.card_univ]
    exact hC
  exact ambient_gram_from_tripods D hG hc hu r hC
    (nativeTripodGramGate (ambient_complete D) hR labelSet_disjoint)

#print axioms c3_full
end
end Kuratowski.LabelContraction
