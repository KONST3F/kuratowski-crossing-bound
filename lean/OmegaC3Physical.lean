import OmegaC3

/-! Literal matrix coordinates on the original piece's physical edge IDs. -/
namespace Kuratowski.CoreBridges.Omega.Trace
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open FrameAdapter LabelContraction BinaryCycles

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)
variable (chord : E → Prop)

abbrev PhysicalId := ↥(pieceEdges X F chord (.outside C))

def coordinateEquiv : TraceCoord X F C ≃ PhysicalId X F C chord :=
  Equiv.ofBijective
    (fun j => ⟨coordinateValue X F C j,real_id_on_piece X F C chord (physical_expand X F C j)⟩) (by
      constructor
      · intro a b h
        exact (coordinateEmbed X F C).injective (congrArg Subtype.val h)
      · intro j
        obtain ⟨a,ha⟩ := coordinate_rep X F C chord j.2
        exact ⟨a,Subtype.ext ha⟩)

theorem coordinateEquiv_exact (j : PhysicalId X F C chord) :
    coordinateEmbed X F C ((coordinateEquiv X F C chord).symm j)=j.1 :=
  congrArg Subtype.val ((coordinateEquiv X F C chord).apply_symm_apply j)

def physicalVector (z : TraceCoord X F C → F₂) : PhysicalId X F C chord → F₂ :=
  fun i => z ((coordinateEquiv X F C chord).symm i)

def physicalMatrices : GramMat (TraceCoord X F C) →ₗ[F₂] GramMat (PhysicalId X F C chord) where
  toFun M i j := M ((coordinateEquiv X F C chord).symm i) ((coordinateEquiv X F C chord).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This predicate has no auxiliary coordinate, virtual edge or component
compression. The vector is literally indexed by physical edges of the piece. -/
def PhysicalClean : Set (PhysicalId X F C chord → F₂) :=
  {z | ∃ (s t : LabelV X F C) (P : G.Path s.val t.val), s≠t ∧
    P.edges⊆pieceEdges X F chord (.outside C) ∧ (∀ x,P.Interior x → BelongsTo X F C x) ∧
    (∀ i,z i=indicator P.edges i.val)}

theorem physical_mem_iff {S : Finset (TraceCoord X F C)} {P : Finset E}
    (h : P=S.map (coordinateEmbed X F C)) (i : PhysicalId X F C chord) :
    (coordinateEquiv X F C chord).symm i∈S ↔ i.val∈P := by
  rw [h,←coordinateEquiv_exact X F C chord i]
  exact (Finset.mem_map' _).symm

theorem physical_vector_exact {S : Finset (TraceCoord X F C)} {P : Finset E}
    (h : P=S.map (coordinateEmbed X F C)) (i : PhysicalId X F C chord) :
    physicalVector X F C chord (indicator S) i=indicator P i.val := by
  have hh := physical_mem_iff X F C chord h i
  unfold physicalVector indicator
  by_cases hs : (coordinateEquiv X F C chord).symm i∈S
  · rw [ite_eq_left hs,ite_eq_left (hh.mp hs)]
  · rw [ite_eq_right hs,ite_eq_right (fun k => hs (hh.mpr k))]

theorem physical_clean_eq :
    physicalVector X F C chord '' NativeClean X F C chord = PhysicalClean X F C chord := by
  ext z
  constructor
  · rintro ⟨w,⟨s,t,Q,S,hne,rfl,hQ,hE,hV⟩,rfl⟩
    exact ⟨s,t,Q,hne,hE,hV,physical_vector_exact X F C chord hQ⟩
  · rintro ⟨s,t,Q,hne,hE,hV,hZ⟩
    obtain ⟨S,hS,hQ⟩ := actual_path_to_cleanTrace X F C Q chord hE hV
    refine ⟨indicator S,(native_clean_iff X F C chord).mpr ?_,?_⟩
    · convert hS
    · funext i
      exact (physical_vector_exact X F C chord hQ.symm i).trans (hZ i).symm

theorem omega_literal_edge_gram
    (hConn : ConnectedAfterTwo G F) (hG : G.IsSimple) :
    let := feetFintype X F C
    let : Fintype (InsideV X F C) := Fintype.ofFinite _
    let : Fintype (InsideE X F C) := Fintype.ofFinite _
    Submodule.span F₂ (PortCoordinates.square '' PhysicalClean X F C chord) =
      (C3Target (frame X F C)).map (physicalMatrices X F C chord) := by
  let := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  change Submodule.span F₂ (PortCoordinates.square '' PhysicalClean X F C chord) =
    (C3Target (frame X F C)).map (physicalMatrices X F C chord)
  rw [←omega_native_gram X F C chord hConn hG,Submodule.map_span,←physical_clean_eq]
  congr 1
  ext M
  constructor
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨PortCoordinates.square w,⟨w,hw,rfl⟩,rfl⟩
  · rintro ⟨N,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨physicalVector X F C chord z,⟨z,hz,rfl⟩,rfl⟩

#print axioms coordinateEquiv
#print axioms omega_literal_edge_gram
end
end Kuratowski.CoreBridges.Omega.Trace
