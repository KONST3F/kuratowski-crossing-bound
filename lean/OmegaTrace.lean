import OmegaFrame
import Kuratowski.QuadraticTrace

/-! Every clean analytic trace in the true component Frame is realized
by a simple original graph path with exact physical edge identities. -/
namespace Kuratowski.CoreBridges.Omega.Trace
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open FrameAdapter LabelContraction Kuratowski.BinaryCycles

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)

abbrev TraceCoord := InsideE X F C ⊕ Foot X F C

def coordinateValue : TraceCoord X F C → E
  | .inl e => e.val.val
  | .inr f => f.edge.val

theorem physical_expand (e : TraceCoord X F C) :
    physical X F C (expandMerged (C:=LabelV X F C) e) = some (coordinateValue X F C e) := by
  cases e <;> rfl

def coordinateEmbed : TraceCoord X F C ↪ E :=
  ⟨coordinateValue X F C,by
    intro e f hef
    have hh := (physical_expand X F C f).trans (congrArg some hef.symm)
    exact (expandMerged (C:=LabelV X F C)).injective
      (real_id_unique X F C (physical_expand X F C e) hh)⟩

variable {a b : FV X F C} (P : (full (frame X F C)).Path a b)

def AllPhysical : Prop := ∀ i : Fin P.length, ∃ e, physical X F C (P.edge i)=some e

def chooseEdge (h : AllPhysical X F C P) (i : Fin P.length) : E := (h i).choose

theorem chooseEdge_ok (h : AllPhysical X F C P) (i : Fin P.length) :
    physical X F C (P.edge i)=some (chooseEdge X F C P h i) := (h i).choose_spec

def lowerPath (h : AllPhysical X F C P) :
    G.Path (value X F C a) (value X F C b) where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans (valueEmbedding X F C)
  edge := ⟨chooseEdge X F C P h,by
    intro i j h'
    have hh := (chooseEdge_ok X F C P h j).trans (congrArg some h'.symm)
    exact P.edge.injective (real_id_unique X F C (chooseEdge_ok X F C P h i) hh)⟩
  first := congrArg (value X F C) P.first
  last := congrArg (value X F C) P.last
  adjacent := fun i => by
    have h' := real_map_joins X F C (chooseEdge_ok X F C P h i)
    rcases P.adjacent i with he|he <;> rw [he] at h'
    · exact h'
    · exact h'.symm

theorem lowerPath_mem (h : AllPhysical X F C P) (e : E) :
    e∈(lowerPath X F C P h).edges ↔
      ∃ j∈P.edges, physical X F C j=some e := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := ((lowerPath X F C P h).mem_edges e).mp he
    exact ⟨P.edge i,(P.mem_edges _).mpr ⟨i,rfl⟩,
      (chooseEdge_ok X F C P h i).trans (congrArg some hi)⟩
  · rintro ⟨j,hj,hje⟩
    obtain ⟨i,rfl⟩ := (P.mem_edges j).mp hj
    exact ((lowerPath X F C P h).mem_edges e).mpr ⟨i,Option.some.inj
      ((chooseEdge_ok X F C P h i).symm.trans hje)⟩

theorem lowerPath_exact (S : Finset (TraceCoord X F C))
    (hS : P.edges=S.map (expandMerged (C:=LabelV X F C))) :
    ∃ h : AllPhysical X F C P,
      (lowerPath X F C P h).edges=S.map (coordinateEmbed X F C) := by
  have hh (i : Fin P.length) : P.edge i∈S.map (expandMerged (C:=LabelV X F C)) := by
    rw [← hS]
    exact (P.mem_edges _).mpr ⟨i,rfl⟩
  have hp : AllPhysical X F C P := by
    intro i
    obtain ⟨t,ht,hte⟩ := Finset.mem_map.mp (hh i)
    exact ⟨coordinateValue X F C t,hte ▸ physical_expand X F C t⟩
  refine ⟨hp,?_⟩
  ext e
  rw [lowerPath_mem,hS,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,hje⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨t,ht,Option.some.inj ((physical_expand X F C t).symm.trans hje)⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨expandMerged t,Finset.mem_map.mpr ⟨t,ht,rfl⟩,physical_expand X F C t⟩

theorem lowerPath_piece (chord : E → Prop) (h : AllPhysical X F C P) :
    (lowerPath X F C P h).edges ⊆ pieceEdges X F chord (.outside C) := by
  intro e he
  obtain ⟨j,_,hj⟩ := (lowerPath_mem X F C P h e).mp he
  exact real_id_on_piece X F C chord hj

/-- Apply analytic C3 clean-trace witnesses to the original graph, not an
opaque auxiliary graph. The original path has true labels at its ends,
all interior vertices in the component, and exactly the displayed edge
set. The virtual clique contributes no edge IDs. -/
theorem cleanTrace_realization (chord : E → Prop)
    {z : TraceCoord X F C → ZMod 2} (hz : z ∈ CleanTrace (frame X F C)) :
    ∃ (s t : LabelV X F C) (P : G.Path s.val t.val) (S : Finset (TraceCoord X F C)),
      z=indicator S ∧ P.edges=S.map (coordinateEmbed X F C) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧
      ∀ x, P.Interior x → BelongsTo X F C x := by
  obtain ⟨s,t,Q,S,hQ,hEq,rfl⟩ := hz
  obtain ⟨hP,hSet⟩ := lowerPath_exact X F C Q S hEq
  let R := lowerPath X F C Q hP
  refine ⟨s,t,R,S,?_,hSet,lowerPath_piece X F C Q chord hP,?_⟩
  · funext i
    by_cases hi : i∈S <;> simp [indicator,hi]
  intro x hx
  obtain ⟨i,hi,hj,he⟩ := hx
  change Fin (Q.length+1) at i
  have hI : Q.Interior (Q.vertex i) := ⟨i,hi,hj,rfl⟩
  obtain ⟨u,hu⟩ := hQ _ hI
  change value X F C (Q.vertex i)=x at he
  rw [hu] at he
  have hh : BelongsTo X F C u.val.val := ⟨u.val.property,u.property⟩
  exact he ▸ hh



theorem coordinate_rep (chord : E → Prop) {e : E}
    (h : e∈pieceEdges X F chord (.outside C)) :
    ∃ c : TraceCoord X F C, coordinateValue X F C c=e := by
  obtain ⟨i,hi⟩ := real_id_rep X F C chord h
  rcases i with t|t
  · exact ⟨.inl t,Option.some.inj hi⟩
  · rcases t with f|t
    · exact ⟨.inr f,Option.some.inj hi⟩
    · contradiction

section LiftBack
variable {s t : LabelV X F C} (Q : G.Path s.val t.val)

def liftVertex (hV : ∀ x, Q.Interior x → BelongsTo X F C x)
    (i : Fin (Q.length+1)) : FV X F C :=
  if hi : i=0 then .inr s
  else if hj : i=Fin.last Q.length then .inr t
  else .inl (insideVertex X F C (Q.vertex i) (hV _ ⟨i,hi,hj,rfl⟩))

omit [LinearOrder V] in
theorem liftVertex_value (hV : ∀ x, Q.Interior x → BelongsTo X F C x)
    (i : Fin (Q.length+1)) : value X F C (liftVertex X F C Q hV i)=Q.vertex i := by
  unfold liftVertex
  split
  · rename_i h
    rw [h,Q.first]
    rfl
  · split
    · rename_i h
      rw [h,Q.last]
      rfl
    · rfl

omit [LinearOrder V] in
theorem liftVertex_inj (hV : ∀ x, Q.Interior x → BelongsTo X F C x) :
    Function.Injective (liftVertex X F C Q hV) := by
  intro i j hh
  exact Q.vertex.injective ((liftVertex_value X F C Q hV i).symm.trans
    ((congrArg (value X F C) hh).trans (liftVertex_value X F C Q hV j)))

def liftCoordinate (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C))
    (i : Fin Q.length) : TraceCoord X F C :=
  (coordinate_rep X F C chord (hE ((Q.mem_edges _).mpr ⟨i,rfl⟩))).choose

theorem liftCoordinate_value (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C))
    (i : Fin Q.length) : coordinateValue X F C (liftCoordinate X F C Q chord hE i)=Q.edge i :=
  (coordinate_rep X F C chord (hE ((Q.mem_edges _).mpr ⟨i,rfl⟩))).choose_spec

theorem liftCoordinate_inj (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C)) :
    Function.Injective (liftCoordinate X F C Q chord hE) := by
  intro i j hh
  exact Q.edge.injective ((liftCoordinate_value X F C Q chord hE i).symm.trans
    ((congrArg (coordinateValue X F C) hh).trans (liftCoordinate_value X F C Q chord hE j)))

def liftCoordinateSet (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C)) :
    Finset (TraceCoord X F C) :=
  Finset.univ.map ⟨liftCoordinate X F C Q chord hE,liftCoordinate_inj X F C Q chord hE⟩

def liftPath (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C))
    (hV : ∀ x, Q.Interior x → BelongsTo X F C x) :
    (full (frame X F C)).Path (.inr s) (.inr t) where
  length := Q.length
  positive := Q.positive
  vertex := ⟨liftVertex X F C Q hV,liftVertex_inj X F C Q hV⟩
  edge := (⟨liftCoordinate X F C Q chord hE,liftCoordinate_inj X F C Q chord hE⟩ :
    Fin Q.length ↪ TraceCoord X F C).trans (expandMerged (C:=LabelV X F C))
  first := by change liftVertex X F C Q hV 0=.inr s; rw [liftVertex,dite_eq_left rfl]
  last := by
    change liftVertex X F C Q hV (Fin.last Q.length)=.inr t
    have hh : Fin.last Q.length ≠ 0 := fun h =>
      (Nat.ne_of_gt Q.positive) (congrArg Fin.val h)
    rw [liftVertex,dite_eq_right hh,dite_eq_left rfl]
  adjacent := fun i => by
    have hJ : G.Joins (Q.edge i) (value X F C (liftVertex X F C Q hV i.castSucc))
        (value X F C (liftVertex X F C Q hV i.succ)) := by
      rw [liftVertex_value,liftVertex_value]
      exact Q.adjacent i
    obtain ⟨e,he,hJ⟩ := lift_real_join X F C chord (hE ((Q.mem_edges _).mpr ⟨i,rfl⟩)) hJ
    have hphys := physical_expand X F C (liftCoordinate X F C Q chord hE i)
    rw [liftCoordinate_value] at hphys
    have hh := real_id_unique X F C hphys he
    exact hh.symm ▸ hJ

theorem liftPath_edges (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C))
    (hV : ∀ x, Q.Interior x → BelongsTo X F C x) :
    (liftPath X F C Q chord hE hV).edges =
      (liftCoordinateSet X F C Q chord hE).map (expandMerged (C:=LabelV X F C)) := by
  simp [liftPath,Graph.Path.edges,liftCoordinateSet,Finset.map_map]

theorem liftCoordinateSet_exact (chord : E → Prop) (hE : Q.edges⊆pieceEdges X F chord (.outside C)) :
    (liftCoordinateSet X F C Q chord hE).map (coordinateEmbed X F C) = Q.edges := by
  ext e
  rw [liftCoordinateSet,Finset.map_map,Finset.mem_map,Q.mem_edges]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(liftCoordinate_value X F C Q chord hE i).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,(liftCoordinate_value X F C Q chord hE i).trans hi⟩

theorem actual_path_to_cleanTrace (chord : E → Prop)
    (hE : Q.edges⊆pieceEdges X F chord (.outside C))
    (hV : ∀ x, Q.Interior x → BelongsTo X F C x) :
    ∃ S : Finset (TraceCoord X F C), indicator S∈CleanTrace (frame X F C) ∧
      S.map (coordinateEmbed X F C)=Q.edges := by
  let S := liftCoordinateSet X F C Q chord hE
  refine ⟨S,?_,liftCoordinateSet_exact X F C Q chord hE⟩
  refine ⟨s,t,liftPath X F C Q chord hE hV,S,?_,liftPath_edges X F C Q chord hE hV,?_⟩
  · rintro x ⟨i,hi,hj,he⟩
    change Fin (Q.length+1) at i
    change i ≠ Fin.last Q.length at hj
    change liftVertex X F C Q hV i=x at he
    rw [liftVertex,dite_eq_right hi,dite_eq_right hj] at he
    exact ⟨_,he.symm⟩
  · funext i
    by_cases hi : i∈S <;> simp [indicator,hi]

end LiftBack

namespace NativeDeletion

variable {V₀ : Type u} {E₀ : Type v} {G₀ : Graph V₀ E₀}

def ConnectedByPaths (G₀ : Graph V₀ E₀) (F : Finset E₀) : Prop :=
  ∀ S : Finset V₀, S.card ≤ 2 → ∀ u v : V₀, u ≠ v → u ∉ S → v ∉ S →
    ∃ P : G₀.Path u v, P.edges ⊆ F ∧ ∀ i, P.vertex i ∉ S

theorem connectedAfterTwo {F : Finset E₀} (h : ConnectedByPaths G₀ F) :
    ConnectedAfterTwo G₀ F := by
  intro S hs u v hu hv
  by_cases he : u=v
  · subst v
    exact .refl _
  · obtain ⟨P,hP,hV⟩ := h S hs u v he hu hv
    exact P.eqvgen_vertex (DeletedAdj G₀ F S) (fun i =>
      ⟨hV _,hV _,P.edge i,hP ((P.mem_edges _).mpr ⟨i,rfl⟩),P.adjacent i⟩)

end NativeDeletion


end
end Kuratowski.CoreBridges.Omega.Trace
