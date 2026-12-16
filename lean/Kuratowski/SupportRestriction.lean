import Kuratowski.SupportCuts

/-!
Pass from a graph with inactive edge names and possibly isolated vertices
to its incident-vertex, active-edge graph. No choice of coordinates or
pictures is involved in pushing an actual subdivision into the ambient
graph; its entire edge-set weight is preserved.
-/
namespace Kuratowski.SupportCuts
open Classical CoreBridges
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

abbrev Vert (G : Graph V E) (F : Finset E) := {v : V // Touch G F v}

def vertInc (G : Graph V E) (F : Finset E) : Vert G F ↪ V :=
  Function.Embedding.subtype (Touch G F)

def edgeInc (F : Finset E) : F ↪ E :=
  Function.Embedding.subtype (fun e => e∈F)

def native (G : Graph V E) (F : Finset E) : Graph (Vert G F) F where
  ends e := (⟨(G.ends e.val).1,e.val,e.property,.inl rfl⟩,
    ⟨(G.ends e.val).2,e.val,e.property,.inr rfl⟩)

def SimpleOn (G : Graph V E) (F : Finset E) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, G.Parallel a b → a=b

theorem native_simple (hG : G.Loopless) (hs : SimpleOn G F) : (native G F).IsSimple := by
  constructor
  · intro e h
    exact hG e.val (congrArg Subtype.val h)
  · intro e f hef
    apply Subtype.ext
    apply hs e.val e.property f.val f.property
    exact hef.elim (fun h => Or.inl (congrArg (Prod.map Subtype.val Subtype.val) h))
      (fun h => Or.inr (congrArg (Prod.map Subtype.val Subtype.val) h))

theorem native_joins (e : F) (a b : Vert G F) :
    (native G F).Joins e a b ↔ G.Joins e.val a.val b.val := by
  constructor
  · intro h
    exact h.elim (fun he => Or.inl (congrArg (Prod.map Subtype.val Subtype.val) he))
      (fun he => Or.inr (congrArg (Prod.map Subtype.val Subtype.val) he))
  · rintro (h|h)
    · exact .inl (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    · exact .inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

theorem mem_mapped (S : Finset (Vert G F)) (a : Vert G F) :
    a.val ∈ S.map (vertInc G F) ↔ a ∈ S := by
  exact Finset.mem_map' (vertInc G F)

private theorem reach_native (S : Finset (Vert G F)) {x y : V}
    (h : Relation.EqvGen (DeletedAdj G F (S.map (vertInc G F))) x y) :
    (Touch G F x ↔ Touch G F y) ∧
    ∀ hx : Touch G F x, ∀ hy : Touch G F y,
      Relation.EqvGen (DeletedAdj (native G F) Finset.univ S) ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | rel a b h =>
    obtain ⟨ha,hb,e,he,hj⟩ := h
    exact ⟨⟨fun _ => ⟨e,he,hj.incident_right⟩,fun _ => ⟨e,he,hj.incident_left⟩⟩,
      fun hx hy => .rel _ _ ⟨fun h => ha ((mem_mapped S ⟨a,hx⟩).mpr h),
        fun h => hb ((mem_mapped S ⟨b,hy⟩).mpr h),⟨e,he⟩,Finset.mem_univ _,
        (native_joins _ _ _).mpr hj⟩⟩
  | refl => exact ⟨Iff.rfl,fun _ _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun hx hy => .symm _ _ (ih.2 hy hx)⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1,fun hx hz => .trans _ _ _ (ih.2 hx (ih.1.mp hx))
      (ih'.2 (ih.1.mp hx) hz)⟩

theorem native_connected (hc : ActiveThree G F) :
    ConnectedAfterTwo (native G F) Finset.univ := by
  intro S hs a b ha hb
  have H := hc (S.map (vertInc G F)) (by simpa) a.val b.val a.property b.property
    (fun h => ha ((mem_mapped S a).mp h)) (fun h => hb ((mem_mapped S b).mp h))
  exact (reach_native S H).2 a.property b.property

def ambientPath {a b : Vert G F} (P : (native G F).Path a b) : G.Path a.val b.val where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans (vertInc G F)
  edge := P.edge.trans (edgeInc F)
  first := congrArg Subtype.val P.first
  last := congrArg Subtype.val P.last
  adjacent := fun i => (native_joins _ _ _).mp (P.adjacent i)

theorem ambientPath_edges {a b : Vert G F} (P : (native G F).Path a b) :
    (ambientPath P).edges = P.edges.map (edgeInc F) := by
  rw [Graph.Path.edges,Graph.Path.edges,Finset.map_map]
  rfl

theorem ambientPath_interior {a b : Vert G F} (P : (native G F).Path a b) (x : V) :
    (ambientPath P).Interior x ↔ ∃ v : Vert G F, v.val=x ∧ P.Interior v := by
  constructor
  · rintro ⟨i,hi,hl,hx⟩
    exact ⟨P.vertex i,hx,i,hi,hl,rfl⟩
  · rintro ⟨v,rfl,i,hi,hl,hx⟩
    exact ⟨i,hi,hl,congrArg Subtype.val hx⟩

def ambientSubdivision {k : Kind} (X : Subdivision k.graph (native G F)) :
    Subdivision k.graph G where
  branch := X.branch.trans (vertInc G F)
  wire := fun j => ambientPath (X.wire j)
  interior_avoids_branch := by
    intro j b h
    obtain ⟨v,hv,hi⟩ := (ambientPath_interior _ _).mp h
    have hh : v = X.branch b := Subtype.ext hv
    exact X.interior_avoids_branch j b (hh ▸ hi)
  internal_disjoint := by
    intro j l h x hx hy
    obtain ⟨v,hv,hi⟩ := (ambientPath_interior _ _).mp hx
    obtain ⟨w,hw,hj⟩ := (ambientPath_interior _ _).mp hy
    have he : w=v := Subtype.ext (hw.trans hv.symm)
    exact X.internal_disjoint j l h v hi (he ▸ hj)
  edge_disjoint := by
    intro j l h
    rw [ambientPath_edges,ambientPath_edges,Finset.disjoint_map]
    exact X.edge_disjoint j l h

theorem ambientSubdivision_edges {k : Kind} (X : Subdivision k.graph (native G F)) :
    (ambientSubdivision X).edges = X.edges.map (edgeInc F) := by
  ext e
  constructor
  · intro h
    obtain ⟨j,hj⟩ := ((ambientSubdivision X).mem_edges e).mp h
    change e ∈ (ambientPath (X.wire j)).edges at hj
    rw [ambientPath_edges] at hj
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨f,(X.mem_edges f).mpr ⟨j,hf⟩,rfl⟩
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨j,hj⟩ := (X.mem_edges f).mp hf
    apply ((ambientSubdivision X).mem_edges _).mpr
    refine ⟨j,?_⟩
    change edgeInc F f ∈ (ambientPath (X.wire j)).edges
    rw [ambientPath_edges]
    exact Finset.mem_map.mpr ⟨f,hj,rfl⟩

theorem native_mass_le [Fintype E] (G : Graph V E) (F : Finset E) (w : E → ℕ) :
    weightedCount (native G F) (fun e => w e.val) Finset.univ ≤ weightedCount G w F := by
  let S := kuratowskiSets (native G F) Finset.univ
  let emb : Finset F ↪ Finset E := ⟨Finset.map (edgeInc F),Finset.map_injective _⟩
  have hm : S.map emb ⊆ kuratowskiSets G F := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨_,k,X,rfl⟩ := (mem_kuratowskiSets _ _ _).mp hU
    refine (mem_kuratowskiSets _ _ _).mpr ⟨?_,k,ambientSubdivision X,ambientSubdivision_edges X⟩
    intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp he
    exact f.property
  have hs : (∑ T ∈ S.map emb, edgeMass w T) ≤ weightedCount G w F :=
    Finset.sum_le_sum_of_subset hm
  rw [Finset.sum_map] at hs
  refine Eq.trans_le ?_ hs
  apply Finset.sum_congr rfl
  intro T _
  change (∏ e ∈ T, w e.val) = ∏ e ∈ T.map (edgeInc F), w e
  rw [Finset.prod_map]
  rfl

#print axioms native_connected
#print axioms native_mass_le
end
end Kuratowski.SupportCuts
