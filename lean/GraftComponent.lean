import GraftRooted
import ResumeGeometryGround

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)

abbrev ComToken (C : P.Com) :=
  RootedNotch.Token (P.tree C) (S:=PhysicalStub P.D F C (P.tree C) (P.a C))

abbrev GraftDart (α : Type) := α ⊕ Σ C : P.Com, P.ComToken C

def insideInk (α : Type) (C : P.Com) : P.ComToken C ↪ P.GraftDart α :=
  ⟨fun x => .inr ⟨C,x⟩,fun _ _ h => by
    have he := Sum.inr.inj h
    cases he
    rfl⟩

def componentStem (C : P.Com) : Stem (P.ComToken C) :=
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  (Stem.fromRooted (P.tree C) _ _ (activeNotch P.D F C (P.tree C) (P.a C) P.simple.1)).redEq

theorem component_connected (C : P.Com) :
    SpanningExtraction.Connected (P.componentStem C).vs (P.componentStem C).ps := by
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  exact rooted_connected (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
    (rootOwner P.D F C (P.a C))

theorem component_live (C : P.Com) : ∀ u ∈ (P.componentStem C).vs, u ≠ [] := by
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  exact RootedNotch.book_nonempty (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
    (rootOwner P.D F C (P.a C))

variable {J α S : Type} [DecidableEq α]

def Ground.surface (Q : Ground P J α S) : Surface α :=
  ⟨Q.vs,Q.fs,Q.ps,Q.clean,Q.live,Q.faces,Q.connected,Q.distinct,
    fun p h => by
      have ha := Q.present _ (List.mem_flatMap.mpr ⟨p,h,List.mem_cons_self⟩)
      have hb := Q.present _ (List.mem_flatMap.mpr ⟨p,h,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
      exact ⟨ha,hb,fun he => (Q.attached p h).1 (congrArg Q.owner he)⟩,
    Q.trace,Q.euler⟩

def Ground.liftSurface (Q : Ground P J α S) : Surface (P.GraftDart α) :=
  (Q.surface P).map Function.Embedding.inl

def Ground.attachment (Q : Ground P J α S) (C : P.Com) : Attachment (P.GraftDart α) where
  anchor := .inl (Q.anchor C)
  tree := (P.componentStem C).map (P.insideInk α C)
  conn := connected_map (P.insideInk α C) (P.component_connected C)
  live := (P.componentStem C).map_live (P.insideInk α C) (P.component_live C)

theorem Ground.attach_surface (Q : Ground P J α S) (cs : List P.Com) (hcs : cs.Nodup) :
    ∃ B : Surface (P.GraftDart α),
      B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs) ∧
      B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList) ∧
      B.fs = cs.foldl (fun fs C => (Q.attachment P C).inlay fs) (Q.liftSurface P).fs := by
  let L := cs.map (Q.attachment P)
  have h₁ : (L.map Attachment.anchor).Nodup := by
    simp only [L,List.map_map]
    exact hcs.map (Sum.inl_injective.comp Q.anchors_unique)
  have h₂ : ∀ a ∈ L, a.anchor ∈ (Q.liftSurface P).vs.flatten ∧
      a.anchor ∉ pairedDarts (Q.liftSurface P).ps := by
    intro a ha
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp ha
    constructor
    · change Sum.inl (Q.anchor C) ∈ (Q.vs.map (List.map Sum.inl)).flatten
      rw [flatten_map]
      exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,Q.complete _,rfl⟩
        |> Q.census.mem_iff.mpr ∘ List.mem_append_left _,Q.anchored C⟩)
    · change Sum.inl (Q.anchor C) ∉ pairedDarts (Q.ps.map (pairMap Sum.inl))
      rw [pairedDarts_map]
      exact fun h => Q.unpaid C ((List.mem_map_of_injective Sum.inl_injective).mp h)
  have h₃ : ∀ a ∈ L, List.Disjoint (Q.liftSurface P).vs.flatten a.tree.vs.flatten := by
    intro a ha x hx hy
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp ha
    change x∈(Q.vs.map (List.map Sum.inl)).flatten at hx
    change x∈(((P.componentStem C).vs).map (List.map (P.insideInk α C))).flatten at hy
    rw [flatten_map] at hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,_,h⟩ := List.mem_map.mp hy
    cases h
  have h₄ : L.Pairwise (fun a b => List.Disjoint a.tree.vs.flatten b.tree.vs.flatten) := by
    rw [List.pairwise_map]
    apply hcs.imp
    intro A B h a ha hb
    change a∈(((P.componentStem A).vs).map (List.map (P.insideInk α A))).flatten at ha
    change a∈(((P.componentStem B).vs).map (List.map (P.insideInk α B))).flatten at hb
    rw [flatten_map] at ha hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,he⟩ := List.mem_map.mp hb
    exact h ((congrArg Sigma.fst (Sum.inr.inj he)).symm)
  obtain ⟨H,hv,he,hf⟩ := (Q.liftSurface P).graft_many L h₁ h₂ h₃ h₄
  refine ⟨H,?_⟩
  simpa only [L,List.flatMap_map,Function.comp_def,List.foldl_map] using
    And.intro hv (And.intro he hf)

end
end Kuratowski.OnePart.Plan
