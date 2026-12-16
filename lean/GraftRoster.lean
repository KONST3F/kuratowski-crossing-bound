import GraftComponentAddress

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.PlanarizationSeed Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S : Type} [DecidableEq α]

def componentWords (C : P.Com) : InsideV P.D F C → List (P.ComToken C) :=
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (PhysicalStub P.D F C (P.tree C) (P.a C)) := Fintype.ofFinite _
  RootedNotch.word (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C)) (rootOwner P.D F C (P.a C))

def componentNodes (C : P.Com) : List (InsideV P.D F C) :=
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  Finset.univ.toList

theorem componentNodes_all (C : P.Com) (v : InsideV P.D F C) :
    v ∈ P.componentNodes C := by simp [componentNodes]

theorem componentStem_vs (C : P.Com) :
    (P.componentStem C).vs = (P.componentNodes C).map (P.componentWords C) := rfl

def Ground.allMouth (Q : Ground P J α S) (v : V) : List (P.GraftDart α) :=
  if h : OnCore P.D v then (Q.mouth ⟨v,h⟩).map Sum.inl
  else
    let x : Off P.D := ⟨v,h⟩
    let C := component P.D F x
    (P.componentWords C ⟨x,rfl⟩).map (P.insideInk α C)

theorem Ground.allMouth_core (Q : Ground P J α S) (v : On P.D) :
    Q.allMouth P v.val = (Q.mouth v).map Sum.inl := by
  simp [Ground.allMouth,v.property]

theorem Ground.allMouth_inside (Q : Ground P J α S) (C : P.Com) (v : InsideV P.D F C) :
    Q.allMouth P v.val.val = (P.componentWords C v).map (P.insideInk α C) := by
  obtain ⟨⟨u,hu⟩,rfl⟩ := v
  simp [Ground.allMouth,hu]

def Ground.allJoints (Q : Ground P J α S) : FaceBook (P.GraftDart α) :=
  Q.records.map (fun j => (Q.joints j).map Sum.inl)

def Ground.allNodes (Q : Ground P J α S) (cs : List P.Com) : List V :=
  Q.nodes.map Subtype.val ++ cs.flatMap (fun C => (P.componentNodes C).map (fun v => v.val.val))

theorem Ground.allNodes_all (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (v : V) : v ∈ Q.allNodes P cs := by
  by_cases hv : OnCore P.D v
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨v,hv⟩,Q.complete _,rfl⟩)
  · let x : Off P.D := ⟨v,hv⟩
    let C := component P.D F x
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨C,hc C,
      List.mem_map.mpr ⟨⟨x,rfl⟩,P.componentNodes_all C _,rfl⟩⟩)

def Ground.roster (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C∈cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs)) :
    Roster B.vs V where
  nodes := Q.allNodes P cs
  complete v := Q.allNodes_all P cs hc v
  mouth := Q.allMouth P
  bends := []
  joints := Q.allJoints P
  census := by
    have H := Q.census.map (List.map (Sum.inl : α → P.GraftDart α))
    change (Q.liftSurface P).vs.Perm _ at H
    rw [List.map_append,List.map_map,List.map_map] at H
    have old :
        (Q.liftSurface P).vs.Perm ((Q.nodes.map Subtype.val).map (Q.allMouth P) ++ Q.allJoints P) := by
      rw [List.map_map]
      exact H.trans (List.Perm.of_eq (by
        unfold Ground.allJoints
        congr 1
        apply List.map_congr_left
        intro v _
        exact (Q.allMouth_core P v).symm))
    have new (C : P.Com) :
        (Q.attachment P C).tree.vs =
          ((P.componentNodes C).map (fun v => v.val.val)).map (Q.allMouth P) := by
      change ((P.componentStem C).vs.map (List.map (P.insideInk α C))) = _
      rw [P.componentStem_vs,List.map_map,List.map_map]
      apply List.map_congr_left
      intro v _
      exact (Q.allMouth_inside P C v).symm
    rw [hv,Ground.allNodes,List.map_append,List.map_flatMap]
    simp only [List.append_nil]
    have K := old.append_right (cs.flatMap (fun C => (Q.attachment P C).tree.vs))
    have e : cs.flatMap (fun C => (Q.attachment P C).tree.vs) =
        cs.flatMap (fun a => List.map (Q.allMouth P) (List.map (fun v => v.val.val) (P.componentNodes a))) := by
      apply List.flatMap_congr
      intro C _
      exact new C
    rw [e] at K ⊢
    apply K.trans
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    abel

end
end Kuratowski.OnePart.Plan
