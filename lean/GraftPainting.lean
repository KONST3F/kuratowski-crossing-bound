import GraftRoster
import Kuratowski.GraftInterior

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.PlanarizationSeed Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S : Type} [DecidableEq α]

def Ground.allColour (Q : Ground P J α S) : P.GraftDart α → Option F
  | .inl a => Q.colour a
  | .inr ⟨C,x⟩ => P.tokenColour C x

def Ground.allOwner (Q : Ground P J α S) : P.GraftDart α → V ⊕ J
  | .inl a => Q.owner a
  | .inr ⟨C,x⟩ => .inl (P.tokenVertex C x)

theorem Ground.inscription (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs)) :
    Inscription G F (Q.allColour P) (Q.roster P cs hc B hv) where
  mouth v e := by
    change TaggedVertices.hits F (Q.allColour P) e (Q.allMouth P v) = _
    by_cases h : OnCore P.D v
    · rw [Q.allMouth_core P ⟨v,h⟩,TaggedVertices.hits,List.map_map]
      change TaggedVertices.hits F Q.colour e (Q.mouth ⟨v,h⟩) = _
      refine (Q.hits ⟨v,h⟩ e).trans ?_
      by_cases h₁ : (G.ends e.val).1=v <;> by_cases h₂ : (G.ends e.val).2=v <;> simp [h₁,h₂]
    · let u : Off P.D := ⟨v,h⟩
      let C := component P.D F u
      let v' : InsideV P.D F C := ⟨u,rfl⟩
      change TaggedVertices.hits F (Q.allColour P) e (Q.allMouth P v'.val.val) = _
      rw [Q.allMouth_inside P C v',TaggedVertices.hits,List.map_map]
      let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
      let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
      let : Fintype (Foot P.D F C) := feetFintype P.D F C
      let : Fintype (P.Stubs C) := Fintype.ofFinite _
      change TaggedVertices.hits F (P.tokenColour C) e (P.componentWords C v') = _
      refine (P.token_hits C v' e).trans ?_
      by_cases h₁ : (G.ends e.val).1=v <;> by_cases h₂ : (G.ends e.val).2=v <;> simp [v',u,h₁,h₂]
  bend _ h := (List.not_mem_nil h).elim
  joints u hu := by
    change u ∈ Q.allJoints P at hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    unfold Alternating
    rw [List.map_map]
    exact Q.turns j

theorem Ground.seated_allMouth (Q : Ground P J α S) (v : V)
    (d : P.GraftDart α) (hd : d ∈ Q.allMouth P v) : Q.allOwner P d = .inl v := by
  by_cases h : OnCore P.D v
  · rw [Q.allMouth_core P ⟨v,h⟩] at hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact Q.seated ⟨v,h⟩ a ha
  · let u : Off P.D := ⟨v,h⟩
    let C := component P.D F u
    let v' : InsideV P.D F C := ⟨u,rfl⟩
    change d ∈ Q.allMouth P v'.val.val at hd
    rw [Q.allMouth_inside P C v'] at hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
    let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
    let : Fintype (Foot P.D F C) := feetFintype P.D F C
    let : Fintype (P.Stubs C) := Fintype.ofFinite _
    exact congrArg (fun x : InsideV P.D F C => Sum.inl (β:=J) x.val.val)
      ((RootedNotch.mem_word _ _ _ _ _).mp ha)

theorem Ground.seated_all (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs)) :
    ∀ u ∈ B.vs, ∀ x∈u, ∀ y∈u, Q.allOwner P x = Q.allOwner P y := by
  intro u hu x hx y hy
  have H := (Q.roster P cs hc B hv).census.mem_iff.mp hu
  change u∈((Q.allNodes P cs).map (Q.allMouth P) ++ [] ++ Q.allJoints P) at H
  rw [List.append_nil,List.mem_append] at H
  rcases H with H|H
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp H
    exact (Q.seated_allMouth P v x hx).trans (Q.seated_allMouth P v y hy).symm
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp H
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact (Q.jointseat j a ha).trans (Q.jointseat j b hb).symm

theorem Ground.paired_all (Q : Ground P J α S) (cs : List P.Com)
    (B : Surface (P.GraftDart α))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList)) :
    ∀ p ∈ B.ps, Q.allOwner P p.1 ≠ Q.allOwner P p.2 ∧ Q.allColour P p.1 = Q.allColour P p.2 := by
  intro p hp
  rw [he,List.mem_append] at hp
  rcases hp with hp|hp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact Q.attached r hr
  · obtain ⟨C,_,hp⟩ := List.mem_flatMap.mp hp
    change p ∈ (((bands (P.tree C)).map (pairMap (P.insideInk α C))) ++
      [(.inl (Q.anchor C), P.insideInk α C (rootPort (P.tree C)))]) at hp
    rcases List.mem_append.mp hp with hi|hr
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨e,hl,hr,_,hN⟩ := P.token_paired C r hr
      exact ⟨fun h => hN (Sum.inl.inj h),hl.trans hr.symm⟩
    · obtain rfl := List.mem_singleton.mp hr
      have ha := Q.seated (P.a C).label _ (Q.anchored C)
      have hr := P.token_root C
      refine ⟨?_,(Q.paid C).trans hr.1.symm⟩
      change Q.owner (Q.anchor C) ≠ .inl (P.tokenVertex C (rootPort (P.tree C)))
      rw [ha,hr.2]
      exact fun he => (P.a C).inner.property ((Sum.inl.inj he) ▸ (P.a C).label.property)

end
end Kuratowski.OnePart.Plan
