import Kuratowski.Transfer
import Mathlib.Topology.Instances.Real.Lemmas

/-! A concrete polygonal drawing model. This file only defines rigorously
what a realization supplies, and exposes its finite crossing ledger.
It does not prove that a rotation system, corridor routing, or glue
certificate has a realization. -/
namespace Kuratowski.PL
open Classical
noncomputable section
universe u v

abbrev Plane := ℝ×ℝ
abbrev UnitInterval := Set.Icc (0:ℝ) 1

def zeroT : UnitInterval := ⟨0,by norm_num⟩
def oneT : UnitInterval := ⟨1,by norm_num⟩

def affine (a : ℝ) (x y : Plane) : Plane :=
  ((1-a)*x.1+a*y.1,(1-a)*x.2+a*y.2)

/-- The coefficient of the area form on two displacement vectors. -/
def det (x y : Plane) : ℝ := x.1*y.2-x.2*y.1

def displacement (x y : Plane) : Plane := (y.1-x.1,y.2-x.2)

/-- A finite parametrized polygonal arc, with the two extreme values
allowed to coincide and no other repeated image. -/
structure Arc where
  pieces : ℕ
  positive : 0 < pieces
  knot : Fin (pieces+1)→UnitInterval
  ordered : StrictMono knot
  first : knot 0=zeroT
  last : knot (Fin.last pieces)=oneT
  point : UnitInterval→Plane
  continuous : Continuous point
  segment_affine : ∀ i : Fin pieces, ∀ t : UnitInterval, knot i.castSucc≤t → t≤knot i.succ →
    point t =
      affine (((t:ℝ)-(knot i.castSucc:ℝ))/((knot i.succ:ℝ)-(knot i.castSucc:ℝ)))
        (point (knot i.castSucc)) (point (knot i.succ))
  simple : ∀ a b, point a=point b →
    a=b ∨ (a=zeroT ∧ b=oneT) ∨ (a=oneT ∧ b=zeroT)

def Arc.interiorContains (A : Arc) (x : Plane) : Prop :=
  ∃ t : UnitInterval, zeroT<t ∧ t<oneT ∧ A.point t=x

def Arc.direction (A : Arc) (i : Fin A.pieces) : Plane :=
  displacement (A.point (A.knot i.castSucc)) (A.point (A.knot i.succ))

def Arc.onOpenSegment (A : Arc) (i : Fin A.pieces) (x : Plane) : Prop :=
  ∃ t : UnitInterval, A.knot i.castSucc<t ∧ t<A.knot i.succ ∧ A.point t=x

variable {V : Type u} {E : Type v}

/-- All active edges have actual arcs, and all their endpoint
coordinates agree with the undirected vertex placement. -/
structure CurveSystem (G : Graph V E) (F : Finset E) where
  place : V ↪ Plane
  arc : (e : F) → Arc
  begin_at : ∀ e : F, (arc e).point zeroT=place (G.ends e.val).1
  end_at : ∀ e : F, (arc e).point oneT=place (G.ends e.val).2
  avoid_vertices : ∀ e : F, ∀ v : V, ¬ (arc e).interiorContains (place v)

namespace CurveSystem
variable {G : Graph V E} {F : Finset E} (D : CurveSystem G F)

def Proper (e f : F) (x : Plane) : Prop :=
  ∃ (i : Fin (D.arc e).pieces) (j : Fin (D.arc f).pieces),
    (D.arc e).onOpenSegment i x ∧ (D.arc f).onOpenSegment j x ∧
    det ((D.arc e).direction i) ((D.arc f).direction j)≠0

structure Crossing where
  first : F
  second : F
  distinct : first≠second
  location : Plane
  proper : D.Proper first second location

end CurveSystem

/-- All meetings away from graph vertices are pairwise transverse crossing
points, each recorded exactly once. Adjacent edges may cross; the cost
here includes those crossings too. -/
structure Drawing (G : Graph V E) (F : Finset E) where
  curves : CurveSystem G F
  all_meetings_proper : ∀ e f : F, e≠f → ∀ x : Plane,
    (curves.arc e).interiorContains x → (curves.arc f).interiorContains x →
      curves.Proper e f x
  no_triple : ∀ e f h : F, e≠f → f≠h → h≠e → ∀ x : Plane,
    (curves.arc e).interiorContains x → (curves.arc f).interiorContains x →
      ¬ (curves.arc h).interiorContains x
  crossings : ℕ
  event : Fin crossings → curves.Crossing
  no_duplicates : Function.Injective (fun i => (event i).location)
  all_recorded : ∀ e f : F, e≠f → ∀ x : Plane, curves.Proper e f x →
    ∃ i : Fin crossings, (event i).location=x ∧
      (((event i).first=e ∧ (event i).second=f) ∨ ((event i).first=f ∧ (event i).second=e))

namespace Drawing
variable {G : Graph V E} {F : Finset E}

def certificate (D : Drawing G F) : WeightedCrossing.Certificate F where
  events := List.ofFn (fun i : Fin D.crossings => ((D.event i).first.val,(D.event i).second.val))
  supported := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(D.event i).first.property,(D.event i).second.property⟩

def model (G : Graph V E) (F : Finset E) : WeightedCrossing.Model F :=
  ⟨Drawing G F,certificate⟩

theorem cost_one (D : Drawing G F) : D.certificate.cost (fun _=>1)=D.crossings := by
  rw [WeightedCrossing.Certificate.cost_one]
  exact List.length_ofFn

end Drawing

/-- Concrete restricted-language target for an upper bound. An empty
event ledger alone cannot make the property true. -/
def HasAtMost (G : Graph V E) (F : Finset E) (w : E→ℕ) (bound : ℕ) : Prop :=
  ∃ D : Drawing G F, D.certificate.cost w≤bound

/-- This is a proposition, not an asserted theorem in this module. -/
def WeightedBound (G : Graph V E) [Fintype E] (F : Finset E) : Prop :=
  ∀ w : E→ℕ, (∀ e∈F, 1≤w e) → HasAtMost G F w (weightedCount G w F)

end
end Kuratowski.PL

