import Kuratowski.LaneSplits

/-! The two extreme groups at a bipartite nodal corner. A positive
demand puts the arrival before the block of departures; a negative
one puts it after. There are no demands at the other corners. -/
namespace Kuratowski.OnePart
open Classical RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable {k : Kind}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
variable (M : Mode k)

def gapDemand (i : k.Edge) (a : k.Vertex) : Option Bool :=
  let v := vertexCode k a
  let e := (vertexCode k (k.graph.ends i).1, vertexCode k (k.graph.ends i).2)
  let w := if v = e.1 then e.2 else e.1
  let side := (v,w)
  match M with
  | .cube => none
  | .hex =>
    if [(1,0),(0,5),(3,2),(2,5),(4,3)].contains side then some true else
    if [(0,1),(5,0),(1,2),(2,3),(3,4),(4,5)].contains side then some false else none
  | .triangle =>
    if [(3,0),(1,2),(5,2)].contains side then some true else
    if [(5,0),(3,2),(1,4)].contains side then some false else none

end Mode

namespace Plan
variable {V E : Type} {G : Graph V E} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

def Seating.Gaps (U : P.Seating) : Prop :=
  ∀ (t : P.Thread) (C : P.Com) (i : k.Edge) (a : k.Vertex) (b : Bool),
    P.fromSite t = .inr i → P.toSite t = .inl a → site P.D (P.a C).label = .inl a →
    k.graph.Incident i a → P.M.gapDemand i a = some b →
    (if b then [P.person t true,.inl C] else [.inl C,P.person t true]).Sublist U.order

end Plan
end
end Kuratowski.OnePart
