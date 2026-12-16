import Kuratowski.MarkedPlan

/-! The three interval facts needed of any contour with first key x
and a later inverted pair v,u. This statement does not use a rotation
or the location of any crossing. -/
namespace Kuratowski.OnePart.Pass
open CoreBridges
variable {V E : Type} {G : Graph V E} {k : Kind}

structure NotSkipped [LinearOrder V] (X : Subdivision k.graph G) (t x v u : On X) : Prop where
  xu : x ≠ u
  vu : v ≠ u
  early : site X t=site X v → t.val<v.val ∧ site X x=site X t ∧ x.val≤v.val
  front : site X t=site X u → site X v=site X t ∧ v.val<u.val
  interval : ∀ j : k.Edge, site X x=.inr j → site X u=.inr j →
    site X v=site X x ∧ ((x.val≤v.val ∧ v.val≤u.val) ∨ (u.val≤v.val ∧ v.val≤x.val))

end Kuratowski.OnePart.Pass
