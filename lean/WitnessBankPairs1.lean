import WitnessCutBank
import WitnessArms
/-! Labelled two-part templates. Numbering of vertices: in the bipartite
prototype 0,1,2 are on the left and 3,4,5 are on the right, while in the
complete prototype they start at 0. Marks follow the prototype vertices,
then the exterior centers. Each checked word table lifts by Placement.native.
-/
namespace Kuratowski.FiniteWitness.Bank
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 6) and (5, 7). -/
def first57 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second57 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 1)
def outside57 := together first57 second57
def row57v0 := book old50 outside57 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check57v0 : row57v0.Check := by decide +kernel
def menu57 := menuSingle old50_ok row57v0 check57v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 6) and (6, 7). -/
def first58 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second58 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside58 := together first58 second58
def row58v0 := book old50 outside58 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 4)]⟩]
theorem check58v0 : row58v0.Check := by decide +kernel
def menu58 := menuSingle old50_ok row58v0 check58v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 3) and (6, 7). -/
def first60 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inl (.inr 0))
def second60 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside60 := together first60 second60
def row60v0 := book old50 outside60 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check60v0 : row60v0.Check := by decide +kernel
def menu60 := menuSingle old50_ok row60v0 check60v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 5) and (6, 7). -/
def first61 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inl (.inr 2))
def second61 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside61 := together first61 second61
def row61v0 := book old50 outside61 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check61v0 : row61v0.Check := by decide +kernel
def menu61 := menuSingle old50_ok row61v0 check61v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (1, 7). -/
def first62 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second62 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def outside62 := together first62 second62
def row62v0 := book old50 outside62 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 3)]⟩]
theorem check62v0 : row62v0.Check := by decide +kernel
def menu62 := menuSingle old50_ok row62v0 check62v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (2, 7). -/
def first63 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second63 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 1)
def outside63 := together first63 second63
def row63v0 := book old50 outside63 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 6),(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[],[(.inr 1)]⟩]
theorem check63v0 : row63v0.Check := by decide +kernel
def menu63 := menuSingle old50_ok row63v0 check63v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (3, 7). -/
def first64 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second64 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def outside64 := together first64 second64
def row64v0 := book old50 outside64 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check64v0 : row64v0.Check := by decide +kernel
def menu64 := menuSingle old50_ok row64v0 check64v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (4, 7). -/
def first65 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second65 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside65 := together first65 second65
def row65v0 := book old50 outside65 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩]
theorem check65v0 : row65v0.Check := by decide +kernel
def menu65 := menuSingle old50_ok row65v0 check65v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (5, 7). -/
def first66 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second66 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 1)
def outside66 := together first66 second66
def row66v0 := book old50 outside66 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 0)]⟩]
theorem check66v0 : row66v0.Check := by decide +kernel
def menu66 := menuSingle old50_ok row66v0 check66v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (1, 6) and (6, 7). -/
def first67 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second67 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside67 := together first67 second67
def row67v0 := book old50 outside67 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check67v0 : row67v0.Check := by decide +kernel
def menu67 := menuSingle old50_ok row67v0 check67v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 6) and (4, 7). -/
def first71 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 0)
def second71 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside71 := together first71 second71
def row71v0 := book old50 outside71 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check71v0 : row71v0.Check := by decide +kernel
def menu71 := menuSingle old50_ok row71v0 check71v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 6) and (5, 7). -/
def first72 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 0)
def second72 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 1)
def outside72 := together first72 second72
def row72v0 := book old50 outside72 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check72v0 : row72v0.Check := by decide +kernel
def menu72 := menuSingle old50_ok row72v0 check72v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 6) and (6, 7). -/
def first73 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 0)
def second73 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside73 := together first73 second73
def row73v0 := book old50 outside73 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check73v0 : row73v0.Check := by decide +kernel
def menu73 := menuSingle old50_ok row73v0 check73v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 7) and (4, 6). -/
def first74 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def second74 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside74 := together first74 second74
def row74v0 := book old50 outside74 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check74v0 : row74v0.Check := by decide +kernel
def menu74 := menuSingle old50_ok row74v0 check74v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 7) and (5, 6). -/
def first75 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def second75 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 0)
def outside75 := together first75 second75
def row75v0 := book old50 outside75 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inl 0),(.inr 1)]⟩]
theorem check75v0 : row75v0.Check := by decide +kernel
def menu75 := menuSingle old50_ok row75v0 check75v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (3, 7) and (6, 7). -/
def first76 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def second76 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside76 := together first76 second76
def row76v0 := book old50 outside76 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 1),(.inl 0),(.inl 4)]⟩]
theorem check76v0 : row76v0.Check := by decide +kernel
def menu76 := menuSingle old50_ok row76v0 check76v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (5, 6) and (6, 7). -/
def first78 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 0)
def second78 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside78 := together first78 second78
def row78v0 := book old50 outside78 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inr 0)]⟩]
theorem check78v0 : row78v0.Check := by decide +kernel
def menu78 := menuSingle old50_ok row78v0 check78v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 1) and (6, 7). -/
def first79 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inl 1))
def second79 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside79 := together first79 second79
def row79v0 := book old79 outside79 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inr 1),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 10)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 6),(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check79v0 : row79v0.Check := by decide +kernel
def menu79 := menuSingle old79_ok row79v0 check79v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 2) and (6, 7). -/
def first80 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inl 2))
def second80 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside80 := together first80 second80
def row80v0 := book old79 outside80 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inr 1),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 6),(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check80v0 : row80v0.Check := by decide +kernel
def menu80 := menuSingle old79_ok row80v0 check80v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 3) and (6, 7). -/
def first81 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second81 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside81 := together first81 second81
def row81v0 := book old79 outside81 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 7)]⟩]
theorem check81v0 : row81v0.Check := by decide +kernel
def menu81 := menuSingle old79_ok row81v0 check81v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 4) and (6, 7). -/
def first82 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second82 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside82 := together first82 second82
def row82v0 := book old79 outside82 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 7)]⟩,⟨[],[(.inr 1)]⟩]
theorem check82v0 : row82v0.Check := by decide +kernel
def menu82 := menuSingle old79_ok row82v0 check82v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 5) and (6, 7). -/
def first83 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 2))
def second83 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside83 := together first83 second83
def row83v0 := book old79 outside83 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check83v0 : row83v0.Check := by decide +kernel
def menu83 := menuSingle old79_ok row83v0 check83v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (0, 7). -/
def first84 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second84 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def outside84 := together first84 second84
def row84v0 := book old79 outside84 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩]
theorem check84v0 : row84v0.Check := by decide +kernel
def menu84 := menuSingle old79_ok row84v0 check84v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (1, 7). -/
def first85 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second85 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def outside85 := together first85 second85
def row85v0 := book old79 outside85 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check85v0 : row85v0.Check := by decide +kernel
def menu85 := menuSingle old79_ok row85v0 check85v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (2, 7). -/
def first86 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second86 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 1)
def outside86 := together first86 second86
def row86v0 := book old79 outside86 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 2),(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check86v0 : row86v0.Check := by decide +kernel
def menu86 := menuSingle old79_ok row86v0 check86v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (3, 7). -/
def first87 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second87 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def outside87 := together first87 second87
def row87v0 := book old79 outside87 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 7)]⟩]
theorem check87v0 : row87v0.Check := by decide +kernel
def menu87 := menuSingle old79_ok row87v0 check87v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (4, 7). -/
def first88 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second88 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside88 := together first88 second88
def row88v0 := book old79 outside88 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 1)],[(.inl 5),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check88v0 : row88v0.Check := by decide +kernel
def menu88 := menuSingle old79_ok row88v0 check88v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (5, 7). -/
def first89 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second89 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 1)
def outside89 := together first89 second89
def row89v0 := book old79 outside89 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩]
theorem check89v0 : row89v0.Check := by decide +kernel
def menu89 := menuSingle old79_ok row89v0 check89v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 6) and (6, 7). -/
def first90 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second90 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside90 := together first90 second90
def row90v0 := book old79 outside90 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check90v0 : row90v0.Check := by decide +kernel
def menu90 := menuSingle old79_ok row90v0 check90v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 7) and (1, 6). -/
def first91 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second91 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside91 := together first91 second91
def row91v0 := book old79 outside91 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 1)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩]
theorem check91v0 : row91v0.Check := by decide +kernel
def menu91 := menuSingle old79_ok row91v0 check91v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 7) and (2, 6). -/
def first92 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second92 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 0)
def outside92 := together first92 second92
def row92v0 := book old79 outside92 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 4),(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩]
theorem check92v0 : row92v0.Check := by decide +kernel
def menu92 := menuSingle old79_ok row92v0 check92v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 7) and (4, 6). -/
def first93 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second93 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside93 := together first93 second93
def row93v0 := book old79 outside93 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 10)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 4),(.inl 5)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩]
theorem check93v0 : row93v0.Check := by decide +kernel
def menu93 := menuSingle old79_ok row93v0 check93v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (0, 7) and (5, 6). -/
def first94 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second94 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 0)
def outside94 := together first94 second94
def row94v0 := book old79 outside94 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inr 0)]⟩]
theorem check94v0 : row94v0.Check := by decide +kernel
def menu94 := menuSingle old79_ok row94v0 check94v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (2, 5) and (6, 7). -/
def first96 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inl (.inr 2))
def second96 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside96 := together first96 second96
def row96v0 := book old79 outside96 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check96v0 : row96v0.Check := by decide +kernel
def menu96 := menuSingle old79_ok row96v0 check96v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (2, 6) and (2, 7). -/
def first97 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 0)
def second97 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 1)
def outside97 := together first97 second97
def row97v0 := book old79 outside97 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 2),(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 4),(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check97v0 : row97v0.Check := by decide +kernel
def menu97 := menuSingle old79_ok row97v0 check97v0

end Kuratowski.FiniteWitness.Bank
