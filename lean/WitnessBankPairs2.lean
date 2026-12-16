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

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (2, 6) and (5, 7). -/
def first98 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 0)
def second98 : Exterior .K33 2 0 1 := one (.inl (.inr 2)) (.inr 1)
def outside98 := together first98 second98
def row98v0 := book old79 outside98 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 1)),.inl (.inl (.inr 0))],[(.inl 5),(.inl 4),(.inl 1)]⟩]
theorem check98v0 : row98v0.Check := by decide +kernel
def menu98 := menuSingle old79_ok row98v0 check98v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (2, 6) and (6, 7). -/
def first99 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 0)
def second99 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside99 := together first99 second99
def row99v0 := book old79 outside99 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 0)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩]
theorem check99v0 : row99v0.Check := by decide +kernel
def menu99 := menuSingle old79_ok row99v0 check99v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (0, 6) and (7, 8). -/
def first100 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second100 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside100 := together first100 second100
def row100v0 := book old100 outside100 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2)],[(.inr 0),(.inl 1),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check100v0 : row100v0.Check := by decide +kernel
def menu100 := menuSingle old100_ok row100v0 check100v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (0, 7) and (6, 8). -/
def first101 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 1)
def second101 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside101 := together first101 second101
def row101v0 := book old100 outside101 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inr 2)],[(.inr 0),(.inl 1),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check101v0 : row101v0.Check := by decide +kernel
def menu101 := menuSingle old100_ok row101v0 check101v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (1, 6) and (7, 8). -/
def first103 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second103 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside103 := together first103 second103
def row103v0 := book old100 outside103 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 2),.inl (.inr 1)],[(.inl 9),(.inl 3),(.inr 1),(.inl 1)]⟩]
theorem check103v0 : row103v0.Check := by decide +kernel
def menu103 := menuSingle old100_ok row103v0 check103v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (1, 7) and (6, 8). -/
def first104 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 1)
def second104 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside104 := together first104 second104
def row104v0 := book old100 outside104 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 3)]⟩]
theorem check104v0 : row104v0.Check := by decide +kernel
def menu104 := menuSingle old100_ok row104v0 check104v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (1, 8) and (6, 7). -/
def first105 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 2)
def second105 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside105 := together first105 second105
def row105v0 := book old100 outside105 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 3)]⟩]
theorem check105v0 : row105v0.Check := by decide +kernel
def menu105 := menuSingle old100_ok row105v0 check105v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3)], terminals (6, 7) and (7, 8). -/
def first107 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second107 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside107 := together first107 second107
def row107v0 := book old100 outside107 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2)],[(.inl 0),(.inr 0),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check107v0 : row107v0.Check := by decide +kernel
def menu107 := menuSingle old100_ok row107v0 check107v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (0, 6) and (7, 8). -/
def first108 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second108 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside108 := together first108 second108
def row108v0 := book old108 outside108 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 4)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 5)]⟩]
theorem check108v0 : row108v0.Check := by decide +kernel
def menu108 := menuSingle old108_ok row108v0 check108v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (0, 7) and (6, 8). -/
def first109 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 1)
def second109 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside109 := together first109 second109
def row109v0 := book old108 outside109 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 2)],[(.inl 1),(.inr 1),(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 5)]⟩]
theorem check109v0 : row109v0.Check := by decide +kernel
def menu109 := menuSingle old108_ok row109v0 check109v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (0, 8) and (6, 7). -/
def first110 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 2)
def second110 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside110 := together first110 second110
def row110v0 := book old108 outside110 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inr 0),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check110v0 : row110v0.Check := by decide +kernel
def menu110 := menuSingle old108_ok row110v0 check110v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (1, 6) and (7, 8). -/
def first111 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second111 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside111 := together first111 second111
def row111v0 := book old108 outside111 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check111v0 : row111v0.Check := by decide +kernel
def menu111 := menuSingle old108_ok row111v0 check111v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (1, 7) and (6, 8). -/
def first112 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 1)
def second112 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside112 := together first112 second112
def row112v0 := book old108 outside112 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩]
theorem check112v0 : row112v0.Check := by decide +kernel
def menu112 := menuSingle old108_ok row112v0 check112v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (1, 8) and (6, 7). -/
def first113 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 2)
def second113 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside113 := together first113 second113
def row113v0 := book old108 outside113 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 4)]⟩]
theorem check113v0 : row113v0.Check := by decide +kernel
def menu113 := menuSingle old108_ok row113v0 check113v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (3, 6) and (7, 8). -/
def first114 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 0)
def second114 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside114 := together first114 second114
def row114v0 := book old108 outside114 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩]
theorem check114v0 : row114v0.Check := by decide +kernel
def menu114 := menuSingle old108_ok row114v0 check114v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (3, 7) and (6, 8). -/
def first115 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 1)
def second115 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside115 := together first115 second115
def row115v0 := book old108 outside115 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 1),(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩]
theorem check115v0 : row115v0.Check := by decide +kernel
def menu115 := menuSingle old108_ok row115v0 check115v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (4, 6) and (7, 8). -/
def first117 : Exterior .K33 3 0 1 := one (.inl (.inr 1)) (.inr 0)
def second117 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside117 := together first117 second117
def row117v0 := book old108 outside117 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[.inl (.inr 2),.inl (.inl (.inl 0))],[(.inr 1),(.inl 3),(.inl 5)]⟩]
theorem check117v0 : row117v0.Check := by decide +kernel
def menu117 := menuSingle old108_ok row117v0 check117v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (4, 7) and (6, 8). -/
def first118 : Exterior .K33 3 0 1 := one (.inl (.inr 1)) (.inr 1)
def second118 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside118 := together first118 second118
def row118v0 := book old108 outside118 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 0),.inl (.inr 2),.inl (.inl (.inl 0))],[(.inl 1),(.inr 1),(.inl 3),(.inl 5)]⟩]
theorem check118v0 : row118v0.Check := by decide +kernel
def menu118 := menuSingle old108_ok row118v0 check118v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (4, 8) and (6, 7). -/
def first119 : Exterior .K33 3 0 1 := one (.inl (.inr 1)) (.inr 2)
def second119 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside119 := together first119 second119
def row119v0 := book old108 outside119 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inl 3),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check119v0 : row119v0.Check := by decide +kernel
def menu119 := menuSingle old108_ok row119v0 check119v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (5, 6) and (7, 8). -/
def first120 : Exterior .K33 3 0 1 := one (.inl (.inr 2)) (.inr 0)
def second120 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside120 := together first120 second120
def row120v0 := book old108 outside120 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 3),(.inl 0),(.inr 0)]⟩]
theorem check120v0 : row120v0.Check := by decide +kernel
def menu120 := menuSingle old108_ok row120v0 check120v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (5, 7) and (6, 8). -/
def first121 : Exterior .K33 3 0 1 := one (.inl (.inr 2)) (.inr 1)
def second121 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside121 := together first121 second121
def row121v0 := book old108 outside121 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 2)],[(.inl 1),(.inr 1),(.inl 4)]⟩,⟨[],[(.inr 0)]⟩]
theorem check121v0 : row121v0.Check := by decide +kernel
def menu121 := menuSingle old108_ok row121v0 check121v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (5, 8) and (6, 7). -/
def first122 : Exterior .K33 3 0 1 := one (.inl (.inr 2)) (.inr 2)
def second122 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside122 := together first122 second122
def row122v0 := book old108 outside122 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0),.inl (.inr 1)],[(.inl 3),(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 0)]⟩]
theorem check122v0 : row122v0.Check := by decide +kernel
def menu122 := menuSingle old108_ok row122v0 check122v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (6, 7) and (6, 8). -/
def first123 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second123 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside123 := together first123 second123
def row123v0 := book old108 outside123 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 1),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩]
theorem check123v0 : row123v0.Check := by decide +kernel
def menu123 := menuSingle old108_ok row123v0 check123v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (6, 7) and (7, 8). -/
def first124 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second124 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside124 := together first124 second124
def row124v0 := book old108 outside124 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 4)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 5)]⟩]
theorem check124v0 : row124v0.Check := by decide +kernel
def menu124 := menuSingle old108_ok row124v0 check124v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4)], terminals (6, 8) and (7, 8). -/
def first125 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def second125 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside125 := together first125 second125
def row125v0 := book old108 outside125 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 5)]⟩]
theorem check125v0 : row125v0.Check := by decide +kernel
def menu125 := menuSingle old108_ok row125v0 check125v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (0, 6) and (7, 8). -/
def first126 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second126 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside126 := together first126 second126
def row126v0 := book old126 outside126 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check126v0 : row126v0.Check := by decide +kernel
def menu126 := menuSingle old126_ok row126v0 check126v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (0, 7) and (6, 8). -/
def first127 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 1)
def second127 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside127 := together first127 second127
def row127v0 := book old126 outside127 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩]
theorem check127v0 : row127v0.Check := by decide +kernel
def menu127 := menuSingle old126_ok row127v0 check127v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (0, 8) and (6, 7). -/
def first128 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 2)
def second128 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside128 := together first128 second128
def row128v0 := book old126 outside128 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩]
theorem check128v0 : row128v0.Check := by decide +kernel
def menu128 := menuSingle old126_ok row128v0 check128v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (1, 6) and (7, 8). -/
def first129 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second129 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside129 := together first129 second129
def row129v0 := book old126 outside129 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inr 0),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 11),(.inl 4),(.inl 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩]
theorem check129v0 : row129v0.Check := by decide +kernel
def menu129 := menuSingle old126_ok row129v0 check129v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (1, 7) and (6, 8). -/
def first130 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 1)
def second130 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside130 := together first130 second130
def row130v0 := book old126 outside130 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 2)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 4)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩]
theorem check130v0 : row130v0.Check := by decide +kernel
def menu130 := menuSingle old126_ok row130v0 check130v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (1, 8) and (6, 7). -/
def first131 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 2)
def second131 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside131 := together first131 second131
def row131v0 := book old126 outside131 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 2)],[(.inr 0),(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check131v0 : row131v0.Check := by decide +kernel
def menu131 := menuSingle old126_ok row131v0 check131v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (2, 6) and (7, 8). -/
def first132 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 0)
def second132 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside132 := together first132 second132
def row132v0 := book old126 outside132 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 1)]⟩]
theorem check132v0 : row132v0.Check := by decide +kernel
def menu132 := menuSingle old126_ok row132v0 check132v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (2, 7) and (6, 8). -/
def first133 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 1)
def second133 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside133 := together first133 second133
def row133v0 := book old126 outside133 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩]
theorem check133v0 : row133v0.Check := by decide +kernel
def menu133 := menuSingle old126_ok row133v0 check133v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (2, 8) and (6, 7). -/
def first134 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 2)
def second134 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside134 := together first134 second134
def row134v0 := book old126 outside134 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 3),(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩]
theorem check134v0 : row134v0.Check := by decide +kernel
def menu134 := menuSingle old126_ok row134v0 check134v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4)], terminals (6, 7) and (6, 8). -/
def first135 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second135 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside135 := together first135 second135
def row135v0 := book old126 outside135 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 7)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 2)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check135v0 : row135v0.Check := by decide +kernel
def menu135 := menuSingle old126_ok row135v0 check135v0

end Kuratowski.FiniteWitness.Bank
