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

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5)], terminals (0, 6) and (7, 8). -/
def first137 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second137 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside137 := together first137 second137
def row137v0 := book old137 outside137 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 4),(.inr 0),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩]
theorem check137v0 : row137v0.Check := by decide +kernel
def menu137 := menuSingle old137_ok row137v0 check137v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5)], terminals (1, 6) and (7, 8). -/
def first138 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second138 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside138 := together first138 second138
def row138v0 := book old137 outside138 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 4),(.inl 0)]⟩]
theorem check138v0 : row138v0.Check := by decide +kernel
def menu138 := menuSingle old137_ok row138v0 check138v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5)], terminals (3, 6) and (7, 8). -/
def first139 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 0)
def second139 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside139 := together first139 second139
def row139v0 := book old137 outside139 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 4),(.inl 0),(.inr 0)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩]
theorem check139v0 : row139v0.Check := by decide +kernel
def menu139 := menuSingle old137_ok row139v0 check139v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5)], terminals (3, 7) and (6, 8). -/
def first140 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 1)
def second140 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside140 := together first140 second140
def row140v0 := book old137 outside140 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0),.inl (.inr 2)],[(.inl 2),(.inl 0),(.inr 1),(.inl 5)]⟩]
theorem check140v0 : row140v0.Check := by decide +kernel
def menu140 := menuSingle old137_ok row140v0 check140v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5)], terminals (6, 7) and (6, 8). -/
def first141 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second141 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside141 := together first141 second141
def row141v0 := book old137 outside141 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 3)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 5)]⟩]
theorem check141v0 : row141v0.Check := by decide +kernel
def menu141 := menuSingle old137_ok row141v0 check141v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (0, 6) and (7, 8). -/
def first142 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second142 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside142 := together first142 second142
def row142v0 := book old142 outside142 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 3)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check142v0 : row142v0.Check := by decide +kernel
def menu142 := menuSingle old142_ok row142v0 check142v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (0, 7) and (6, 8). -/
def first143 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 1)
def second143 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside143 := together first143 second143
def row143v0 := book old142 outside143 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inr 1)],[(.inr 0),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 6)]⟩]
theorem check143v0 : row143v0.Check := by decide +kernel
def menu143 := menuSingle old142_ok row143v0 check143v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (0, 8) and (6, 7). -/
def first144 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 2)
def second144 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside144 := together first144 second144
def row144v0 := book old142 outside144 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 11)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 5)]⟩]
theorem check144v0 : row144v0.Check := by decide +kernel
def menu144 := menuSingle old142_ok row144v0 check144v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (1, 6) and (7, 8). -/
def first145 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second145 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside145 := together first145 second145
def row145v0 := book old142 outside145 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check145v0 : row145v0.Check := by decide +kernel
def menu145 := menuSingle old142_ok row145v0 check145v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (1, 7) and (6, 8). -/
def first146 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 1)
def second146 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside146 := together first146 second146
def row146v0 := book old142 outside146 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 3)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 6)]⟩]
theorem check146v0 : row146v0.Check := by decide +kernel
def menu146 := menuSingle old142_ok row146v0 check146v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (1, 8) and (6, 7). -/
def first147 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 2)
def second147 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside147 := together first147 second147
def row147v0 := book old142 outside147 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 2)],[(.inr 0),(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check147v0 : row147v0.Check := by decide +kernel
def menu147 := menuSingle old142_ok row147v0 check147v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (2, 6) and (7, 8). -/
def first148 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 0)
def second148 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside148 := together first148 second148
def row148v0 := book old142 outside148 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inr 0))],[(.inr 0),(.inl 1),(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check148v0 : row148v0.Check := by decide +kernel
def menu148 := menuSingle old142_ok row148v0 check148v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (2, 7) and (6, 8). -/
def first149 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 1)
def second149 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside149 := together first149 second149
def row149v0 := book old142 outside149 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 7),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 6)]⟩]
theorem check149v0 : row149v0.Check := by decide +kernel
def menu149 := menuSingle old142_ok row149v0 check149v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (2, 8) and (6, 7). -/
def first150 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 2)
def second150 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside150 := together first150 second150
def row150v0 := book old142 outside150 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inr 0))],[(.inr 1),(.inl 1),(.inl 6)]⟩]
theorem check150v0 : row150v0.Check := by decide +kernel
def menu150 := menuSingle old142_ok row150v0 check150v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (6, 7) and (6, 8). -/
def first151 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second151 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside151 := together first151 second151
def row151v0 := book old142 outside151 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inr 1)]⟩]
theorem check151v0 : row151v0.Check := by decide +kernel
def menu151 := menuSingle old142_ok row151v0 check151v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3)], terminals (6, 7) and (7, 8). -/
def first152 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second152 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside152 := together first152 second152
def row152v0 := book old142 outside152 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check152v0 : row152v0.Check := by decide +kernel
def menu152 := menuSingle old142_ok row152v0 check152v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (0, 6) and (7, 8). -/
def first153 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second153 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside153 := together first153 second153
def row153v0 := book old153 outside153 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 11),(.inl 8)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check153v0 : row153v0.Check := by decide +kernel
def menu153 := menuSingle old153_ok row153v0 check153v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (0, 8) and (6, 7). -/
def first154 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 2)
def second154 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside154 := together first154 second154
def row154v0 := book old153 outside154 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 11),(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inr 0)]⟩]
theorem check154v0 : row154v0.Check := by decide +kernel
def menu154 := menuSingle old153_ok row154v0 check154v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (1, 6) and (7, 8). -/
def first155 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 0)
def second155 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside155 := together first155 second155
def row155v0 := book old153 outside155 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inl 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 5)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check155v0 : row155v0.Check := by decide +kernel
def menu155 := menuSingle old153_ok row155v0 check155v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (1, 8) and (6, 7). -/
def first156 : Exterior .K33 3 0 1 := one (.inl (.inl 1)) (.inr 2)
def second156 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside156 := together first156 second156
def row156v0 := book old153 outside156 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2)],[(.inr 0),(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check156v0 : row156v0.Check := by decide +kernel
def menu156 := menuSingle old153_ok row156v0 check156v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (2, 6) and (7, 8). -/
def first157 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 0)
def second157 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside157 := together first157 second157
def row157v0 := book old153 outside157 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inr 0),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 5),(.inl 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check157v0 : row157v0.Check := by decide +kernel
def menu157 := menuSingle old153_ok row157v0 check157v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (2, 8) and (6, 7). -/
def first158 : Exterior .K33 3 0 1 := one (.inl (.inl 2)) (.inr 2)
def second158 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside158 := together first158 second158
def row158v0 := book old153 outside158 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inl (.inr 2))],[(.inl 2),(.inl 4),(.inl 8)]⟩]
theorem check158v0 : row158v0.Check := by decide +kernel
def menu158 := menuSingle old153_ok row158v0 check158v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (3, 6) and (7, 8). -/
def first159 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 0)
def second159 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside159 := together first159 second159
def row159v0 := book old153 outside159 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 11),(.inl 8)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩]
theorem check159v0 : row159v0.Check := by decide +kernel
def menu159 := menuSingle old153_ok row159v0 check159v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (3, 7) and (6, 8). -/
def first160 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 1)
def second160 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside160 := together first160 second160
def row160v0 := book old153 outside160 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 6)]⟩,⟨[],[(.inl 8)]⟩]
theorem check160v0 : row160v0.Check := by decide +kernel
def menu160 := menuSingle old153_ok row160v0 check160v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (3, 8) and (6, 7). -/
def first161 : Exterior .K33 3 0 1 := one (.inl (.inr 0)) (.inr 2)
def second161 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside161 := together first161 second161
def row161v0 := book old153 outside161 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 6)]⟩,⟨[],[(.inl 8)]⟩]
theorem check161v0 : row161v0.Check := by decide +kernel
def menu161 := menuSingle old153_ok row161v0 check161v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (5, 6) and (7, 8). -/
def first162 : Exterior .K33 3 0 1 := one (.inl (.inr 2)) (.inr 0)
def second162 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside162 := together first162 second162
def row162v0 := book old153 outside162 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 10),(.inl 3)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 2)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check162v0 : row162v0.Check := by decide +kernel
def menu162 := menuSingle old153_ok row162v0 check162v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (5, 8) and (6, 7). -/
def first163 : Exterior .K33 3 0 1 := one (.inl (.inr 2)) (.inr 2)
def second163 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def outside163 := together first163 second163
def row163v0 := book old153 outside163 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2)],[(.inl 7),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩]
theorem check163v0 : row163v0.Check := by decide +kernel
def menu163 := menuSingle old153_ok row163v0 check163v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (6, 7) and (6, 8). -/
def first164 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second164 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside164 := together first164 second164
def row164v0 := book old153 outside164 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check164v0 : row164v0.Check := by decide +kernel
def menu164 := menuSingle old153_ok row164v0 check164v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5)], terminals (6, 8) and (7, 8). -/
def first165 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def second165 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside165 := together first165 second165
def row165v0 := book old153 outside165 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 1)),.inl (.inr 2),.inl (.inl (.inr 2)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inl (.inl 2))],[(.inl 10),(.inl 11)]⟩,⟨[.inl (.inl (.inl 1)),.inl (.inl (.inr 0))],[(.inl 6),(.inl 5),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check165v0 : row165v0.Check := by decide +kernel
def menu165 := menuSingle old153_ok row165v0 check165v0

/-- 6 old nodes; cuts [(0, 3), (1, 4), (2, 5)], terminals (0, 6) and (7, 8). -/
def first166 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 0)
def second166 : Exterior .K33 3 0 1 := one (.inr 1) (.inr 2)
def outside166 := together first166 second166
def row166v0 := book old166 outside166 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 11)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 5),(.inl 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩]
theorem check166v0 : row166v0.Check := by decide +kernel
def menu166 := menuSingle old166_ok row166v0 check166v0

/-- 6 old nodes; cuts [(0, 3), (1, 4), (2, 5)], terminals (0, 7) and (6, 8). -/
def first167 : Exterior .K33 3 0 1 := one (.inl (.inl 0)) (.inr 1)
def second167 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside167 := together first167 second167
def row167v0 := book old166 outside167 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 7),(.inl 11)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check167v0 : row167v0.Check := by decide +kernel
def menu167 := menuSingle old166_ok row167v0 check167v0

/-- 6 old nodes; cuts [(0, 3), (1, 4), (2, 5)], terminals (6, 7) and (6, 8). -/
def first168 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 1)
def second168 : Exterior .K33 3 0 1 := one (.inr 0) (.inr 2)
def outside168 := together first168 second168
def row168v0 := book old166 outside168 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inr 2),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inl (.inr 0))],[(.inl 4),(.inl 8)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 3)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inr 0)]⟩]
theorem check168v0 : row168v0.Check := by decide +kernel
def menu168 := menuSingle old166_ok row168v0 check168v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (0, 3)], terminals (6, 7) and (8, 9). -/
def first169 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second169 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside169 := together first169 second169
def row169v0 := book old169 outside169 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2),.inl (.inr 3)],[(.inl 0),(.inr 0),(.inl 2),(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check169v0 : row169v0.Check := by decide +kernel
def menu169 := menuSingle old169_ok row169v0 check169v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (0, 3)], terminals (6, 8) and (7, 9). -/
def first170 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second170 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside170 := together first170 second170
def row170v0 := book old169 outside170 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 2),.inl (.inr 1),.inl (.inr 3)],[(.inl 0),(.inr 0),(.inl 2),(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check170v0 : row170v0.Check := by decide +kernel
def menu170 := menuSingle old169_ok row170v0 check170v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (0, 4)], terminals (6, 7) and (8, 9). -/
def first172 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second172 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside172 := together first172 second172
def row172v0 := book old172 outside172 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 3)],[(.inr 1),(.inl 5)]⟩,⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inl (.inl 0))],[(.inl 2),(.inr 0),(.inl 0),(.inl 6)]⟩]
theorem check172v0 : row172v0.Check := by decide +kernel
def menu172 := menuSingle old172_ok row172v0 check172v0

end Kuratowski.FiniteWitness.Bank
