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

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (0, 4)], terminals (6, 8) and (7, 9). -/
def first173 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second173 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside173 := together first173 second173
def row173v0 := book old172 outside173 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inr 2)],[(.inr 1),(.inl 1),(.inr 0),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 4),(.inl 6)]⟩]
theorem check173v0 : row173v0.Check := by decide +kernel
def menu173 := menuSingle old172_ok row173v0 check173v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (0, 4)], terminals (6, 9) and (7, 8). -/
def first174 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second174 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside174 := together first174 second174
def row174v0 := book old172 outside174 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2)],[(.inr 0),(.inl 1),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 4),(.inl 6)]⟩]
theorem check174v0 : row174v0.Check := by decide +kernel
def menu174 := menuSingle old172_ok row174v0 check174v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (1, 4)], terminals (6, 7) and (8, 9). -/
def first175 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second175 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside175 := together first175 second175
def row175v0 := book old175 outside175 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inl (.inl 0))],[(.inl 2),(.inr 0),(.inl 0),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check175v0 : row175v0.Check := by decide +kernel
def menu175 := menuSingle old175_ok row175v0 check175v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 3), (1, 4)], terminals (6, 8) and (7, 9). -/
def first176 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second176 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside176 := together first176 second176
def row176v0 := book old175 outside176 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 5)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩]
theorem check176v0 : row176v0.Check := by decide +kernel
def menu176 := menuSingle old175_ok row176v0 check176v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (0, 4)], terminals (6, 7) and (8, 9). -/
def first177 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second177 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside177 := together first177 second177
def row177v0 := book old177 outside177 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[.inl (.inr 2),.inl (.inr 3)],[(.inl 3),(.inr 1),(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check177v0 : row177v0.Check := by decide +kernel
def menu177 := menuSingle old177_ok row177v0 check177v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (0, 4)], terminals (6, 8) and (7, 9). -/
def first178 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second178 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside178 := together first178 second178
def row178v0 := book old177 outside178 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 3)],[(.inr 1),(.inl 5)]⟩,⟨[.inl (.inr 0),.inl (.inr 2),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 3),(.inl 6)]⟩]
theorem check178v0 : row178v0.Check := by decide +kernel
def menu178 := menuSingle old177_ok row178v0 check178v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (0, 4)], terminals (6, 9) and (7, 8). -/
def first179 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second179 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside179 := together first179 second179
def row179v0 := book old177 outside179 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 3)],[(.inl 1),(.inr 0),(.inl 5)]⟩,⟨[.inl (.inr 2),.inl (.inl (.inl 0))],[(.inr 1),(.inl 3),(.inl 6)]⟩]
theorem check179v0 : row179v0.Check := by decide +kernel
def menu179 := menuSingle old177_ok row179v0 check179v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (0, 5)], terminals (6, 7) and (8, 9). -/
def first180 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second180 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside180 := together first180 second180
def row180v0 := book old180 outside180 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0),.inl (.inr 1)],[(.inl 5),(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 6)]⟩]
theorem check180v0 : row180v0.Check := by decide +kernel
def menu180 := menuSingle old180_ok row180v0 check180v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (0, 5)], terminals (6, 8) and (7, 9). -/
def first181 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second181 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside181 := together first181 second181
def row181v0 := book old180 outside181 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 2)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0),.inl (.inr 2)],[(.inl 5),(.inl 0),(.inr 0),(.inl 4)]⟩,⟨[],[(.inl 6)]⟩]
theorem check181v0 : row181v0.Check := by decide +kernel
def menu181 := menuSingle old180_ok row181v0 check181v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 3)], terminals (6, 7) and (8, 9). -/
def first182 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second182 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside182 := together first182 second182
def row182v0 := book old182 outside182 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 6),(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check182v0 : row182v0.Check := by decide +kernel
def menu182 := menuSingle old182_ok row182v0 check182v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 3)], terminals (6, 8) and (7, 9). -/
def first183 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second183 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside183 := together first183 second183
def row183v0 := book old182 outside183 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 7)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩]
theorem check183v0 : row183v0.Check := by decide +kernel
def menu183 := menuSingle old182_ok row183v0 check183v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 3)], terminals (6, 9) and (7, 8). -/
def first184 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second184 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside184 := together first184 second184
def row184v0 := book old182 outside184 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 7)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩]
theorem check184v0 : row184v0.Check := by decide +kernel
def menu184 := menuSingle old182_ok row184v0 check184v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 4)], terminals (6, 7) and (8, 9). -/
def first185 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second185 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside185 := together first185 second185
def row185v0 := book old185 outside185 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 2)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩]
theorem check185v0 : row185v0.Check := by decide +kernel
def menu185 := menuSingle old185_ok row185v0 check185v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 4)], terminals (6, 8) and (7, 9). -/
def first186 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second186 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside186 := together first186 second186
def row186v0 := book old185 outside186 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 2),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 3),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check186v0 : row186v0.Check := by decide +kernel
def menu186 := menuSingle old185_ok row186v0 check186v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 4)], terminals (6, 9) and (7, 8). -/
def first187 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second187 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside187 := together first187 second187
def row187v0 := book old185 outside187 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 2),.inl (.inl (.inl 0))],[(.inr 1),(.inl 3),(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩]
theorem check187v0 : row187v0.Check := by decide +kernel
def menu187 := menuSingle old185_ok row187v0 check187v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 5)], terminals (6, 7) and (8, 9). -/
def first188 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second188 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside188 := together first188 second188
def row188v0 := book old188 outside188 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 12),(.inl 9)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0),.inl (.inr 1)],[(.inl 3),(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩]
theorem check188v0 : row188v0.Check := by decide +kernel
def menu188 := menuSingle old188_ok row188v0 check188v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 5)], terminals (6, 8) and (7, 9). -/
def first189 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second189 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside189 := together first189 second189
def row189v0 := book old188 outside189 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inr 3),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 8),(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check189v0 : row189v0.Check := by decide +kernel
def menu189 := menuSingle old188_ok row189v0 check189v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (0, 4), (1, 5)], terminals (6, 9) and (7, 8). -/
def first190 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second190 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside190 := together first190 second190
def row190v0 := book old188 outside190 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inr 3),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 8),(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩]
theorem check190v0 : row190v0.Check := by decide +kernel
def menu190 := menuSingle old188_ok row190v0 check190v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (1, 4)], terminals (6, 7) and (8, 9). -/
def first191 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second191 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside191 := together first191 second191
def row191v0 := book old191 outside191 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 2),.inl (.inr 3)],[(.inl 6),(.inr 1),(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check191v0 : row191v0.Check := by decide +kernel
def menu191 := menuSingle old191_ok row191v0 check191v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (1, 4)], terminals (6, 8) and (7, 9). -/
def first192 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second192 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside192 := together first192 second192
def row192v0 := book old191 outside192 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inr 0),.inl (.inr 3)]
  [⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 12),(.inl 4),(.inl 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 6),(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩]
theorem check192v0 : row192v0.Check := by decide +kernel
def menu192 := menuSingle old191_ok row192v0 check192v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (1, 4)], terminals (6, 9) and (7, 8). -/
def first193 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second193 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside193 := together first193 second193
def row193v0 := book old191 outside193 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inr 2),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inr 3)]
  [⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 2)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 11),(.inl 8)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 4)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 6),(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩]
theorem check193v0 : row193v0.Check := by decide +kernel
def menu193 := menuSingle old191_ok row193v0 check193v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (1, 5)], terminals (6, 7) and (8, 9). -/
def first194 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second194 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside194 := together first194 second194
def row194v0 := book old194 outside194 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 8),(.inl 5)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 7)]⟩,⟨[],[(.inl 9)]⟩]
theorem check194v0 : row194v0.Check := by decide +kernel
def menu194 := menuSingle old194_ok row194v0 check194v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (1, 5)], terminals (6, 8) and (7, 9). -/
def first195 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second195 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside195 := together first195 second195
def row195v0 := book old194 outside195 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inr 2),.inl (.inr 3)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inl 2))],[(.inl 12),(.inl 10)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inl (.inr 1))],[(.inl 4),(.inl 3),(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check195v0 : row195v0.Check := by decide +kernel
def menu195 := menuSingle old194_ok row195v0 check195v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (2, 5)], terminals (6, 7) and (8, 9). -/
def first196 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second196 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside196 := together first196 second196
def row196v0 := book old196 outside196 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 3)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 12)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 6),(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩]
theorem check196v0 : row196v0.Check := by decide +kernel
def menu196 := menuSingle old196_ok row196v0 check196v0

/-- 6 old nodes; cuts [(0, 3), (0, 3), (1, 4), (2, 5)], terminals (6, 8) and (7, 9). -/
def first197 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second197 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside197 := together first197 second197
def row197v0 := book old196 outside197 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inr 3),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inl (.inr 0))],[(.inl 5),(.inl 9)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 3),(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩]
theorem check197v0 : row197v0.Check := by decide +kernel
def menu197 := menuSingle old196_ok row197v0 check197v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5), (1, 3)], terminals (6, 7) and (8, 9). -/
def first198 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second198 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside198 := together first198 second198
def row198v0 := book old198 outside198 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 2)]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 12),(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 6),(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check198v0 : row198v0.Check := by decide +kernel
def menu198 := menuSingle old198_ok row198v0 check198v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (0, 5), (1, 3)], terminals (6, 9) and (7, 8). -/
def first199 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second199 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside199 := together first199 second199
def row199v0 := book old198 outside199 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 3)]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 7)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 4),(.inl 0),(.inr 0)]⟩]
theorem check199v0 : row199v0.Check := by decide +kernel
def menu199 := menuSingle old198_ok row199v0 check199v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (1, 4)], terminals (6, 7) and (8, 9). -/
def first200 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second200 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside200 := together first200 second200
def row200v0 := book old200 outside200 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 9)]⟩]
theorem check200v0 : row200v0.Check := by decide +kernel
def menu200 := menuSingle old200_ok row200v0 check200v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (1, 4)], terminals (6, 9) and (7, 8). -/
def first201 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second201 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside201 := together first201 second201
def row201v0 := book old200 outside201 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 9)]⟩]
theorem check201v0 : row201v0.Check := by decide +kernel
def menu201 := menuSingle old200_ok row201v0 check201v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (1, 5)], terminals (6, 7) and (8, 9). -/
def first202 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second202 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside202 := together first202 second202
def row202v0 := book old202 outside202 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 3),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 6)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 8),(.inl 7)]⟩,⟨[],[(.inl 9)]⟩]
theorem check202v0 : row202v0.Check := by decide +kernel
def menu202 := menuSingle old202_ok row202v0 check202v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (1, 5)], terminals (6, 8) and (7, 9). -/
def first203 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second203 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside203 := together first203 second203
def row203v0 := book old202 outside203 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inr 2),.inl (.inr 3)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 10),(.inl 6)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 12),(.inl 9)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inl 2),(.inl 0),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check203v0 : row203v0.Check := by decide +kernel
def menu203 := menuSingle old202_ok row203v0 check203v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (1, 5)], terminals (6, 9) and (7, 8). -/
def first204 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second204 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside204 := together first204 second204
def row204v0 := book old202 outside204 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inl (.inl 2)),.inl (.inr 2),.inl (.inr 3)]
  [⟨[.inl (.inl (.inr 1))],[(.inl 7),(.inl 11)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 1)],[(.inl 4),(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩]
theorem check204v0 : row204v0.Check := by decide +kernel
def menu204 := menuSingle old202_ok row204v0 check204v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (2, 5)], terminals (6, 7) and (8, 9). -/
def first205 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second205 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside205 := together first205 second205
def row205v0 := book old205 outside205 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 0)),.inl (.inr 3),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[.inl (.inl (.inr 1))],[(.inl 7),(.inl 10)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 2),(.inl 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check205v0 : row205v0.Check := by decide +kernel
def menu205 := menuSingle old205_ok row205v0 check205v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 3), (2, 5)], terminals (6, 9) and (7, 8). -/
def first206 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 3)
def second206 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 2)
def outside206 := together first206 second206
def row206v0 := book old205 outside206 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inr 1),.inl (.inr 3),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 2))],[(.inl 11),(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inr 0))],[(.inr 0),(.inl 1),(.inl 6)]⟩]
theorem check206v0 : row206v0.Check := by decide +kernel
def menu206 := menuSingle old205_ok row206v0 check206v0

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5), (2, 5)], terminals (6, 7) and (8, 9). -/
def first207 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 1)
def second207 : Exterior .K33 4 0 1 := one (.inr 2) (.inr 3)
def outside207 := together first207 second207
def row207v0 := book old207 outside207 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 3)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2)],[(.inl 7),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inl (.inr 2))],[(.inl 2),(.inl 4),(.inl 12)]⟩]
theorem check207v0 : row207v0.Check := by decide +kernel
def menu207 := menuSingle old207_ok row207v0 check207v0

end Kuratowski.FiniteWitness.Bank
