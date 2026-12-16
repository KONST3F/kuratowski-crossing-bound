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

/-- 6 old nodes; cuts [(0, 3), (0, 4), (1, 5), (2, 5)], terminals (6, 8) and (7, 9). -/
def first208 : Exterior .K33 4 0 1 := one (.inr 0) (.inr 2)
def second208 : Exterior .K33 4 0 1 := one (.inr 1) (.inr 3)
def outside208 := together first208 second208
def row208v0 := book old207 outside208 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inr 2),.inl (.inl (.inr 1)),.inl (.inr 0),.inl (.inr 3)]
  [⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 9),(.inl 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 8),(.inl 12)]⟩]
theorem check208v0 : row208v0.Check := by decide +kernel
def menu208 := menuSingle old207_ok row208v0 check208v0

/-- 5 old nodes; cuts [], terminals (0, 1) and (0, 2). -/
def first254 : Exterior .K5 0 0 1 := one (.inl (0 : Fin 5)) (.inl (1 : Fin 5))
def second254 : Exterior .K5 0 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def outside254 := together first254 second254
def row254v0 := book old254 outside254 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check254v0 : row254v0.Check := by decide +kernel
def menu254 := menuSingle old254_ok row254v0 check254v0

/-- 5 old nodes; cuts [], terminals (0, 1) and (2, 3). -/
def first255 : Exterior .K5 0 0 1 := one (.inl (0 : Fin 5)) (.inl (1 : Fin 5))
def second255 : Exterior .K5 0 0 1 := one (.inl (2 : Fin 5)) (.inl (3 : Fin 5))
def outside255 := together first255 second255
def row255v0 := book old254 outside255 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check255v0 : row255v0.Check := by decide +kernel
def menu255 := menuSingle old254_ok row255v0 check255v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 1) and (2, 5). -/
def first257 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inl (1 : Fin 5))
def second257 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside257 := together first257 second257
def row257v0 := book old257 outside257 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check257v0 : row257v0.Check := by decide +kernel
def menu257 := menuSingle old257_ok row257v0 check257v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 2) and (0, 5). -/
def first258 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def second258 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def outside258 := together first258 second258
def row258v0 := book old257 outside258 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check258v0 : row258v0.Check := by decide +kernel
def menu258 := menuSingle old257_ok row258v0 check258v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 2) and (1, 5). -/
def first259 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def second259 : Exterior .K5 1 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def outside259 := together first259 second259
def row259v0 := book old257 outside259 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check259v0 : row259v0.Check := by decide +kernel
def menu259 := menuSingle old257_ok row259v0 check259v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 2) and (3, 5). -/
def first261 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def second261 : Exterior .K5 1 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def outside261 := together first261 second261
def row261v0 := book old257 outside261 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check261v0 : row261v0.Check := by decide +kernel
def menu261 := menuSingle old257_ok row261v0 check261v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 5) and (1, 5). -/
def first262 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second262 : Exterior .K5 1 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def outside262 := together first262 second262
def row262v0 := book old257 outside262 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inr 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check262v0 : row262v0.Check := by decide +kernel
def menu262 := menuSingle old257_ok row262v0 check262v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 5) and (2, 3). -/
def first263 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second263 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inl (3 : Fin 5))
def outside263 := together first263 second263
def row263v0 := book old257 outside263 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check263v0 : row263v0.Check := by decide +kernel
def menu263 := menuSingle old257_ok row263v0 check263v0

/-- 5 old nodes; cuts [(0, 1)], terminals (0, 5) and (2, 5). -/
def first264 : Exterior .K5 1 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second264 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside264 := together first264 second264
def row264v0 := book old257 outside264 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check264v0 : row264v0.Check := by decide +kernel
def menu264 := menuSingle old257_ok row264v0 check264v0

/-- 5 old nodes; cuts [(0, 1)], terminals (2, 3) and (2, 5). -/
def first265 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inl (3 : Fin 5))
def second265 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside265 := together first265 second265
def row265v0 := book old257 outside265 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check265v0 : row265v0.Check := by decide +kernel
def menu265 := menuSingle old257_ok row265v0 check265v0

/-- 5 old nodes; cuts [(0, 1)], terminals (2, 5) and (3, 5). -/
def first267 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second267 : Exterior .K5 1 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def outside267 := together first267 second267
def row267v0 := book old257 outside267 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 0)]⟩]
theorem check267v0 : row267v0.Check := by decide +kernel
def menu267 := menuSingle old257_ok row267v0 check267v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 2) and (5, 6). -/
def first269 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def second269 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside269 := together first269 second269
def row269v0 := book old269 outside269 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check269v0 : row269v0.Check := by decide +kernel
def menu269 := menuSingle old269_ok row269v0 check269v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 5) and (1, 6). -/
def first271 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second271 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def outside271 := together first271 second271
def row271v0 := book old269 outside271 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check271v0 : row271v0.Check := by decide +kernel
def menu271 := menuSingle old269_ok row271v0 check271v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 5) and (2, 6). -/
def first272 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second272 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def outside272 := together first272 second272
def row272v0 := book old269 outside272 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check272v0 : row272v0.Check := by decide +kernel
def menu272 := menuSingle old269_ok row272v0 check272v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 5) and (5, 6). -/
def first273 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second273 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside273 := together first273 second273
def row273v0 := book old269 outside273 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check273v0 : row273v0.Check := by decide +kernel
def menu273 := menuSingle old269_ok row273v0 check273v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 6) and (1, 5). -/
def first274 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second274 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def outside274 := together first274 second274
def row274v0 := book old269 outside274 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check274v0 : row274v0.Check := by decide +kernel
def menu274 := menuSingle old269_ok row274v0 check274v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (0, 6) and (2, 5). -/
def first275 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second275 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside275 := together first275 second275
def row275v0 := book old269 outside275 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1)],[(.inr 0),(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check275v0 : row275v0.Check := by decide +kernel
def menu275 := menuSingle old269_ok row275v0 check275v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (2, 3) and (5, 6). -/
def first277 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inl (3 : Fin 5))
def second277 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside277 := together first277 second277
def row277v0 := book old269 outside277 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check277v0 : row277v0.Check := by decide +kernel
def menu277 := menuSingle old269_ok row277v0 check277v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (2, 5) and (3, 6). -/
def first279 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second279 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 1)
def outside279 := together first279 second279
def row279v0 := book old269 outside279 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 0),(.inl 5)]⟩,⟨[],[(.inl 1)]⟩]
theorem check279v0 : row279v0.Check := by decide +kernel
def menu279 := menuSingle old269_ok row279v0 check279v0

/-- 5 old nodes; cuts [(0, 1), (0, 1)], terminals (2, 5) and (5, 6). -/
def first280 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second280 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside280 := together first280 second280
def row280v0 := book old269 outside280 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩]
theorem check280v0 : row280v0.Check := by decide +kernel
def menu280 := menuSingle old269_ok row280v0 check280v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 1) and (5, 6). -/
def first281 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (1 : Fin 5))
def second281 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside281 := together first281 second281
def row281v0 := book old281 outside281 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check281v0 : row281v0.Check := by decide +kernel
def menu281 := menuSingle old281_ok row281v0 check281v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 3) and (5, 6). -/
def first282 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (3 : Fin 5))
def second282 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside282 := together first282 second282
def row282v0 := book old281 outside282 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩]
theorem check282v0 : row282v0.Check := by decide +kernel
def menu282 := menuSingle old281_ok row282v0 check282v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 5) and (0, 6). -/
def first283 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second283 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def outside283 := together first283 second283
def row283v0 := book old281 outside283 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check283v0 : row283v0.Check := by decide +kernel
def menu283 := menuSingle old281_ok row283v0 check283v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 5) and (2, 6). -/
def first285 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second285 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def outside285 := together first285 second285
def row285v0 := book old281 outside285 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check285v0 : row285v0.Check := by decide +kernel
def menu285 := menuSingle old281_ok row285v0 check285v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 5) and (3, 6). -/
def first286 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second286 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 1)
def outside286 := together first286 second286
def row286v0 := book old281 outside286 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩]
theorem check286v0 : row286v0.Check := by decide +kernel
def menu286 := menuSingle old281_ok row286v0 check286v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (0, 5) and (5, 6). -/
def first287 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second287 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside287 := together first287 second287
def row287v0 := book old281 outside287 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩]
theorem check287v0 : row287v0.Check := by decide +kernel
def menu287 := menuSingle old281_ok row287v0 check287v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 3) and (5, 6). -/
def first289 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inl (3 : Fin 5))
def second289 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside289 := together first289 second289
def row289v0 := book old281 outside289 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩]
theorem check289v0 : row289v0.Check := by decide +kernel
def menu289 := menuSingle old281_ok row289v0 check289v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 5) and (2, 6). -/
def first291 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second291 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def outside291 := together first291 second291
def row291v0 := book old281 outside291 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check291v0 : row291v0.Check := by decide +kernel
def menu291 := menuSingle old281_ok row291v0 check291v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 5) and (3, 6). -/
def first292 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second292 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 1)
def outside292 := together first292 second292
def row292v0 := book old281 outside292 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩]
theorem check292v0 : row292v0.Check := by decide +kernel
def menu292 := menuSingle old281_ok row292v0 check292v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 5) and (5, 6). -/
def first293 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second293 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside293 := together first293 second293
def row293v0 := book old281 outside293 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩]
theorem check293v0 : row293v0.Check := by decide +kernel
def menu293 := menuSingle old281_ok row293v0 check293v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 6) and (2, 5). -/
def first294 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second294 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside294 := together first294 second294
def row294v0 := book old281 outside294 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check294v0 : row294v0.Check := by decide +kernel
def menu294 := menuSingle old281_ok row294v0 check294v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 6) and (3, 5). -/
def first295 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second295 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def outside295 := together first295 second295
def row295v0 := book old281 outside295 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩]
theorem check295v0 : row295v0.Check := by decide +kernel
def menu295 := menuSingle old281_ok row295v0 check295v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (1, 6) and (5, 6). -/
def first296 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second296 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside296 := together first296 second296
def row296v0 := book old281 outside296 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩]
theorem check296v0 : row296v0.Check := by decide +kernel
def menu296 := menuSingle old281_ok row296v0 check296v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (3, 5) and (3, 6). -/
def first298 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second298 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 1)
def outside298 := together first298 second298
def row298v0 := book old281 outside298 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 6),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check298v0 : row298v0.Check := by decide +kernel
def menu298 := menuSingle old281_ok row298v0 check298v0

end Kuratowski.FiniteWitness.Bank
