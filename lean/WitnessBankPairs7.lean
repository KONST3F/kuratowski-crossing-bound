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

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (2, 5) and (6, 7). -/
def first339 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second339 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside339 := together first339 second339
def row339v0 := book old336 outside339 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inr 0),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 0),(.inl 5)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 10),(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check339v0 : row339v0.Check := by decide +kernel
def menu339 := menuSingle old336_ok row339v0 check339v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (2, 7) and (5, 6). -/
def first340 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 2)
def second340 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside340 := together first340 second340
def row340v0 := book old336 outside340 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 2)],[(.inr 0),(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check340v0 : row340v0.Check := by decide +kernel
def menu340 := menuSingle old336_ok row340v0 check340v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (4, 5) and (6, 7). -/
def first341 : Exterior .K5 3 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def second341 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside341 := together first341 second341
def row341v0 := book old336 outside341 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩]
theorem check341v0 : row341v0.Check := by decide +kernel
def menu341 := menuSingle old336_ok row341v0 check341v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (5, 6) and (5, 7). -/
def first343 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second343 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside343 := together first343 second343
def row343v0 := book old336 outside343 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 5),(.inl 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check343v0 : row343v0.Check := by decide +kernel
def menu343 := menuSingle old336_ok row343v0 check343v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3)], terminals (0, 5) and (6, 7). -/
def first345 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second345 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside345 := together first345 second345
def row345v0 := book old345 outside345 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 5)]⟩]
theorem check345v0 : row345v0.Check := by decide +kernel
def menu345 := menuSingle old345_ok row345v0 check345v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3)], terminals (1, 5) and (6, 7). -/
def first346 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second346 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside346 := together first346 second346
def row346v0 := book old345 outside346 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 5)]⟩]
theorem check346v0 : row346v0.Check := by decide +kernel
def menu346 := menuSingle old345_ok row346v0 check346v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3)], terminals (1, 6) and (5, 7). -/
def first347 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second347 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside347 := together first347 second347
def row347v0 := book old345 outside347 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (2 : Fin 5))],[(.inl 10),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩]
theorem check347v0 : row347v0.Check := by decide +kernel
def menu347 := menuSingle old345_ok row347v0 check347v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3)], terminals (4, 5) and (6, 7). -/
def first348 : Exterior .K5 3 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def second348 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside348 := together first348 second348
def row348v0 := book old345 outside348 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 0)]⟩]
theorem check348v0 : row348v0.Check := by decide +kernel
def menu348 := menuSingle old345_ok row348v0 check348v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3)], terminals (5, 6) and (5, 7). -/
def first349 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second349 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside349 := together first349 second349
def row349v0 := book old345 outside349 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 0)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 2)],[(.inl 5),(.inr 1)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 6),(.inl 0)]⟩]
theorem check349v0 : row349v0.Check := by decide +kernel
def menu349 := menuSingle old345_ok row349v0 check349v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 2)], terminals (0, 7) and (5, 6). -/
def first351 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 2)
def second351 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside351 := together first351 second351
def row351v0 := book old351 outside351 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 10),(.inl 12)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩]
theorem check351v0 : row351v0.Check := by decide +kernel
def menu351 := menuSingle old351_ok row351v0 check351v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 2)], terminals (3, 5) and (6, 7). -/
def first352 : Exterior .K5 3 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second352 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside352 := together first352 second352
def row352v0 := book old351 outside352 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 7)]⟩]
theorem check352v0 : row352v0.Check := by decide +kernel
def menu352 := menuSingle old351_ok row352v0 check352v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 2)], terminals (5, 6) and (5, 7). -/
def first353 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second353 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside353 := together first353 second353
def row353v0 := book old351 outside353 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 7)]⟩]
theorem check353v0 : row353v0.Check := by decide +kernel
def menu353 := menuSingle old351_ok row353v0 check353v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (0, 5) and (6, 7). -/
def first354 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second354 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside354 := together first354 second354
def row354v0 := book old354 outside354 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 8),(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check354v0 : row354v0.Check := by decide +kernel
def menu354 := menuSingle old354_ok row354v0 check354v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (0, 6) and (5, 7). -/
def first355 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second355 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside355 := together first355 second355
def row355v0 := book old354 outside355 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 1)],[(.inr 0),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩]
theorem check355v0 : row355v0.Check := by decide +kernel
def menu355 := menuSingle old354_ok row355v0 check355v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (0, 7) and (5, 6). -/
def first356 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 2)
def second356 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside356 := together first356 second356
def row356v0 := book old354 outside356 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (2 : Fin 5))],[(.inl 10),(.inl 3)]⟩,⟨[],[(.inl 8)]⟩]
theorem check356v0 : row356v0.Check := by decide +kernel
def menu356 := menuSingle old354_ok row356v0 check356v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (2, 5) and (6, 7). -/
def first357 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second357 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside357 := together first357 second357
def row357v0 := book old354 outside357 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 2),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check357v0 : row357v0.Check := by decide +kernel
def menu357 := menuSingle old354_ok row357v0 check357v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (2, 6) and (5, 7). -/
def first358 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def second358 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside358 := together first358 second358
def row358v0 := book old354 outside358 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩]
theorem check358v0 : row358v0.Check := by decide +kernel
def menu358 := menuSingle old354_ok row358v0 check358v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (2, 7) and (5, 6). -/
def first359 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 2)
def second359 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside359 := together first359 second359
def row359v0 := book old354 outside359 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 2)]⟩,⟨[],[(.inl 8)]⟩]
theorem check359v0 : row359v0.Check := by decide +kernel
def menu359 := menuSingle old354_ok row359v0 check359v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (4, 5) and (6, 7). -/
def first360 : Exterior .K5 3 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def second360 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside360 := together first360 second360
def row360v0 := book old354 outside360 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 2),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check360v0 : row360v0.Check := by decide +kernel
def menu360 := menuSingle old354_ok row360v0 check360v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (4, 6) and (5, 7). -/
def first361 : Exterior .K5 3 0 1 := one (.inl (4 : Fin 5)) (.inr 1)
def second361 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside361 := together first361 second361
def row361v0 := book old354 outside361 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 0)],[(.inl 2),(.inl 0),(.inr 1)]⟩]
theorem check361v0 : row361v0.Check := by decide +kernel
def menu361 := menuSingle old354_ok row361v0 check361v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (5, 6) and (5, 7). -/
def first362 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second362 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside362 := together first362 second362
def row362v0 := book old354 outside362 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 2),(.inl 5)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inr 1)]⟩]
theorem check362v0 : row362v0.Check := by decide +kernel
def menu362 := menuSingle old354_ok row362v0 check362v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3)], terminals (5, 6) and (6, 7). -/
def first363 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second363 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside363 := together first363 second363
def row363v0 := book old354 outside363 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 0),.inl (.inl (0 : Fin 5))],[(.inr 0),(.inl 0),(.inl 5)]⟩,⟨[],[(.inr 1)]⟩]
theorem check363v0 : row363v0.Check := by decide +kernel
def menu363 := menuSingle old354_ok row363v0 check363v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (0, 5) and (6, 7). -/
def first364 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second364 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside364 := together first364 second364
def row364v0 := book old364 outside364 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0),.inl (.inl (0 : Fin 5))],[(.inl 1),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check364v0 : row364v0.Check := by decide +kernel
def menu364 := menuSingle old364_ok row364v0 check364v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (0, 7) and (5, 6). -/
def first365 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 2)
def second365 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside365 := together first365 second365
def row365v0 := book old364 outside365 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inr 0),(.inl 2)]⟩]
theorem check365v0 : row365v0.Check := by decide +kernel
def menu365 := menuSingle old364_ok row365v0 check365v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (1, 5) and (6, 7). -/
def first366 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second366 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside366 := together first366 second366
def row366v0 := book old364 outside366 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0),.inl (.inl (0 : Fin 5))],[(.inr 0),(.inl 0),(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check366v0 : row366v0.Check := by decide +kernel
def menu366 := menuSingle old364_ok row366v0 check366v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (1, 6) and (5, 7). -/
def first367 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second367 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside367 := together first367 second367
def row367v0 := book old364 outside367 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check367v0 : row367v0.Check := by decide +kernel
def menu367 := menuSingle old364_ok row367v0 check367v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (1, 7) and (5, 6). -/
def first368 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 2)
def second368 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside368 := together first368 second368
def row368v0 := book old364 outside368 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1),.inl (.inr 0)],[(.inl 2),(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check368v0 : row368v0.Check := by decide +kernel
def menu368 := menuSingle old364_ok row368v0 check368v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (3, 5) and (6, 7). -/
def first369 : Exterior .K5 3 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second369 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside369 := together first369 second369
def row369v0 := book old364 outside369 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inl (1 : Fin 5)),.inl (.inr 0)],[(.inl 6),(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check369v0 : row369v0.Check := by decide +kernel
def menu369 := menuSingle old364_ok row369v0 check369v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (5, 6) and (5, 7). -/
def first371 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second371 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside371 := together first371 second371
def row371v0 := book old364 outside371 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 6),(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inr 0)]⟩]
theorem check371v0 : row371v0.Check := by decide +kernel
def menu371 := menuSingle old364_ok row371v0 check371v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (3, 4)], terminals (5, 7) and (6, 7). -/
def first372 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def second372 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside372 := together first372 second372
def row372v0 := book old364 outside372 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 5)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check372v0 : row372v0.Check := by decide +kernel
def menu372 := menuSingle old364_ok row372v0 check372v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (0, 1)], terminals (5, 6) and (7, 8). -/
def first373 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second373 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside373 := together first373 second373
def row373v0 := book old373 outside373 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2),.inl (.inr 3)],[(.inl 0),(.inr 0),(.inl 2),(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩]
theorem check373v0 : row373v0.Check := by decide +kernel
def menu373 := menuSingle old373_ok row373v0 check373v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (0, 1)], terminals (5, 7) and (6, 8). -/
def first374 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second374 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside374 := together first374 second374
def row374v0 := book old373 outside374 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 2),.inl (.inr 1),.inl (.inr 3)],[(.inl 0),(.inr 0),(.inl 2),(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩]
theorem check374v0 : row374v0.Check := by decide +kernel
def menu374 := menuSingle old373_ok row374v0 check374v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (0, 2)], terminals (5, 6) and (7, 8). -/
def first376 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second376 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside376 := together first376 second376
def row376v0 := book old376 outside376 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 3)],[(.inl 5),(.inr 1)]⟩]
theorem check376v0 : row376v0.Check := by decide +kernel
def menu376 := menuSingle old376_ok row376v0 check376v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (0, 2)], terminals (5, 7) and (6, 8). -/
def first377 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second377 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside377 := together first377 second377
def row377v0 := book old376 outside377 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 2),.inl (.inr 0),.inl (.inr 1)],[(.inl 3),(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 5)]⟩]
theorem check377v0 : row377v0.Check := by decide +kernel
def menu377 := menuSingle old376_ok row377v0 check377v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (0, 2)], terminals (5, 8) and (6, 7). -/
def first378 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second378 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside378 := together first378 second378
def row378v0 := book old376 outside378 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 2),.inl (.inr 1),.inl (.inr 0)],[(.inl 3),(.inr 1),(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 5)]⟩]
theorem check378v0 : row378v0.Check := by decide +kernel
def menu378 := menuSingle old376_ok row378v0 check378v0

end Kuratowski.FiniteWitness.Bank
