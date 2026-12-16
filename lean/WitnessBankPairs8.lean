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

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (2, 3)], terminals (5, 6) and (7, 8). -/
def first379 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second379 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside379 := together first379 second379
def row379v0 := book old379 outside379 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 0),.inl (.inr 1)],[(.inl 6),(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩]
theorem check379v0 : row379v0.Check := by decide +kernel
def menu379 := menuSingle old379_ok row379v0 check379v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1), (2, 3)], terminals (5, 7) and (6, 8). -/
def first380 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second380 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside380 := together first380 second380
def row380v0 := book old379 outside380 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 0)],[(.inl 6),(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 2)]⟩]
theorem check380v0 : row380v0.Check := by decide +kernel
def menu380 := menuSingle old379_ok row380v0 check380v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (0, 2)], terminals (5, 6) and (7, 8). -/
def first381 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second381 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside381 := together first381 second381
def row381v0 := book old381 outside381 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[.inl (.inr 2),.inl (.inr 3)],[(.inl 3),(.inr 1),(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩]
theorem check381v0 : row381v0.Check := by decide +kernel
def menu381 := menuSingle old381_ok row381v0 check381v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (0, 2)], terminals (5, 7) and (6, 8). -/
def first382 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second382 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside382 := together first382 second382
def row382v0 := book old381 outside382 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 2),.inl (.inr 0)],[(.inl 3),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 3)],[(.inl 5),(.inr 1)]⟩]
theorem check382v0 : row382v0.Check := by decide +kernel
def menu382 := menuSingle old381_ok row382v0 check382v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (0, 2)], terminals (5, 8) and (6, 7). -/
def first383 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second383 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside383 := together first383 second383
def row383v0 := book old381 outside383 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 2),.inl (.inr 1)],[(.inl 3),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 3)],[(.inl 0),(.inr 0),(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩]
theorem check383v0 : row383v0.Check := by decide +kernel
def menu383 := menuSingle old381_ok row383v0 check383v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (0, 3)], terminals (5, 6) and (7, 8). -/
def first384 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second384 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside384 := together first384 second384
def row384v0 := book old384 outside384 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 2)],[(.inl 4),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 6)]⟩]
theorem check384v0 : row384v0.Check := by decide +kernel
def menu384 := menuSingle old384_ok row384v0 check384v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (0, 3)], terminals (5, 7) and (6, 8). -/
def first385 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second385 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside385 := together first385 second385
def row385v0 := book old384 outside385 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 2),.inl (.inr 0)],[(.inl 4),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 5),(.inl 7)]⟩,⟨[],[(.inr 1)]⟩]
theorem check385v0 : row385v0.Check := by decide +kernel
def menu385 := menuSingle old384_ok row385v0 check385v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (1, 2)], terminals (5, 7) and (6, 8). -/
def first387 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second387 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside387 := together first387 second387
def row387v0 := book old387 outside387 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2),.inl (.inr 0),.inl (.inr 1)],[(.inl 3),(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩]
theorem check387v0 : row387v0.Check := by decide +kernel
def menu387 := menuSingle old387_ok row387v0 check387v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (1, 2)], terminals (5, 8) and (6, 7). -/
def first388 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second388 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside388 := together first388 second388
def row388v0 := book old387 outside388 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2),.inl (.inr 1),.inl (.inr 0)],[(.inl 3),(.inr 1),(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩]
theorem check388v0 : row388v0.Check := by decide +kernel
def menu388 := menuSingle old387_ok row388v0 check388v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (1, 3)], terminals (5, 6) and (7, 8). -/
def first389 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second389 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside389 := together first389 second389
def row389v0 := book old389 outside389 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 9),(.inl 13)]⟩,⟨[],[(.inr 1)]⟩]
theorem check389v0 : row389v0.Check := by decide +kernel
def menu389 := menuSingle old389_ok row389v0 check389v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (1, 3)], terminals (5, 7) and (6, 8). -/
def first390 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second390 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside390 := together first390 second390
def row390v0 := book old389 outside390 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 3),(.inl 6)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩]
theorem check390v0 : row390v0.Check := by decide +kernel
def menu390 := menuSingle old389_ok row390v0 check390v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (1, 3)], terminals (5, 8) and (6, 7). -/
def first391 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second391 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside391 := together first391 second391
def row391v0 := book old389 outside391 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 3),(.inl 6)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩]
theorem check391v0 : row391v0.Check := by decide +kernel
def menu391 := menuSingle old389_ok row391v0 check391v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (2, 3)], terminals (5, 6) and (7, 8). -/
def first392 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second392 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside392 := together first392 second392
def row392v0 := book old392 outside392 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 11)]⟩]
theorem check392v0 : row392v0.Check := by decide +kernel
def menu392 := menuSingle old392_ok row392v0 check392v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (2, 3)], terminals (5, 7) and (6, 8). -/
def first393 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second393 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside393 := together first393 second393
def row393v0 := book old392 outside393 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 2),.inl (.inr 0)],[(.inl 6),(.inl 3),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩]
theorem check393v0 : row393v0.Check := by decide +kernel
def menu393 := menuSingle old392_ok row393v0 check393v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (2, 3)], terminals (5, 8) and (6, 7). -/
def first394 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second394 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside394 := together first394 second394
def row394v0 := book old392 outside394 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 2)],[(.inl 6),(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩]
theorem check394v0 : row394v0.Check := by decide +kernel
def menu394 := menuSingle old392_ok row394v0 check394v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (3, 4)], terminals (5, 6) and (7, 8). -/
def first395 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second395 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside395 := together first395 second395
def row395v0 := book old395 outside395 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inl (0 : Fin 5))],[(.inl 2),(.inr 0),(.inl 0),(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inr 1)]⟩]
theorem check395v0 : row395v0.Check := by decide +kernel
def menu395 := menuSingle old395_ok row395v0 check395v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (3, 4)], terminals (5, 7) and (6, 8). -/
def first396 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second396 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside396 := together first396 second396
def row396v0 := book old395 outside396 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 7),(.inl 9)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 1),(.inl 1),(.inr 0)]⟩]
theorem check396v0 : row396v0.Check := by decide +kernel
def menu396 := menuSingle old395_ok row396v0 check396v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2), (3, 4)], terminals (5, 8) and (6, 7). -/
def first397 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second397 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside397 := together first397 second397
def row397v0 := book old395 outside397 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 7),(.inl 9)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩]
theorem check397v0 : row397v0.Check := by decide +kernel
def menu397 := menuSingle old395_ok row397v0 check397v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3), (2, 3)], terminals (5, 6) and (7, 8). -/
def first398 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second398 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside398 := together first398 second398
def row398v0 := book old398 outside398 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 2),.inl (.inr 3)],[(.inl 9),(.inr 1),(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩]
theorem check398v0 : row398v0.Check := by decide +kernel
def menu398 := menuSingle old398_ok row398v0 check398v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3), (2, 3)], terminals (5, 7) and (6, 8). -/
def first399 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second399 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside399 := together first399 second399
def row399v0 := book old398 outside399 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (2 : Fin 5)),.inl (.inr 0),.inl (.inr 3),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 2)]
  [⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 6),(.inl 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 0),(.inl 5)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 11),(.inl 13)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 10)]⟩]
theorem check399v0 : row399v0.Check := by decide +kernel
def menu399 := menuSingle old398_ok row399v0 check399v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3), (2, 4)], terminals (5, 7) and (6, 8). -/
def first401 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second401 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside401 := together first401 second401
def row401v0 := book old401 outside401 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inr 2)],[(.inr 1),(.inl 1),(.inr 0),(.inl 10)]⟩,⟨[],[(.inl 12)]⟩]
theorem check401v0 : row401v0.Check := by decide +kernel
def menu401 := menuSingle old401_ok row401v0 check401v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3), (0, 4)], terminals (5, 6) and (7, 8). -/
def first402 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second402 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside402 := together first402 second402
def row402v0 := book old402 outside402 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 2)],[(.inr 1),(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 6),(.inl 2)]⟩]
theorem check402v0 : row402v0.Check := by decide +kernel
def menu402 := menuSingle old402_ok row402v0 check402v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3), (1, 2)], terminals (5, 6) and (7, 8). -/
def first403 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second403 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside403 := together first403 second403
def row403v0 := book old403 outside403 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 3),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 1),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (2 : Fin 5))],[(.inl 8),(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check403v0 : row403v0.Check := by decide +kernel
def menu403 := menuSingle old403_ok row403v0 check403v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3), (1, 2)], terminals (5, 7) and (6, 8). -/
def first404 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second404 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside404 := together first404 second404
def row404v0 := book old403 outside404 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inr 3)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (2 : Fin 5))],[(.inl 11),(.inl 8)]⟩]
theorem check404v0 : row404v0.Check := by decide +kernel
def menu404 := menuSingle old403_ok row404v0 check404v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3), (1, 4)], terminals (5, 6) and (7, 8). -/
def first405 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second405 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside405 := together first405 second405
def row405v0 := book old405 outside405 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 3),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 1),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (2 : Fin 5))],[(.inl 11),(.inl 12)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check405v0 : row405v0.Check := by decide +kernel
def menu405 := menuSingle old405_ok row405v0 check405v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (0, 3), (1, 4)], terminals (5, 8) and (6, 7). -/
def first406 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second406 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside406 := together first406 second406
def row406v0 := book old405 outside406 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 3)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 0)],[(.inl 4),(.inl 0),(.inr 0)]⟩]
theorem check406v0 : row406v0.Check := by decide +kernel
def menu406 := menuSingle old405_ok row406v0 check406v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 2), (3, 4)], terminals (5, 6) and (7, 8). -/
def first407 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second407 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside407 := together first407 second407
def row407v0 := book old407 outside407 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inr 3),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inl (0 : Fin 5))],[(.inl 1),(.inr 0),(.inl 2),(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inr 1)]⟩]
theorem check407v0 : row407v0.Check := by decide +kernel
def menu407 := menuSingle old407_ok row407v0 check407v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3), (2, 3)], terminals (5, 6) and (7, 8). -/
def first408 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second408 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside408 := together first408 second408
def row408v0 := book old408 outside408 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inr 3)]
  [⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[.inl (.inr 2)],[(.inl 7),(.inr 1)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 2)]⟩,⟨[],[(.inl 11)]⟩]
theorem check408v0 : row408v0.Check := by decide +kernel
def menu408 := menuSingle old408_ok row408v0 check408v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3), (2, 3)], terminals (5, 8) and (6, 7). -/
def first409 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second409 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside409 := together first409 second409
def row409v0 := book old408 outside409 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inr 3)]
  [⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩]
theorem check409v0 : row409v0.Check := by decide +kernel
def menu409 := menuSingle old408_ok row409v0 check409v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3), (2, 4)], terminals (5, 6) and (7, 8). -/
def first410 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 1)
def second410 : Exterior .K5 4 0 1 := one (.inr 2) (.inr 3)
def outside410 := together first410 second410
def row410v0 := book old410 outside410 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 1),(.inr 0),(.inl 3)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 1)]⟩]
theorem check410v0 : row410v0.Check := by decide +kernel
def menu410 := menuSingle old410_ok row410v0 check410v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3), (2, 4)], terminals (5, 7) and (6, 8). -/
def first411 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 2)
def second411 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 3)
def outside411 := together first411 second411
def row411v0 := book old410 outside411 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 3),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 13)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 1),.inl (.inl (0 : Fin 5)),.inl (.inr 0)],[(.inr 1),(.inl 2),(.inl 0),(.inr 0)]⟩]
theorem check411v0 : row411v0.Check := by decide +kernel
def menu411 := menuSingle old410_ok row411v0 check411v0

/-- 5 old nodes; cuts [(0, 1), (0, 2), (1, 3), (2, 4)], terminals (5, 8) and (6, 7). -/
def first412 : Exterior .K5 4 0 1 := one (.inr 0) (.inr 3)
def second412 : Exterior .K5 4 0 1 := one (.inr 1) (.inr 2)
def outside412 := together first412 second412
def row412v0 := book old410 outside412 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inr 3)]
  [⟨[],[(.inl 10)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 13)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 5),(.inl 2)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (1 : Fin 5)),.inl (.inr 0)],[(.inl 7),(.inl 1),(.inr 0)]⟩]
theorem check412v0 : row412v0.Check := by decide +kernel
def menu412 := menuSingle old410_ok row412v0 check412v0

end Kuratowski.FiniteWitness.Bank
