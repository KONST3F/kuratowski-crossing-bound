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

/-- 6 old nodes; cuts [], terminals (0, 3) and (0, 1, 2). -/
def first209 : Exterior .K33 0 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second209 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def outside209 := together first209 second209
def row209v0 := book old4 outside209 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 3)]⟩]
theorem check209v0 : row209v0.Check := by decide +kernel
def row209v1 := book old4 outside209 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 3)]⟩]
theorem check209v1 : row209v1.Check := by decide +kernel
def all209 : Fin 2 → Book old4 outside209 := fun i => ([row209v0,row209v1] : List (Book old4 outside209)).getD i.val (row209v0)
theorem valid209 : ∀ i, (all209 i).Check := by
  intro i
  fin_cases i
  · exact check209v0
  · exact check209v1
theorem separate209 : DistinctMasks all209 := by decide +kernel
def menu209 := menuOfBooks old4_ok all209 valid209 separate209

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (0, 1, 2). -/
def first210 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second210 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside210 := together first210 second210
def row210v0 := book old10 outside210 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 3)]⟩]
theorem check210v0 : row210v0.Check := by decide +kernel
def row210v1 := book old10 outside210 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 3)]⟩]
theorem check210v1 : row210v1.Check := by decide +kernel
def all210 : Fin 2 → Book old10 outside210 := fun i => ([row210v0,row210v1] : List (Book old10 outside210)).getD i.val (row210v0)
theorem valid210 : ∀ i, (all210 i).Check := by
  intro i
  fin_cases i
  · exact check210v0
  · exact check210v1
theorem separate210 : DistinctMasks all210 := by decide +kernel
def menu210 := menuOfBooks old10_ok all210 valid210 separate210

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (3, 4, 5). -/
def first217 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second217 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 1)).getD i.val ((.inl (.inr 0))))
def outside217 := together first217 second217
def row217v0 := book old10 outside217 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check217v0 : row217v0.Check := by decide +kernel
def row217v1 := book old10 outside217 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check217v1 : row217v1.Check := by decide +kernel
def all217 : Fin 2 → Book old10 outside217 := fun i => ([row217v0,row217v1] : List (Book old10 outside217)).getD i.val (row217v0)
theorem valid217 : ∀ i, (all217 i).Check := by
  intro i
  fin_cases i
  · exact check217v0
  · exact check217v1
theorem separate217 : DistinctMasks all217 := by decide +kernel
def menu217 := menuOfBooks old10_ok all217 valid217 separate217

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (0, 1, 2). -/
def first220 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second220 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside220 := together first220 second220
def row220v0 := book old10 outside220 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩,⟨[],[(.inr 3)]⟩]
theorem check220v0 : row220v0.Check := by decide +kernel
def row220v1 := book old10 outside220 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩,⟨[],[(.inr 3)]⟩]
theorem check220v1 : row220v1.Check := by decide +kernel
def all220 : Fin 2 → Book old10 outside220 := fun i => ([row220v0,row220v1] : List (Book old10 outside220)).getD i.val (row220v0)
theorem valid220 : ∀ i, (all220 i).Check := by
  intro i
  fin_cases i
  · exact check220v0
  · exact check220v1
theorem separate220 : DistinctMasks all220 := by decide +kernel
def menu220 := menuOfBooks old10_ok all220 valid220 separate220

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (3, 4, 5). -/
def first230 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second230 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 1)).getD i.val ((.inl (.inr 0))))
def outside230 := together first230 second230
def row230v0 := book old10 outside230 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check230v0 : row230v0.Check := by decide +kernel
def row230v1 := book old10 outside230 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 0),(.inl 0),(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check230v1 : row230v1.Check := by decide +kernel
def all230 : Fin 2 → Book old10 outside230 := fun i => ([row230v0,row230v1] : List (Book old10 outside230)).getD i.val (row230v0)
theorem valid230 : ∀ i, (all230 i).Check := by
  intro i
  fin_cases i
  · exact check230v0
  · exact check230v1
theorem separate230 : DistinctMasks all230 := by decide +kernel
def menu230 := menuOfBooks old10_ok all230 valid230 separate230

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (6, 7) and (0, 1, 2). -/
def first233 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second233 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside233 := together first233 second233
def row233v0 := book old32 outside233 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 3)]⟩]
theorem check233v0 : row233v0.Check := by decide +kernel
def row233v1 := book old32 outside233 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 0),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 3)]⟩]
theorem check233v1 : row233v1.Check := by decide +kernel
def all233 : Fin 2 → Book old32 outside233 := fun i => ([row233v0,row233v1] : List (Book old32 outside233)).getD i.val (row233v0)
theorem valid233 : ∀ i, (all233 i).Check := by
  intro i
  fin_cases i
  · exact check233v0
  · exact check233v1
theorem separate233 : DistinctMasks all233 := by decide +kernel
def menu233 := menuOfBooks old32_ok all233 valid233 separate233

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (0, 1, 2). -/
def first238 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second238 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside238 := together first238 second238
def row238v0 := book old50 outside238 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 6),(.inl 3)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 0)],[(.inl 8),(.inl 1),(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check238v0 : row238v0.Check := by decide +kernel
def row238v1 := book old50 outside238 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 0)],[(.inl 5),(.inl 1),(.inr 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 3)]⟩,⟨[],[(.inr 3)]⟩]
theorem check238v1 : row238v1.Check := by decide +kernel
def all238 : Fin 2 → Book old50 outside238 := fun i => ([row238v0,row238v1] : List (Book old50 outside238)).getD i.val (row238v0)
theorem valid238 : ∀ i, (all238 i).Check := by
  intro i
  fin_cases i
  · exact check238v0
  · exact check238v1
theorem separate238 : DistinctMasks all238 := by decide +kernel
def menu238 := menuOfBooks old50_ok all238 valid238 separate238

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (3, 4, 5). -/
def first241 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second241 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 2)).getD i.val ((.inl (.inr 0))))
def outside241 := together first241 second241
def row241v0 := book old50 outside241 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 2)),.inl (.inr 1),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check241v0 : row241v0.Check := by decide +kernel
def row241v1 := book old50 outside241 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inr 1),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check241v1 : row241v1.Check := by decide +kernel
def all241 : Fin 2 → Book old50 outside241 := fun i => ([row241v0,row241v1] : List (Book old50 outside241)).getD i.val (row241v0)
theorem valid241 : ∀ i, (all241 i).Check := by
  intro i
  fin_cases i
  · exact check241v0
  · exact check241v1
theorem separate241 : DistinctMasks all241 := by decide +kernel
def menu241 := menuOfBooks old50_ok all241 valid241 separate241

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (6, 7) and (0, 1, 2). -/
def first245 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second245 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside245 := together first245 second245
def row245v0 := book old79 outside245 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 1),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 2),(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 0)],[(.inl 8),(.inl 1),(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check245v0 : row245v0.Check := by decide +kernel
def row245v1 := book old79 outside245 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 0),.inl (.inr 1)],[(.inl 4),(.inl 1),(.inr 0),(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 3)]⟩]
theorem check245v1 : row245v1.Check := by decide +kernel
def all245 : Fin 2 → Book old79 outside245 := fun i => ([row245v0,row245v1] : List (Book old79 outside245)).getD i.val (row245v0)
theorem valid245 : ∀ i, (all245 i).Check := by
  intro i
  fin_cases i
  · exact check245v0
  · exact check245v1
theorem separate245 : DistinctMasks all245 := by decide +kernel
def menu245 := menuOfBooks old79_ok all245 valid245 separate245

/-- 6 old nodes; cuts [], terminals (0, 1, 2) and (0, 1, 2). -/
def first249 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def second249 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def outside249 := together first249 second249
def row249v0 := book old4 outside249 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inr 0,.inr 1]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 5)]⟩]
theorem check249v0 : row249v0.Check := by decide +kernel
def row249v1 := book old4 outside249 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inr 0,.inr 1]
  [⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 5)]⟩]
theorem check249v1 : row249v1.Check := by decide +kernel
def row249v2 := book old4 outside249 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inr 0,.inr 1]
  [⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 5)]⟩]
theorem check249v2 : row249v2.Check := by decide +kernel
def all249 : Fin 3 → Book old4 outside249 := fun i => ([row249v0,row249v1,row249v2] : List (Book old4 outside249)).getD i.val (row249v0)
theorem valid249 : ∀ i, (all249 i).Check := by
  intro i
  fin_cases i
  · exact check249v0
  · exact check249v1
  · exact check249v2
theorem separate249 : DistinctMasks all249 := by decide +kernel
def menu249 := menuOfBooks old4_ok all249 valid249 separate249

/-- 6 old nodes; cuts [], terminals (0, 1, 2) and (3, 4, 5). -/
def first250 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inl 2))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def second250 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 0)).getD i.val ((.inl (.inr 0))))
def outside250 := together first250 second250
def row250v0 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 4)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inr 5),(.inl 2),(.inr 0)]⟩]
theorem check250v0 : row250v0.Check := by decide +kernel
def row250v1 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 1)),.inl (.inl (.inl 0))],[(.inr 4),(.inl 1),(.inr 0)]⟩]
theorem check250v1 : row250v1.Check := by decide +kernel
def row250v2 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inr 1,.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inl (.inl 2))],[(.inr 3),(.inl 6),(.inr 2)]⟩]
theorem check250v2 : row250v2.Check := by decide +kernel
def row250v3 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inl (.inl 1))],[(.inr 3),(.inl 3),(.inr 1)]⟩]
theorem check250v3 : row250v3.Check := by decide +kernel
def row250v4 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inl (.inl 0))],[(.inr 3),(.inl 0),(.inr 0)]⟩]
theorem check250v4 : row250v4.Check := by decide +kernel
def row250v5 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 1)),.inl (.inl (.inl 1))],[(.inr 4),(.inl 4),(.inr 1)]⟩]
theorem check250v5 : row250v5.Check := by decide +kernel
def row250v6 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 5)]⟩,⟨[.inl (.inl (.inr 1)),.inl (.inl (.inl 2))],[(.inr 4),(.inl 7),(.inr 2)]⟩]
theorem check250v6 : row250v6.Check := by decide +kernel
def row250v7 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[],[(.inl 0)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 4)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 1))],[(.inr 5),(.inl 5),(.inr 1)]⟩]
theorem check250v7 : row250v7.Check := by decide +kernel
def row250v8 := book old4 outside250 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inr 1,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[],[(.inl 0)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inr 4)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 2))],[(.inr 5),(.inl 8),(.inr 2)]⟩]
theorem check250v8 : row250v8.Check := by decide +kernel
def all250 : Fin 9 → Book old4 outside250 := fun i => ([row250v0,row250v1,row250v2,row250v3,row250v4,row250v5,row250v6,row250v7,row250v8] : List (Book old4 outside250)).getD i.val (row250v0)
theorem valid250 : ∀ i, (all250 i).Check := by
  intro i
  fin_cases i
  · exact check250v0
  · exact check250v1
  · exact check250v2
  · exact check250v3
  · exact check250v4
  · exact check250v5
  · exact check250v6
  · exact check250v7
  · exact check250v8
theorem separate250 : DistinctMasks all250 := by decide +kernel
def menu250 := menuOfBooks old4_ok all250 valid250 separate250

/-- 5 old nodes; cuts [(0, 1)], terminals (2, 5) and (0, 1, 2). -/
def first413 : Exterior .K5 1 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second413 : Exterior .K5 1 1 3 := three (fun i => ([(.inl (0 : Fin 5)),(.inl (1 : Fin 5)),(.inl (2 : Fin 5))] : List (Address .K5 1)).getD i.val ((.inl (0 : Fin 5))))
def outside413 := together first413 second413
def row413v0 := book old257 outside413 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 8),(.inl 10)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check413v0 : row413v0.Check := by decide +kernel
def row413v1 := book old257 outside413 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 6),(.inl 10)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check413v1 : row413v1.Check := by decide +kernel
def all413 : Fin 2 → Book old257 outside413 := fun i => ([row413v0,row413v1] : List (Book old257 outside413)).getD i.val (row413v0)
theorem valid413 : ∀ i, (all413 i).Check := by
  intro i
  fin_cases i
  · exact check413v0
  · exact check413v1
theorem separate413 : DistinctMasks all413 := by decide +kernel
def menu413 := menuOfBooks old257_ok all413 valid413 separate413

end Kuratowski.FiniteWitness.Bank
