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

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (0, 1, 4). -/
def first212 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second212 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 1))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside212 := together first212 second212
def row212v0 := book old10 outside212 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 8),(.inr 3)]⟩]
theorem check212v0 : row212v0.Check := by decide +kernel
def menu212 := menuSingle old10_ok row212v0 check212v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (0, 4, 5). -/
def first215 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second215 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside215 := together first215 second215
def row215v0 := book old10 outside215 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inl 0)),.inl (.inr 0)],[(.inr 1),(.inr 0),(.inl 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check215v0 : row215v0.Check := by decide +kernel
def menu215 := menuSingle old10_ok row215v0 check215v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (1, 2, 6). -/
def first216 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second216 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inl 2)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inl 1))))
def outside216 := together first216 second216
def row216v0 := book old10 outside216 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inr 0,.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 6)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 2),(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check216v0 : row216v0.Check := by decide +kernel
def menu216 := menuSingle old10_ok row216v0 check216v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (3, 4, 6). -/
def first218 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second218 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inr 0))))
def outside218 := together first218 second218
def row218v0 := book old10 outside218 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inr 3),(.inr 0),(.inl 3)]⟩]
theorem check218v0 : row218v0.Check := by decide +kernel
def menu218 := menuSingle old10_ok row218v0 check218v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (4, 5, 6). -/
def first219 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second219 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 1)),(.inl (.inr 2)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inr 1))))
def outside219 := together first219 second219
def row219v0 := book old10 outside219 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inr 0,.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inl 2))],[(.inl 7),(.inl 8)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 4),(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check219v0 : row219v0.Check := by decide +kernel
def menu219 := menuSingle old10_ok row219v0 check219v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (0, 1, 3). -/
def first221 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second221 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 0))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside221 := together first221 second221
def row221v0 := book old10 outside221 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inr 0)),.inl (.inl (.inl 2)),.inl (.inr 0),.inr 0]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 9)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 5),(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 3)]⟩]
theorem check221v0 : row221v0.Check := by decide +kernel
def menu221 := menuSingle old10_ok row221v0 check221v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (0, 1, 4). -/
def first222 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second222 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 1))] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside222 := together first222 second222
def row222v0 := book old10 outside222 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 8),(.inr 3)]⟩]
theorem check222v0 : row222v0.Check := by decide +kernel
def menu222 := menuSingle old10_ok row222v0 check222v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (0, 2, 6). -/
def first224 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second224 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 2)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inl 0))))
def outside224 := together first224 second224
def row224v0 := book old10 outside224 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inr 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 2)]⟩]
theorem check224v0 : row224v0.Check := by decide +kernel
def menu224 := menuSingle old10_ok row224v0 check224v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (1, 2, 4). -/
def first226 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second226 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inl 2)),(.inl (.inr 1))] : List (Address .K33 1)).getD i.val ((.inl (.inl 1))))
def outside226 := together first226 second226
def row226v0 := book old10 outside226 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inl (.inr 0),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 2),(.inr 3)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩,⟨[],[(.inr 2)]⟩]
theorem check226v0 : row226v0.Check := by decide +kernel
def menu226 := menuSingle old10_ok row226v0 check226v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (1, 3, 4). -/
def first228 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second228 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inr 0)),(.inl (.inr 1))] : List (Address .K33 1)).getD i.val ((.inl (.inl 1))))
def outside228 := together first228 second228
def row228v0 := book old10 outside228 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inr 0]
  [⟨[.inl (.inl (.inr 2))],[(.inl 6),(.inl 9)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inl 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check228v0 : row228v0.Check := by decide +kernel
def menu228 := menuSingle old10_ok row228v0 check228v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (1, 4, 5). -/
def first229 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second229 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inr 1)),(.inl (.inr 2))] : List (Address .K33 1)).getD i.val ((.inl (.inl 1))))
def outside229 := together first229 second229
def row229v0 := book old10 outside229 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check229v0 : row229v0.Check := by decide +kernel
def menu229 := menuSingle old10_ok row229v0 check229v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (3, 4, 6). -/
def first231 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second231 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inr 0))))
def outside231 := together first231 second231
def row231v0 := book old10 outside231 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 0)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 9),(.inl 3),(.inl 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check231v0 : row231v0.Check := by decide +kernel
def menu231 := menuSingle old10_ok row231v0 check231v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (4, 5, 6). -/
def first232 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second232 : Exterior .K33 1 1 3 := three (fun i => ([(.inl (.inr 1)),(.inl (.inr 2)),(.inr 0)] : List (Address .K33 1)).getD i.val ((.inl (.inr 1))))
def outside232 := together first232 second232
def row232v0 := book old10 outside232 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inl (.inl 1))],[(.inl 7),(.inl 4),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check232v0 : row232v0.Check := by decide +kernel
def menu232 := menuSingle old10_ok row232v0 check232v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (6, 7) and (0, 1, 6). -/
def first234 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second234 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside234 := together first234 second234
def row234v0 := book old32 outside234 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 1),.inl (.inr 0)],[(.inl 8),(.inl 2),(.inr 0),(.inr 3)]⟩]
theorem check234v0 : row234v0.Check := by decide +kernel
def menu234 := menuSingle old32_ok row234v0 check234v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (6, 7) and (1, 2, 6). -/
def first236 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second236 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inl 2)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 1))))
def outside236 := together first236 second236
def row236v0 := book old32 outside236 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inr 0,.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 7)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 3),(.inl 9)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check236v0 : row236v0.Check := by decide +kernel
def menu236 := menuSingle old32_ok row236v0 check236v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (6, 7) and (1, 2, 7). -/
def first237 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second237 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inl 2)),(.inr 1)] : List (Address .K33 2)).getD i.val ((.inl (.inl 1))))
def outside237 := together first237 second237
def row237v0 := book old32 outside237 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inr 0,.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1)]
  [⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 7)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 3),(.inl 9)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 3)]⟩]
theorem check237v0 : row237v0.Check := by decide +kernel
def menu237 := menuSingle old32_ok row237v0 check237v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (0, 1, 6). -/
def first239 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second239 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside239 := together first239 second239
def row239v0 := book old50 outside239 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 10),(.inl 4),(.inr 1)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 3)]⟩,⟨[],[(.inr 3)]⟩]
theorem check239v0 : row239v0.Check := by decide +kernel
def menu239 := menuSingle old50_ok row239v0 check239v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (1, 2, 6). -/
def first240 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second240 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 1)),(.inl (.inl 2)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 1))))
def outside240 := together first240 second240
def row240v0 := book old50 outside240 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inr 1),.inr 0]
  [⟨[],[(.inl 5)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 7),(.inl 4),(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 3)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check240v0 : row240v0.Check := by decide +kernel
def menu240 := menuSingle old50_ok row240v0 check240v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (3, 4, 6). -/
def first242 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second242 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 1)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inr 0))))
def outside242 := together first242 second242
def row242v0 := book old50 outside242 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inl (.inl 0))],[(.inr 3),(.inr 0),(.inl 2),(.inl 4)]⟩]
theorem check242v0 : row242v0.Check := by decide +kernel
def menu242 := menuSingle old50_ok row242v0 check242v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (3, 5, 6). -/
def first243 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second243 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 2)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inr 0))))
def outside243 := together first243 second243
def row243v0 := book old50 outside243 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inr 0,.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 3),(.inr 0),(.inl 3)]⟩,⟨[],[(.inr 2)]⟩]
theorem check243v0 : row243v0.Check := by decide +kernel
def menu243 := menuSingle old50_ok row243v0 check243v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (6, 7) and (3, 5, 7). -/
def first244 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second244 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inr 0)),(.inl (.inr 2)),(.inr 1)] : List (Address .K33 2)).getD i.val ((.inl (.inr 0))))
def outside244 := together first244 second244
def row244v0 := book old50 outside244 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inr 0),.inr 0]
  [⟨[.inl (.inl (.inl 2))],[(.inl 8),(.inl 9)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 7),(.inl 6)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 4),(.inl 0)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check244v0 : row244v0.Check := by decide +kernel
def menu244 := menuSingle old50_ok row244v0 check244v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (6, 7) and (0, 1, 6). -/
def first246 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second246 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside246 := together first246 second246
def row246v0 := book old79 outside246 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inr 1),.inr 0]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 6)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 10),(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩]
theorem check246v0 : row246v0.Check := by decide +kernel
def menu246 := menuSingle old79_ok row246v0 check246v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (6, 7) and (0, 2, 6). -/
def first247 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second247 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 2)),(.inr 0)] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside247 := together first247 second247
def row247v0 := book old79 outside247 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inl 1)),.inl (.inl (.inr 1)),.inr 0]
  [⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 4)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inr 3)]⟩]
theorem check247v0 : row247v0.Check := by decide +kernel
def menu247 := menuSingle old79_ok row247v0 check247v0

/-- 6 old nodes; cuts [(0, 3), (1, 4)], terminals (6, 7) and (0, 2, 7). -/
def first248 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def second248 : Exterior .K33 2 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 2)),(.inr 1)] : List (Address .K33 2)).getD i.val ((.inl (.inl 0))))
def outside248 := together first248 second248
def row248v0 := book old79 outside248 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inr 0]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inl 1))],[(.inr 0),(.inl 1),(.inl 4),(.inl 7)]⟩,⟨[],[(.inr 3)]⟩]
theorem check248v0 : row248v0.Check := by decide +kernel
def menu248 := menuSingle old79_ok row248v0 check248v0

/-- 6 old nodes; cuts [], terminals (0, 1, 3) and (0, 1, 4). -/
def first251 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 0))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def second251 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 1))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def outside251 := together first251 second251
def row251v0 := book old4 outside251 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 2)),.inr 0,.inr 1]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 6),(.inr 2)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 7),(.inr 5)]⟩]
theorem check251v0 : row251v0.Check := by decide +kernel
def menu251 := menuSingle old4_ok row251v0 check251v0

/-- 6 old nodes; cuts [], terminals (0, 1, 3) and (0, 3, 4). -/
def first253 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inl 1)),(.inl (.inr 0))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def second253 : Exterior .K33 0 1 3 := three (fun i => ([(.inl (.inl 0)),(.inl (.inr 0)),(.inl (.inr 1))] : List (Address .K33 0)).getD i.val ((.inl (.inl 0))))
def outside253 := together first253 second253
def row253v0 := book old4 outside253 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 2)),.inr 0,.inr 1]
  [⟨[.inl (.inl (.inr 2))],[(.inl 2),(.inl 8)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inr 3)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 2)]⟩,⟨[],[(.inr 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inl (.inl 1))],[(.inl 4),(.inr 1)]⟩,⟨[],[(.inr 5)]⟩]
theorem check253v0 : row253v0.Check := by decide +kernel
def menu253 := menuSingle old4_ok row253v0 check253v0

end Kuratowski.FiniteWitness.Bank
