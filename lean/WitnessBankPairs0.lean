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

/-- 6 old nodes; cuts [], terminals (0, 3) and (0, 4). -/
def first4 : Exterior .K33 0 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second4 : Exterior .K33 0 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def outside4 := together first4 second4
def row4v0 := book old4 outside4 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩]
theorem check4v0 : row4v0.Check := by decide +kernel
def menu4 := menuSingle old4_ok row4v0 check4v0

/-- 6 old nodes; cuts [], terminals (0, 3) and (1, 4). -/
def first5 : Exterior .K33 0 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second5 : Exterior .K33 0 0 1 := one (.inl (.inl 1)) (.inl (.inr 1))
def outside5 := together first5 second5
def row5v0 := book old4 outside5 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩]
theorem check5v0 : row5v0.Check := by decide +kernel
def menu5 := menuSingle old4_ok row5v0 check5v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 1) and (4, 6). -/
def first10 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inl 1))
def second10 : Exterior .K33 1 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside10 := together first10 second10
def row10v0 := book old10 outside10 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 3),(.inl 9)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inr 1)]⟩]
theorem check10v0 : row10v0.Check := by decide +kernel
def menu10 := menuSingle old10_ok row10v0 check10v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 3) and (1, 6). -/
def first12 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second12 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside12 := together first12 second12
def row12v0 := book old10 outside12 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check12v0 : row12v0.Check := by decide +kernel
def menu12 := menuSingle old10_ok row12v0 check12v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 4) and (0, 6). -/
def first13 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second13 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def outside13 := together first13 second13
def row13v0 := book old10 outside13 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check13v0 : row13v0.Check := by decide +kernel
def menu13 := menuSingle old10_ok row13v0 check13v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 4) and (1, 6). -/
def first14 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second14 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside14 := together first14 second14
def row14v0 := book old10 outside14 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩]
theorem check14v0 : row14v0.Check := by decide +kernel
def menu14 := menuSingle old10_ok row14v0 check14v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 4) and (3, 6). -/
def first15 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second15 : Exterior .K33 1 0 1 := one (.inl (.inr 0)) (.inr 0)
def outside15 := together first15 second15
def row15v0 := book old10 outside15 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check15v0 : row15v0.Check := by decide +kernel
def menu15 := menuSingle old10_ok row15v0 check15v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 4) and (5, 6). -/
def first17 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second17 : Exterior .K33 1 0 1 := one (.inl (.inr 2)) (.inr 0)
def outside17 := together first17 second17
def row17v0 := book old10 outside17 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inr 1)]⟩]
theorem check17v0 : row17v0.Check := by decide +kernel
def menu17 := menuSingle old10_ok row17v0 check17v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (1, 4). -/
def first19 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second19 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inl (.inr 1))
def outside19 := together first19 second19
def row19v0 := book old10 outside19 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check19v0 : row19v0.Check := by decide +kernel
def menu19 := menuSingle old10_ok row19v0 check19v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (1, 6). -/
def first20 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second20 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside20 := together first20 second20
def row20v0 := book old10 outside20 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩]
theorem check20v0 : row20v0.Check := by decide +kernel
def menu20 := menuSingle old10_ok row20v0 check20v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (3, 6). -/
def first21 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second21 : Exterior .K33 1 0 1 := one (.inl (.inr 0)) (.inr 0)
def outside21 := together first21 second21
def row21v0 := book old10 outside21 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inr 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check21v0 : row21v0.Check := by decide +kernel
def menu21 := menuSingle old10_ok row21v0 check21v0

/-- 6 old nodes; cuts [(0, 3)], terminals (0, 6) and (4, 6). -/
def first23 : Exterior .K33 1 0 1 := one (.inl (.inl 0)) (.inr 0)
def second23 : Exterior .K33 1 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside23 := together first23 second23
def row23v0 := book old10 outside23 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 3)]⟩]
theorem check23v0 : row23v0.Check := by decide +kernel
def menu23 := menuSingle old10_ok row23v0 check23v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 4) and (1, 6). -/
def first26 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inl (.inr 1))
def second26 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside26 := together first26 second26
def row26v0 := book old10 outside26 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 7),(.inl 1)]⟩]
theorem check26v0 : row26v0.Check := by decide +kernel
def menu26 := menuSingle old10_ok row26v0 check26v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 4) and (2, 6). -/
def first27 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inl (.inr 1))
def second27 : Exterior .K33 1 0 1 := one (.inl (.inl 2)) (.inr 0)
def outside27 := together first27 second27
def row27v0 := book old10 outside27 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 4),(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check27v0 : row27v0.Check := by decide +kernel
def menu27 := menuSingle old10_ok row27v0 check27v0

/-- 6 old nodes; cuts [(0, 3)], terminals (1, 6) and (2, 6). -/
def first28 : Exterior .K33 1 0 1 := one (.inl (.inl 1)) (.inr 0)
def second28 : Exterior .K33 1 0 1 := one (.inl (.inl 2)) (.inr 0)
def outside28 := together first28 second28
def row28v0 := book old10 outside28 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check28v0 : row28v0.Check := by decide +kernel
def menu28 := menuSingle old10_ok row28v0 check28v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 4) and (6, 7). -/
def first32 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 1))
def second32 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside32 := together first32 second32
def row32v0 := book old32 outside32 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check32v0 : row32v0.Check := by decide +kernel
def menu32 := menuSingle old32_ok row32v0 check32v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 6) and (1, 7). -/
def first34 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second34 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def outside34 := together first34 second34
def row34v0 := book old32 outside34 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 2)]⟩]
theorem check34v0 : row34v0.Check := by decide +kernel
def menu34 := menuSingle old32_ok row34v0 check34v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 6) and (3, 7). -/
def first35 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second35 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 1)
def outside35 := together first35 second35
def row35v0 := book old32 outside35 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check35v0 : row35v0.Check := by decide +kernel
def menu35 := menuSingle old32_ok row35v0 check35v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 6) and (4, 7). -/
def first36 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second36 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside36 := together first36 second36
def row36v0 := book old32 outside36 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inr 0),.inl (.inl (.inl 0))],[(.inl 1),(.inr 0),(.inl 4)]⟩]
theorem check36v0 : row36v0.Check := by decide +kernel
def menu36 := menuSingle old32_ok row36v0 check36v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 6) and (6, 7). -/
def first37 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second37 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside37 := together first37 second37
def row37v0 := book old32 outside37 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check37v0 : row37v0.Check := by decide +kernel
def menu37 := menuSingle old32_ok row37v0 check37v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 7) and (1, 6). -/
def first38 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second38 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def outside38 := together first38 second38
def row38v0 := book old32 outside38 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 2)]⟩]
theorem check38v0 : row38v0.Check := by decide +kernel
def menu38 := menuSingle old32_ok row38v0 check38v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 7) and (3, 6). -/
def first39 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second39 : Exterior .K33 2 0 1 := one (.inl (.inr 0)) (.inr 0)
def outside39 := together first39 second39
def row39v0 := book old32 outside39 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check39v0 : row39v0.Check := by decide +kernel
def menu39 := menuSingle old32_ok row39v0 check39v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (0, 7) and (4, 6). -/
def first40 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def second40 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside40 := together first40 second40
def row40v0 := book old32 outside40 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inr 0),(.inl 4)]⟩]
theorem check40v0 : row40v0.Check := by decide +kernel
def menu40 := menuSingle old32_ok row40v0 check40v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 4) and (6, 7). -/
def first43 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inl (.inr 1))
def second43 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside43 := together first43 second43
def row43v0 := book old32 outside43 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check43v0 : row43v0.Check := by decide +kernel
def menu43 := menuSingle old32_ok row43v0 check43v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 6) and (2, 7). -/
def first45 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second45 : Exterior .K33 2 0 1 := one (.inl (.inl 2)) (.inr 1)
def outside45 := together first45 second45
def row45v0 := book old32 outside45 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 1)]⟩]
theorem check45v0 : row45v0.Check := by decide +kernel
def menu45 := menuSingle old32_ok row45v0 check45v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 6) and (4, 7). -/
def first46 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second46 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside46 := together first46 second46
def row46v0 := book old32 outside46 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (.inr 2)),.inl (.inl (.inl 0))],[(.inl 10),(.inl 4),(.inl 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 1)]⟩]
theorem check46v0 : row46v0.Check := by decide +kernel
def menu46 := menuSingle old32_ok row46v0 check46v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 6) and (6, 7). -/
def first47 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 0)
def second47 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside47 := together first47 second47
def row47v0 := book old32 outside47 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 0)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0)),.inl (.inr 1)],[(.inl 8),(.inl 2),(.inr 1)]⟩]
theorem check47v0 : row47v0.Check := by decide +kernel
def menu47 := menuSingle old32_ok row47v0 check47v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 7) and (4, 6). -/
def first48 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def second48 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 0)
def outside48 := together first48 second48
def row48v0 := book old32 outside48 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 0),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 2)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 0),(.inl 4)]⟩,⟨[],[(.inl 1)]⟩]
theorem check48v0 : row48v0.Check := by decide +kernel
def menu48 := menuSingle old32_ok row48v0 check48v0

/-- 6 old nodes; cuts [(0, 3), (0, 3)], terminals (1, 7) and (6, 7). -/
def first49 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def second49 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside49 := together first49 second49
def row49v0 := book old32 outside49 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 0))],[(.inl 8),(.inl 2)]⟩]
theorem check49v0 : row49v0.Check := by decide +kernel
def menu49 := menuSingle old32_ok row49v0 check49v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 1) and (6, 7). -/
def first50 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inl 1))
def second50 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside50 := together first50 second50
def row50v0 := book old50 outside50 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1)]
  [⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (.inr 2))],[(.inl 4),(.inl 10)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 3)]⟩]
theorem check50v0 : row50v0.Check := by decide +kernel
def menu50 := menuSingle old50_ok row50v0 check50v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 3) and (6, 7). -/
def first51 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 0))
def second51 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside51 := together first51 second51
def row51v0 := book old50 outside51 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inr 0)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check51v0 : row51v0.Check := by decide +kernel
def menu51 := menuSingle old50_ok row51v0 check51v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 5) and (6, 7). -/
def first52 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inl (.inr 2))
def second52 : Exterior .K33 2 0 1 := one (.inr 0) (.inr 1)
def outside52 := together first52 second52
def row52v0 := book old50 outside52 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inr 1),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 3)]⟩,⟨[.inl (.inl (.inl 0))],[(.inl 2),(.inr 0)]⟩]
theorem check52v0 : row52v0.Check := by decide +kernel
def menu52 := menuSingle old50_ok row52v0 check52v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 6) and (0, 7). -/
def first53 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second53 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 1)
def outside53 := together first53 second53
def row53v0 := book old50 outside53 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check53v0 : row53v0.Check := by decide +kernel
def menu53 := menuSingle old50_ok row53v0 check53v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 6) and (1, 7). -/
def first54 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second54 : Exterior .K33 2 0 1 := one (.inl (.inl 1)) (.inr 1)
def outside54 := together first54 second54
def row54v0 := book old50 outside54 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 2)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inl (.inr 1))],[(.inl 9),(.inl 3)]⟩]
theorem check54v0 : row54v0.Check := by decide +kernel
def menu54 := menuSingle old50_ok row54v0 check54v0

/-- 6 old nodes; cuts [(0, 3), (0, 4)], terminals (0, 6) and (4, 7). -/
def first56 : Exterior .K33 2 0 1 := one (.inl (.inl 0)) (.inr 0)
def second56 : Exterior .K33 2 0 1 := one (.inl (.inr 1)) (.inr 1)
def outside56 := together first56 second56
def row56v0 := book old50 outside56 .K33 (.inl (.inl (.inl 0))) (.inl 0)
  [.inl (.inl (.inl 0)),.inl (.inl (.inl 1)),.inl (.inl (.inl 2)),.inl (.inl (.inr 0)),.inl (.inl (.inr 1)),.inl (.inl (.inr 2))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩]
theorem check56v0 : row56v0.Check := by decide +kernel
def menu56 := menuSingle old50_ok row56v0 check56v0

end Kuratowski.FiniteWitness.Bank
