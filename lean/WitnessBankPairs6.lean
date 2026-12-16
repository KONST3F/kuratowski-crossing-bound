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

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (3, 5) and (4, 6). -/
def first299 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second299 : Exterior .K5 2 0 1 := one (.inl (4 : Fin 5)) (.inr 1)
def outside299 := together first299 second299
def row299v0 := book old281 outside299 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inr 1)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 2),(.inl 0)]⟩]
theorem check299v0 : row299v0.Check := by decide +kernel
def menu299 := menuSingle old281_ok row299v0 check299v0

/-- 5 old nodes; cuts [(0, 1), (0, 2)], terminals (3, 5) and (5, 6). -/
def first300 : Exterior .K5 2 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second300 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside300 := together first300 second300
def row300v0 := book old281 outside300 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 1)],[(.inl 3),(.inr 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 5),(.inl 0)]⟩]
theorem check300v0 : row300v0.Check := by decide +kernel
def menu300 := menuSingle old281_ok row300v0 check300v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 1) and (5, 6). -/
def first301 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (1 : Fin 5))
def second301 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside301 := together first301 second301
def row301v0 := book old301 outside301 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5))]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check301v0 : row301v0.Check := by decide +kernel
def menu301 := menuSingle old301_ok row301v0 check301v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 2) and (5, 6). -/
def first302 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (2 : Fin 5))
def second302 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside302 := together first302 second302
def row302v0 := book old301 outside302 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[.inl (.inl (3 : Fin 5))],[(.inl 9),(.inl 11)]⟩,⟨[],[(.inr 1)]⟩]
theorem check302v0 : row302v0.Check := by decide +kernel
def menu302 := menuSingle old301_ok row302v0 check302v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 4) and (5, 6). -/
def first303 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inl (4 : Fin 5))
def second303 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside303 := together first303 second303
def row303v0 := book old301 outside303 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inr 0),(.inl 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check303v0 : row303v0.Check := by decide +kernel
def menu303 := menuSingle old301_ok row303v0 check303v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 5) and (0, 6). -/
def first304 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second304 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def outside304 := together first304 second304
def row304v0 := book old301 outside304 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 9)]⟩]
theorem check304v0 : row304v0.Check := by decide +kernel
def menu304 := menuSingle old301_ok row304v0 check304v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 5) and (1, 6). -/
def first305 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second305 : Exterior .K5 2 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def outside305 := together first305 second305
def row305v0 := book old301 outside305 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩]
theorem check305v0 : row305v0.Check := by decide +kernel
def menu305 := menuSingle old301_ok row305v0 check305v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 5) and (2, 6). -/
def first306 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second306 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def outside306 := together first306 second306
def row306v0 := book old301 outside306 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[.inl (.inr 1)],[(.inr 1),(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩]
theorem check306v0 : row306v0.Check := by decide +kernel
def menu306 := menuSingle old301_ok row306v0 check306v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 5) and (5, 6). -/
def first308 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second308 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside308 := together first308 second308
def row308v0 := book old301 outside308 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 4),(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check308v0 : row308v0.Check := by decide +kernel
def menu308 := menuSingle old301_ok row308v0 check308v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 6) and (2, 5). -/
def first309 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second309 : Exterior .K5 2 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def outside309 := together first309 second309
def row309v0 := book old301 outside309 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0),.inl (.inr 1)]
  [⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inl (1 : Fin 5))],[(.inl 6),(.inl 1)]⟩,⟨[],[(.inl 9)]⟩]
theorem check309v0 : row309v0.Check := by decide +kernel
def menu309 := menuSingle old301_ok row309v0 check309v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (0, 6) and (4, 5). -/
def first310 : Exterior .K5 2 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second310 : Exterior .K5 2 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def outside310 := together first310 second310
def row310v0 := book old301 outside310 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inr 0),(.inl 0)]⟩]
theorem check310v0 : row310v0.Check := by decide +kernel
def menu310 := menuSingle old301_ok row310v0 check310v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (4, 5) and (4, 6). -/
def first312 : Exterior .K5 2 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def second312 : Exterior .K5 2 0 1 := one (.inl (4 : Fin 5)) (.inr 1)
def outside312 := together first312 second312
def row312v0 := book old301 outside312 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inr 1),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[],[(.inl 2)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 1),(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inr 1)]⟩]
theorem check312v0 : row312v0.Check := by decide +kernel
def menu312 := menuSingle old301_ok row312v0 check312v0

/-- 5 old nodes; cuts [(0, 1), (2, 3)], terminals (4, 5) and (5, 6). -/
def first313 : Exterior .K5 2 0 1 := one (.inl (4 : Fin 5)) (.inr 0)
def second313 : Exterior .K5 2 0 1 := one (.inr 0) (.inr 1)
def outside313 := together first313 second313
def row313v0 := book old301 outside313 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[.inl (.inl (2 : Fin 5))],[(.inl 2),(.inl 5)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 1)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inl 9),(.inr 1)]⟩,⟨[],[(.inr 0)]⟩]
theorem check313v0 : row313v0.Check := by decide +kernel
def menu313 := menuSingle old301_ok row313v0 check313v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1)], terminals (0, 5) and (6, 7). -/
def first314 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second314 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside314 := together first314 second314
def row314v0 := book old314 outside314 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2)],[(.inr 0),(.inl 1),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check314v0 : row314v0.Check := by decide +kernel
def menu314 := menuSingle old314_ok row314v0 check314v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1)], terminals (0, 6) and (5, 7). -/
def first315 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second315 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside315 := together first315 second315
def row315v0 := book old314 outside315 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1),.inl (.inr 0),.inl (.inr 2)],[(.inr 0),(.inl 1),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check315v0 : row315v0.Check := by decide +kernel
def menu315 := menuSingle old314_ok row315v0 check315v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1)], terminals (2, 5) and (6, 7). -/
def first317 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second317 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside317 := together first317 second317
def row317v0 := book old314 outside317 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 0)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 2),.inl (.inr 1)],[(.inl 3),(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩]
theorem check317v0 : row317v0.Check := by decide +kernel
def menu317 := menuSingle old314_ok row317v0 check317v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1)], terminals (2, 6) and (5, 7). -/
def first318 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def second318 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside318 := together first318 second318
def row318v0 := book old314 outside318 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 1)],[(.inr 0),(.inl 2)]⟩]
theorem check318v0 : row318v0.Check := by decide +kernel
def menu318 := menuSingle old314_ok row318v0 check318v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 1)], terminals (5, 6) and (6, 7). -/
def first320 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second320 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside320 := together first320 second320
def row320v0 := book old314 outside320 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1),.inl (.inr 2)],[(.inl 0),(.inr 0),(.inr 1),(.inl 3)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check320v0 : row320v0.Check := by decide +kernel
def menu320 := menuSingle old314_ok row320v0 check320v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (0, 5) and (6, 7). -/
def first321 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second321 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside321 := together first321 second321
def row321v0 := book old321 outside321 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 2)],[(.inl 4),(.inr 1)]⟩]
theorem check321v0 : row321v0.Check := by decide +kernel
def menu321 := menuSingle old321_ok row321v0 check321v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (0, 6) and (5, 7). -/
def first322 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second322 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside322 := together first322 second322
def row322v0 := book old321 outside322 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 1)],[(.inr 0),(.inl 2)]⟩,⟨[.inl (.inr 0),.inl (.inr 2)],[(.inl 0),(.inr 1),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check322v0 : row322v0.Check := by decide +kernel
def menu322 := menuSingle old321_ok row322v0 check322v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (0, 7) and (5, 6). -/
def first323 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 2)
def second323 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside323 := together first323 second323
def row323v0 := book old321 outside323 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inr 0),(.inl 4)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check323v0 : row323v0.Check := by decide +kernel
def menu323 := menuSingle old321_ok row323v0 check323v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (1, 5) and (6, 7). -/
def first324 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 0)
def second324 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside324 := together first324 second324
def row324v0 := book old321 outside324 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 0),.inl (.inr 1)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩]
theorem check324v0 : row324v0.Check := by decide +kernel
def menu324 := menuSingle old321_ok row324v0 check324v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (1, 6) and (5, 7). -/
def first325 : Exterior .K5 3 0 1 := one (.inl (1 : Fin 5)) (.inr 1)
def second325 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside325 := together first325 second325
def row325v0 := book old321 outside325 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inr 0),(.inl 1),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩]
theorem check325v0 : row325v0.Check := by decide +kernel
def menu325 := menuSingle old321_ok row325v0 check325v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (2, 5) and (6, 7). -/
def first327 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 0)
def second327 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside327 := together first327 second327
def row327v0 := book old321 outside327 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 2),.inl (.inr 1)],[(.inl 3),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check327v0 : row327v0.Check := by decide +kernel
def menu327 := menuSingle old321_ok row327v0 check327v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (2, 6) and (5, 7). -/
def first328 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 1)
def second328 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside328 := together first328 second328
def row328v0 := book old321 outside328 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 2),.inl (.inr 0)],[(.inl 3),(.inr 1),(.inl 1)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inr 0)]⟩]
theorem check328v0 : row328v0.Check := by decide +kernel
def menu328 := menuSingle old321_ok row328v0 check328v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (2, 7) and (5, 6). -/
def first329 : Exterior .K5 3 0 1 := one (.inl (2 : Fin 5)) (.inr 2)
def second329 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside329 := together first329 second329
def row329v0 := book old321 outside329 .K5 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5))]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[.inl (.inr 2)],[(.inl 3),(.inr 0)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩]
theorem check329v0 : row329v0.Check := by decide +kernel
def menu329 := menuSingle old321_ok row329v0 check329v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (3, 5) and (6, 7). -/
def first330 : Exterior .K5 3 0 1 := one (.inl (3 : Fin 5)) (.inr 0)
def second330 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside330 := together first330 second330
def row330v0 := book old321 outside330 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inr 0)],[(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 3),(.inl 6)]⟩,⟨[],[(.inr 1)]⟩]
theorem check330v0 : row330v0.Check := by decide +kernel
def menu330 := menuSingle old321_ok row330v0 check330v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (3, 6) and (5, 7). -/
def first331 : Exterior .K5 3 0 1 := one (.inl (3 : Fin 5)) (.inr 1)
def second331 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside331 := together first331 second331
def row331v0 := book old321 outside331 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 7)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 4)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 3),(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩]
theorem check331v0 : row331v0.Check := by decide +kernel
def menu331 := menuSingle old321_ok row331v0 check331v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (3, 7) and (5, 6). -/
def first332 : Exterior .K5 3 0 1 := one (.inl (3 : Fin 5)) (.inr 2)
def second332 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside332 := together first332 second332
def row332v0 := book old321 outside332 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inr 0)]⟩]
theorem check332v0 : row332v0.Check := by decide +kernel
def menu332 := menuSingle old321_ok row332v0 check332v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (5, 6) and (5, 7). -/
def first333 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second333 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside333 := together first333 second333
def row333v0 := book old321 outside333 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 3)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 1),.inl (.inr 0)],[(.inl 2),(.inr 0),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩]
theorem check333v0 : row333v0.Check := by decide +kernel
def menu333 := menuSingle old321_ok row333v0 check333v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (5, 6) and (6, 7). -/
def first334 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def second334 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside334 := together first334 second334
def row334v0 := book old321 outside334 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[.inl (.inr 2)],[(.inl 4),(.inr 1)]⟩]
theorem check334v0 : row334v0.Check := by decide +kernel
def menu334 := menuSingle old321_ok row334v0 check334v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (0, 2)], terminals (5, 7) and (6, 7). -/
def first335 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def second335 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside335 := together first335 second335
def row335v0 := book old321 outside335 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[],[(.inl 5)]⟩,⟨[],[(.inl 6)]⟩,⟨[.inl (.inr 0)],[(.inl 0),(.inr 0)]⟩,⟨[],[(.inl 8)]⟩,⟨[],[(.inl 9)]⟩,⟨[.inl (.inr 1)],[(.inl 2),(.inr 1)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 4)]⟩]
theorem check335v0 : row335v0.Check := by decide +kernel
def menu335 := menuSingle old321_ok row335v0 check335v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (0, 5) and (6, 7). -/
def first336 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 0)
def second336 : Exterior .K5 3 0 1 := one (.inr 1) (.inr 2)
def outside336 := together first336 second336
def row336v0 := book old336 outside336 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (0 : Fin 5)),.inl (.inr 0)],[(.inl 5),(.inr 0),(.inl 1)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[],[(.inr 1)]⟩]
theorem check336v0 : row336v0.Check := by decide +kernel
def menu336 := menuSingle old336_ok row336v0 check336v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (0, 6) and (5, 7). -/
def first337 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 1)
def second337 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 2)
def outside337 := together first337 second337
def row337v0 := book old336 outside337 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inr 1)]
  [⟨[],[(.inl 6)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 2)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 12)]⟩,⟨[.inl (.inl (0 : Fin 5))],[(.inl 5),(.inr 0)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 10)]⟩,⟨[.inl (.inr 0)],[(.inr 1),(.inl 1)]⟩]
theorem check337v0 : row337v0.Check := by decide +kernel
def menu337 := menuSingle old336_ok row337v0 check337v0

/-- 5 old nodes; cuts [(0, 1), (0, 1), (2, 3)], terminals (0, 7) and (5, 6). -/
def first338 : Exterior .K5 3 0 1 := one (.inl (0 : Fin 5)) (.inr 2)
def second338 : Exterior .K5 3 0 1 := one (.inr 0) (.inr 1)
def outside338 := together first338 second338
def row338v0 := book old336 outside338 .K33 (.inl (.inl (0 : Fin 5))) (.inl 0)
  [.inl (.inl (0 : Fin 5)),.inl (.inl (2 : Fin 5)),.inl (.inl (3 : Fin 5)),.inl (.inl (1 : Fin 5)),.inl (.inl (4 : Fin 5)),.inl (.inr 2)]
  [⟨[.inl (.inr 0),.inl (.inr 1)],[(.inl 0),(.inr 1),(.inl 2)]⟩,⟨[],[(.inl 5)]⟩,⟨[],[(.inr 0)]⟩,⟨[],[(.inl 6)]⟩,⟨[],[(.inl 11)]⟩,⟨[],[(.inl 9)]⟩,⟨[],[(.inl 7)]⟩,⟨[],[(.inl 12)]⟩,⟨[],[(.inl 10)]⟩]
theorem check338v0 : row338v0.Check := by decide +kernel
def menu338 := menuSingle old336_ok row338v0 check338v0

end Kuratowski.FiniteWitness.Bank
