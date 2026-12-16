import ResumeGeometrySide

/-! The inverse of the dual incidence table, and the complete shared
paths on which two selected strip orders can be transposed.  All room
numbers here are the literal labels of the three spherical prototypes. -/
namespace Kuratowski.OnePart
open FiniteRoutes RouteCatalogue
variable {k : Kind}

namespace Mode
attribute [local instance] eqEdge FiniteWitness.vertexDE
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536
variable (M : Mode k)

def gate (r s : ℕ) : M.Segment × Bool :=
  ((M.segments.flatMap fun i => [(i,false),(i,true)]).find? fun p =>
    M.roomId p.1 p.2 == r && M.roomId p.1 (!p.2) == s).getD (.inr (.inl false),false)

def Traversed (r s : ℕ) : Prop :=
  ∃ (i : M.Segment) (b : Bool), M.roomId i b = r ∧ M.roomId i (!b) = s

theorem roomId_lt : ∀ i b, M.roomId i b < 9 := by cases M <;> decide +kernel

theorem gate_eq : ∀ i b, M.gate (M.roomId i b) (M.roomId i (!b)) = (i,b) := by
  cases M <;> decide +kernel

theorem gate_ok {r s : ℕ} (h : M.Traversed r s) :
    M.roomId (M.gate r s).1 (M.gate r s).2 = r ∧
    M.roomId (M.gate r s).1 (!(M.gate r s).2) = s := by
  obtain ⟨i,b,rfl,rfl⟩ := h
  rw [M.gate_eq]
  exact ⟨rfl,rfl⟩

theorem gate_back {r s : ℕ} (h : M.Traversed r s) :
    M.gate s r = ((M.gate r s).1, !(M.gate r s).2) := by
  obtain ⟨i,b,rfl,rfl⟩ := h
  rw [M.gate_eq]
  simpa only [Bool.not_not] using M.gate_eq i (!b)

def sites (k : Kind) : List (Site k) :=
  (nodeList k).map Sum.inl ++ (mainList k).map Sum.inr

def catalogue : List Route :=
  ((sites k).flatMap fun i => (sites k).map fun j => M.route i j).eraseDups

theorem site_in (k : Kind) : ∀ i, i ∈ sites k := by
  cases k <;> decide +kernel

theorem in_catalogue (i j : Site k) : M.route i j ∈ M.catalogue := by
  rw [catalogue,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨i,site_in k _,List.mem_map.mpr ⟨j,site_in k _,rfl⟩⟩

end Mode

namespace Lanes

def neighbour (p : Route) (r : ℕ) (b : Bool) : Option ℕ :=
  let i := p.idxOf r
  if b then p[i+1]? else if i = 0 then none else p[i-1]?

def adjacent (p : Route) (r s : ℕ) : Bool :=
  neighbour p r false == some s || neighbour p r true == some s

def shared (p q : Route) : Route := p.filter q.contains

def step (p q : Route) (r s : ℕ) : Bool :=
  adjacent p r s && adjacent p s r && adjacent q r s && adjacent q s r

def linked (p q : Route) : Bool :=
  (pairSteps (shared p q)).all fun x => step p q x.1 x.2

def sound (M : Mode k) (p : Route) : Bool :=
  decide p.Nodup && p.all fun r => r < 9 &&
    ([false,true].all fun b => match neighbour p r b with
      | none => true
      | some s =>
        let e := M.gate r s
        M.roomId e.1 e.2 == r && M.roomId e.1 (!e.2) == s &&
          neighbour p r (!b) != some s)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem sound_all (M : Mode k) : M.catalogue.all (sound M) = true := by
  cases M <;> decide +kernel

theorem linked_all (M : Mode k) :
    (M.catalogue.all fun p => M.catalogue.all fun q =>
      linked p q || splitU p q || splitV p q) = true := by
  cases M <;> decide +kernel

#print axioms sound_all
#print axioms linked_all
end Lanes
#print axioms Mode.gate_eq
end Kuratowski.OnePart
