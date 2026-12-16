import ResumeGeometryPhysical

/-! Each lane first contains all the marks of its carrier, then one
crossing vertex for each traversal of its corridor. The correspondence
between native lane vertices and the original core plus crossing sites
is bijective; there are no supplementary degree-two vertices. -/
namespace Kuratowski.OnePart.Mode
open Classical CoreBridges Rotation NativeLanes LaneSubdivision
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind}
variable (M : Mode k) (D : Subdivision k.graph G) (n : M.Segment → ℕ)

def span : M.Segment → ℕ
  | .inl i => M.count D i
  | .inr _ => 0
def depth (s : M.Segment) := M.span D s + n s
abbrev Window := (s : M.Segment) × Fin (n s)
abbrev Land := Vertices (V:=Peak k) (M.depth D n)
abbrev Level := M.Place D ⊕ (Unit ⊕ M.Window n)
abbrev End := Rotation.Dart (Finset.univ : Finset (Piece (M.depth D n)))

def tagMark (i : k.Edge) (j : Fin (M.count D i)) : M.Land D n :=
  .inr ⟨.inl i,j.castAdd (n (.inl i))⟩
def tagPass (s : M.Segment) (j : Fin (n s)) : M.Land D n :=
  .inr ⟨s,j.natAdd (M.span D s)⟩

def tag : M.Level D n → M.Land D n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr ⟨i,j⟩) => M.tagMark D n i j
  | .inr (.inl _) => .inl (.inr ())
  | .inr (.inr ⟨s,j⟩) => M.tagPass D n s j

def decodeMark : (s : M.Segment) → Fin (M.span D s) → M.Level D n
  | .inl i, j => .inl (.inr ⟨i,j⟩)
  | .inr _, j => Fin.elim0 j

def decode : M.Land D n → M.Level D n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr _) => .inr (.inl ())
  | .inr ⟨s,j⟩ =>
    if h : j.val < M.span D s then M.decodeMark D n s ⟨_,h⟩
    else .inr (.inr ⟨s,⟨j.val - M.span D s,by
      have := j.isLt
      unfold depth at this
      omega⟩⟩)

theorem read_back (x : M.Level D n) : M.decode D n (M.tag D n x) = x := by
  rcases x with (a|⟨i,j⟩)|(_|⟨s,j⟩)
  · rfl
  · simp [tag,tagMark,decode,decodeMark,span,j.isLt]
  · rfl
  · simp [tag,tagPass,decode]

theorem write_back (x : M.Land D n) : M.tag D n (M.decode D n x) = x := by
  rcases x with (v|_)|⟨s,j⟩
  · rfl
  · rfl
  rw [decode]
  split
  next h =>
    cases s with
    | inl i => rfl
    | inr s => exact (Nat.not_lt_zero _ h).elim
  next h =>
    change Sum.inr _ = Sum.inr _
    congr 1
    exact congrArg (Sigma.mk s) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt h)))

def layout : M.Level D n ≃ M.Land D n :=
  ⟨M.tag D n,M.decode D n,M.read_back D n,M.write_back D n⟩

def atCore (x : On D) : M.Land D n := M.layout D n (.inl ((M.positions D).symm x))

def coordinate : (On D ⊕ (Unit ⊕ M.Window n)) ≃ M.Land D n :=
  (Equiv.sumCongr (M.positions D).symm (Equiv.refl _)).trans (M.layout D n)

theorem core_tag (a : M.Place D) : M.atCore D n (M.positions D a) = M.tag D n (.inl a) := by
  rw [atCore,Equiv.symm_apply_apply]
  rfl

def halfLift (h : M.Half) : M.End D n :=
  newDartEquiv (M.depth D n) (lift (M.depth D n) (oldDartEquiv.symm h))
def laneLeft (s : M.Segment) (i : Fin (M.depth D n s)) : M.End D n :=
  newDartEquiv (M.depth D n) (laneBack (M.depth D n) s i)
def laneRight (s : M.Segment) (i : Fin (M.depth D n s)) : M.End D n :=
  newDartEquiv (M.depth D n) (laneFwd (M.depth D n) s i)

abbrev socket := M.turns (M.depth D n)

theorem socket_node (v : Peak k) :
    (M.socket D n).word (.inl v) = (M.ring v).map (M.halfLift D n) := by
  change (((M.ring v).map oldDartEquiv.symm).map (lift (M.depth D n))).map
    (newDartEquiv (M.depth D n)) = _
  rw [List.map_map,List.map_map]
  rfl

theorem socket_edge (s : M.Segment) (i : Fin (M.depth D n s)) :
    (M.socket D n).word (.inr ⟨s,i⟩) = [M.laneLeft D n s i,M.laneRight D n s i] := rfl

theorem socket_mark (e : k.Edge) (i : Fin (M.count D e)) :
    (M.socket D n).word (M.tagMark D n e i) =
      [M.laneLeft D n (.inl e) (i.castAdd (n (.inl e))),
       M.laneRight D n (.inl e) (i.castAdd (n (.inl e)))] := rfl

theorem socket_pass (s : M.Segment) (i : Fin (n s)) :
    (M.socket D n).word (M.tagPass D n s i) =
      [M.laneLeft D n s (i.natAdd (M.span D s)),
       M.laneRight D n s (i.natAdd (M.span D s))] := rfl

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.coordinate
