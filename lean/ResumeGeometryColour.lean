import ResumeGeometrySockets

/-! Local owners before the free slots are inserted. Every crossing on a
carrier, whether on its marked primary arm or bare secondary arm, sees
the same physical edge; a missing side has colour none. -/

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev rail (i : k.Edge) := P.M.strand P.D i
def wireEdge (i : k.Edge) (j : Fin (P.rail i).length) : F :=
  ⟨(P.rail i).edge j,P.inside (P.M.wire_exists P.D i j)⟩

def tollEdge (i : k.Edge) := P.wireEdge i (P.M.payIndex P.D i)
theorem toll_val (i : k.Edge) : (P.tollEdge i).val = (P.M.physical P.D).atWire i := rfl
theorem toll_injective : Function.Injective P.tollEdge :=
  fun _ _ h => P.M.physical_inj P.D (congrArg Subtype.val h)

def segmentInk : P.M.Segment → Option F
  | .inl i => some (P.tollEdge i)
  | .inr (.inl b) => some (P.tollEdge (Mode.diagonals k b))
  | .inr (.inr j) => P.rib j

def pieceInk (s : P.M.Segment) (j : ℕ) : Option F :=
  match s with
  | .inl i => some (P.wireEdge i (P.M.index P.D i j))
  | .inr _ => P.segmentInk s

theorem piece_tail (s : P.M.Segment) {j : ℕ} (hj : P.M.span P.D s ≤ j) :
    P.pieceInk s j = P.segmentInk s := by
  rcases s with i|b
  · rw [pieceInk,P.M.index_tail P.D i hj]; rfl
  · rfl

theorem tailArm_ink (i : k.Edge) :
    P.segmentInk (P.M.tailArm i) = some (P.tollEdge i) := by
  rw [Mode.tailArm]
  split
  next h => rw [h]; rfl
  next =>
    split
    next h => rw [h]; rfl
    next => rfl

abbrev ColourPos := (Σ i : k.Edge, Fin (P.rail i).length) ⊕ P.M.Rib
def role : P.ColourPos → Option F
  | .inl ⟨i,j⟩ => some (P.wireEdge i j)
  | .inr j => P.rib j

theorem role_injective {a b : P.ColourPos} {e : F} (ha : P.role a = some e)
    (hb : P.role b = some e) : a = b := by
  rcases a with ⟨i,j⟩|u <;> rcases b with ⟨i',j'⟩|u'
  · have eq := congrArg Subtype.val (Option.some.inj (ha.trans hb.symm))
    change (P.rail i).edge j = (P.rail i').edge j' at eq
    have H : i = i' := by
      by_contra hn
      have hh := P.D.edge_disjoint i i' hn
      rw [← P.M.strand_edges P.D i,← P.M.strand_edges P.D i'] at hh
      exact Finset.disjoint_left.mp hh ((P.rail i).mem_edges _ |>.mpr ⟨j,rfl⟩)
        ((P.rail i').mem_edges _ |>.mpr ⟨j',eq.symm⟩)
    subst i'
    rw [(P.rail i).edge.injective eq]
  · obtain rfl := Option.some.inj ha
    exact ((chord_outside (P.rib_chord hb)).1 (P.M.wire_exists P.D i j)).elim
  · obtain rfl := Option.some.inj hb
    exact ((chord_outside (P.rib_chord ha)).1 (P.M.wire_exists P.D i' j')).elim
  · exact congrArg Sum.inr (P.rib_inj ha hb)

def OnBase (e : F) : Prop := e.val ∈ P.D.edges ∨ chord P.D e.val

theorem role_iff (e : F) : (∃ i, P.role i = some e) ↔ P.OnBase e := by
  constructor
  · rintro ⟨⟨i,j⟩|j,h⟩
    · obtain rfl := Option.some.inj h
      exact .inl (P.M.wire_exists P.D i j)
    · exact .inr (P.rib_chord h)
  · rintro (h|h)
    · obtain ⟨i,hi⟩ := (P.D.mem_edges _).mp h
      rw [← P.M.strand_edges P.D i,Graph.Path.mem_edges] at hi
      obtain ⟨j,hj⟩ := hi
      exact ⟨.inl ⟨i,j⟩,congrArg some (Subtype.ext hj)⟩
    obtain ⟨j,hj⟩ := (P.rib_exact e).mpr h
    exact ⟨.inr j,hj⟩

variable (n : P.M.Segment → ℕ)
abbrev thickness := P.M.depth P.D n
abbrev edgeEnd := P.M.End P.D n
abbrev peakWord := (P.M.socket P.D n).word

def ink (d : P.edgeEnd n) : Option F :=
  P.pieceInk d.1.val.1 d.1.val.2.val

theorem ink_false (h : P.M.Half) (hh : h.2 = false) :
    P.ink n (P.M.halfLift P.D n h) = P.pieceInk h.1.val 0 := by
  rcases h with ⟨e,b⟩
  change b=false at hh
  subst b
  rfl

theorem ink_true (h : P.M.Half) (hh : h.2 = true) :
    P.ink n (P.M.halfLift P.D n h) = P.segmentInk h.1.val := by
  rcases h with ⟨e,b⟩
  change b=true at hh
  subst b
  change P.pieceInk e.val ((0 : Fin (P.thickness n e.val+1)).rev.val) = _
  rw [Fin.rev_zero,Fin.val_last]
  exact P.piece_tail _ (Nat.le_add_right _ _)

def pinCode : P.M.Pin → P.ColourPos
  | .inl (i,b) => .inl ⟨i,if b then P.M.payIndex P.D i else P.M.index P.D i 0⟩
  | .inr (j,_) => .inr j

theorem pin_ink (a : P.M.Pin) :
    P.ink n (P.M.halfLift P.D n (P.M.port a)) = P.role (P.pinCode a) := by
  rcases a with ⟨i,(_|_)⟩|⟨j,(_|_)⟩
  · exact P.ink_false n _ rfl
  · exact (P.ink_true n _ rfl).trans (P.tailArm_ink _)
  · exact P.ink_false n _ rfl
  · exact P.ink_true n _ rfl

theorem centre_ink (b a : Bool) :
    P.ink n (P.M.halfLift P.D n (P.M.peakPort b a)) =
      some (P.tollEdge (Mode.diagonals k b)) := by
  cases a
  · exact P.ink_true n _ rfl
  · exact P.ink_false n _ rfl

theorem centre_colours :
    let a := some (P.tollEdge (Mode.diagonals k false))
    let b := some (P.tollEdge (Mode.diagonals k true))
    (P.peakWord n (.inl (.inr ()))).map (P.ink n) = [a,b,a,b] := by
  simp only [peakWord,P.M.socket_node,P.M.centre_shape,List.map_cons,List.map_nil,P.centre_ink]

theorem pass_colours (s : P.M.Segment) (j : Fin (n s)) :
    let a := P.segmentInk s
    (P.peakWord n (P.M.tagPass P.D n s j)).map (P.ink n) = [a,a] := by
  change [P.pieceInk s (P.M.span P.D s+j.val),P.pieceInk s (P.M.span P.D s+j.val+1)] = _
  rw [P.piece_tail s (Nat.le_add_right _ _),P.piece_tail s (Nat.le_add_right _ _ |>.trans (Nat.le_succ _))]

end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.role_iff
#print axioms Kuratowski.OnePart.Plan.centre_colours
#print axioms Kuratowski.OnePart.Plan.pass_colours
