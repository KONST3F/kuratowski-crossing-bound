import Kuratowski.TripodExtension
import Kuratowski.MarkedAnchor

/-! Pair normalisation for the exceptional bipartite case. Transport the
certificate and the exact missing opposite position back to the original
edge IDs, allowing either class as the starting class. -/
namespace Kuratowski.OnePart.Six
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
  K33Tripod FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : Graph V E} {D : Subdivision Kind.K33.graph G}
    {x y z : V} {P R F : Finset E}

abbrev Perm3 := Equiv.Perm (Fin 3)
def bank (s : Bool) (a : Fin 3) : Kind.K33.Vertex := if s then right a else left a
def col (s : Bool) (i : Kind.K33.Edge) : Fin 3 := if s then i.1 else i.2
def seat (D : Subdivision Kind.K33.graph G) (s : Bool) (a : Fin 3) := D.branch (bank s a)

variable {s : Bool} {p : Perm3}

theorem seat_on (D : Subdivision Kind.K33.graph G) (s : Bool) (i : Fin 3) :
    OnCore D (seat D s i) := branch_on D _

theorem shaded (D : Subdivision Kind.K33.graph G) (s : Bool) (i : Fin 3) :
    shade D (seat D s i) = s := by
  cases s
  · exact shade_left D _
  · exact (shade_right D _).mpr ⟨_,rfl⟩

theorem seat_inj {a b : Fin 3} (h : seat D s a = seat D s b) : a=b := by
  have he := D.branch.injective h
  cases s
  · exact Sum.inl.inj he
  · exact Sum.inr.inj he

theorem seat_class {a b : Fin 3} {s' : Bool} (h : seat D s a = seat D s' b) : s=s' :=
  (shaded D s a).symm.trans ((congrArg (shade D) h).trans (shaded D s' b))

theorem seat_ne (D : Subdivision Kind.K33.graph G) (s : Bool) (p : Perm3)
    {i j : Fin 3} (h : i ≠ j) : seat D s (p i) ≠ seat D s (p j) :=
  fun eq => h (p.injective (seat_inj eq))

theorem bank_norm (hc : sameColour D P) :
    ∃ (s : Bool) (p : Perm3), Link D (seat D s (p 0)) (seat D s (p 1)) P := by
  obtain ⟨a,b,h⟩ := hc
  have h' : ∃ s,Link D (seat D s a) (seat D s b) P :=
    h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨s,h⟩ := h'
  obtain ⟨p,h₀,h₁⟩ := perm2 (by decide : 2≤3) a b (fun e => h.ne (e ▸ rfl))
  exact ⟨s,p,by change p 0 = a at h₀;change p 1 = b at h₁;rwa [h₀,h₁]⟩

private def flip (s : Bool) (p : Perm3) := Aut.six p (Equiv.refl _) s

private theorem flip_left (D : Subdivision Kind.K33.graph G) (s : Bool) (p : Perm3)
    (i : Fin 3) : ((flip s p).on D).branch (left i)=seat D s (p i) := by cases s <;> rfl

private theorem flip_right (D : Subdivision Kind.K33.graph G) (s : Bool) (p : Perm3)
    (i : Fin 3) : ((flip s p).on D).branch (right i)=seat D (!s) i := by cases s <;> rfl

private theorem flip_col (s : Bool) (p : Perm3) (i : Kind.K33.Edge) :
    col s ((flip s p).e i) = i.2 := by cases s <;> rfl

private theorem flip_core (U : Fork D x y z P) (A : Aut .K33) :
    Exterior.BetweenCore (A.on D) U.tree := by
  refine ⟨by rw [A.edges];exact U.out.1,?_⟩
  intro i j h k t hu
  obtain ⟨r,hr⟩ := (A.vertex D k _).mp ⟨t,hu⟩
  exact U.out.2 i j h _ r hr

private theorem flip_bounds (D : Subdivision Kind.K33.graph G) (s : Bool)
    (p : Perm3) (z : V) :
    ∀ i : Fin 3,i≠2 → TripodAttach.leaves (seat D s (p 0)) (seat D s (p 1)) z i=
      ((flip s p).on D).branch (Sum.inl i) := by
  intro i hi
  rw [flip_left]
  fin_cases i
  · rfl
  · rfl
  · exact (hi rfl).elim

/-- Replacing an entire column records its index on *every* original
wire, regardless of which pair of rows was originally prescribed. -/
theorem Fork.pivot (U : Fork D (seat D s (p 0)) (seat D s (p 1)) (seat D s (p 2)) P)
    (b : Fin 3) :
    ∃ S,IsKuratowski G S ∧ S \ D.edges = U.tree.trace ∧
        ∀ (i : Kind.K33.Edge) e, e∈(D.wire i).edges → (e∈S ↔ col s i≠b) := by
  let A := flip s p
  let X := A.on D
  have lab (i : Fin 3) : TripodAttach.leaves (seat D s (p 0)) (seat D s (p 1))
      (seat D s (p 2)) i=X.branch (Sum.inl i) := by
    by_cases h : i=2
    · subst i; exact (flip_left D s p 2).symm
    · exact flip_bounds D s p _ i h
  let Y := Exterior.allNodalWitness U.tree (flip_core U A) lab b
  refine ⟨Y.edges,⟨.K33,Y,rfl⟩,?_,?_⟩
  · ext e
    rw [Finset.mem_sdiff]
    have h := Exterior.allNodal_outside U.tree (flip_core U A) lab b e
    rw [A.edges] at h
    exact h
  intro i e he
  obtain ⟨j,rfl⟩ := A.e.surjective i
  rw [← A.wire_edges D] at he
  rw [flip_col]
  exact Exterior.allNodal_position_encoding U.tree (flip_core U A) lab b he

theorem Fork.opposite_pivot {b : Fin 3}
    (U : Fork D (seat D s (p 0)) (seat D s (p 1)) (seat D (!s) b) P) :
    ∃ S,IsKuratowski G S ∧ S \ D.edges = U.tree.trace ∧
        ∀ i : Kind.K33.Edge,col s i≠b → (D.wire i).edges ⊆ S := by
  let A := flip s p
  obtain ⟨Y,hy,hold⟩ := Tail.oppositeNode_witness U.tree (flip_core U A)
    (flip_bounds D s p _) (flip_right D s p b).symm
  refine ⟨Y.edges,⟨.K33,Y,rfl⟩,?_,?_⟩
  · ext e
    have h := hy e
    rw [A.edges] at h
    exact Finset.mem_sdiff.trans h
  intro i hi
  obtain ⟨j,rfl⟩ := A.e.surjective i
  rw [flip_col] at hi
  rw [← A.wire_edges D]
  exact hold _ hi

theorem Fork.mark_pivot (U : Fork D (seat D s (p 0)) (seat D s (p 1)) z P)
    (hz : MarkOf D z) : ∃ S,IsKuratowski G S ∧ S \ D.edges = U.tree.trace := by
  let A := flip s p
  obtain ⟨i,hi⟩ := hz
  obtain ⟨⟨a,b⟩,rfl⟩ := A.e.surjective i
  obtain ⟨m,hp,hl,hm⟩ := interior_index ((A.interior D (a,b) _).mpr hi)
  obtain ⟨Y,hy,_⟩ := Mixed.marked_witness (A.on D) b 2 a m U.tree
    (flip_core U A) (flip_bounds D s p _) hm.symm hp hl
  refine ⟨Y.edges,⟨.K33,Y,rfl⟩,?_⟩
  ext e
  have h := hy e
  rw [A.edges] at h
  exact Finset.mem_sdiff.trans h

#print axioms Fork.pivot
#print axioms Fork.opposite_pivot
#print axioms Fork.mark_pivot
end
end Kuratowski.OnePart.Six
