import ResumeGeometryTenants

/-! Local incidence at carrier marks and prototype pins. The paid last
edge of a split carrier uses the same physical incidence as the arm
on the far side of the central crossing. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
variable (M : Mode k)

def pinFamily : M.Pin → k.Edge ⊕ M.Rib
  | .inl (i,_) => .inl i
  | .inr (j,_) => .inr j

set_option maxHeartbeats 6000000 in
theorem pin_irredundant : ∀ a b : M.Pin, M.pinFamily a = M.pinFamily b →
    M.pinAt a = M.pinAt b → a=b := by cases M <;> decide +kernel

variable (D : Subdivision k.graph G) (i : k.Edge)

theorem index_first :
    (M.strand D i).vertex (M.index D i 0).castSucc = D.branch (M.startNode i) := by
  conv => rhs; rw [← (M.strand D i).first]
  exact congrArg (M.strand D i).vertex (Fin.ext (M.index_in D i (Nat.zero_le _)))

theorem index_last :
    (M.strand D i).vertex (M.payIndex D i).succ = D.branch (M.endNode i) := by
  conv => rhs; rw [← (M.strand D i).last]
  apply congrArg (M.strand D i).vertex
  apply Fin.ext
  change M.count D i + 1 = (M.strand D i).length
  exact Nat.sub_add_cancel (M.strand D i).positive

theorem index_step (j : Fin (M.count D i)) :
    (M.strand D i).vertex (M.index D i (j.val+1)).castSucc = M.mark D i j := by
  apply congrArg (M.strand D i).vertex
  exact Fin.ext ((M.index_in D i j.isLt).trans (congrArg (· + 1) (M.index_in D i j.isLt.le).symm))

theorem index_ne (j : Fin (M.count D i)) :
    M.index D i j.val ≠ M.index D i (j.val+1) := by
  intro h
  have he := congrArg Fin.val h
  rw [M.index_in D i j.isLt.le,M.index_in D i j.isLt] at he
  omega

end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def family : P.ColourPos → k.Edge ⊕ P.M.Rib
  | .inl ⟨i,_⟩ => .inl i
  | .inr j => .inr j

theorem pin_family (p : P.M.Pin) : P.family (P.pinCode p) = P.M.pinFamily p := by
  cases p <;> rfl

theorem pin_incident (p : P.M.Pin) {e : F} (h : P.role (P.pinCode p) = some e) :
    G.Incident e.val (P.D.branch (P.M.pinAt p)) := by
  rcases p with ⟨i,(_|_)⟩|⟨j,(_|_)⟩
  · obtain rfl := Option.some.inj h
    change G.Incident _ (P.D.branch (P.M.startNode i))
    conv => rhs; rw [← P.M.index_first P.D i]
    exact ((P.rail i).adjacent _).incident_left
  · obtain rfl := Option.some.inj h
    change G.Incident _ (P.D.branch (P.M.endNode i))
    conv => rhs; rw [← P.M.index_last P.D i]
    exact ((P.rail i).adjacent _).incident_right
  · exact ((P.rib_iff j e).mp h).incident_left
  · exact ((P.rib_iff j e).mp h).incident_right

theorem mark_neighbours (i : k.Edge) (j : Fin (P.M.count P.D i)) :
    G.Incident (P.wireEdge i (P.M.index P.D i j.val)).val (P.M.mark P.D i j) ∧
    G.Incident (P.wireEdge i (P.M.index P.D i (j.val+1))).val (P.M.mark P.D i j) := by
  refine ⟨((P.rail i).adjacent _).incident_right,?_⟩
  rw [← P.M.index_step P.D i j]
  exact ((P.rail i).adjacent _).incident_left

theorem mark_two (i : k.Edge) (j : Fin (P.M.count P.D i)) :
    P.wireEdge i (P.M.index P.D i j.val) ≠ P.wireEdge i (P.M.index P.D i (j.val+1)) :=
  fun h => P.M.index_ne P.D i j ((P.rail i).edge.injective (congrArg Subtype.val h))

variable (n : P.M.Segment → ℕ)
abbrev socketsAt (v : On P.D) := P.peakWord n (P.beds n (.inl v))

theorem sockets_node (v : k.Vertex) :
    P.socketsAt n (P.M.positions P.D (.inl v)) =
      (P.M.ring (.inl v)).map (P.M.halfLift P.D n) := by
  change (P.M.socket P.D n).word (P.M.atCore P.D n _) = _
  rw [P.M.core_tag]
  exact P.M.socket_node P.D n _

theorem sockets_mark (i : k.Edge) (j : Fin (P.M.count P.D i)) :
    P.socketsAt n (P.M.positions P.D (.inr ⟨i,j⟩)) =
      [P.M.laneLeft P.D n (.inl i) (j.castAdd (n (.inl i))),
       P.M.laneRight P.D n (.inl i) (j.castAdd (n (.inl i)))] := by
  change (P.M.socket P.D n).word (P.M.atCore P.D n _) = _
  rw [P.M.core_tag]
  exact P.M.socket_mark P.D n i j

theorem as_pin (v : k.Vertex) {d : P.edgeEnd n}
    (hd : d ∈ P.socketsAt n (P.M.positions P.D (.inl v))) :
    ∃ a : P.M.Pin, P.M.pinAt a = v ∧ P.M.halfLift P.D n (P.M.port a) = d := by
  rw [P.sockets_node] at hd
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hd
  obtain ⟨a,ha,rfl⟩ := P.M.ring_exhaustive _ _ hl
  exact ⟨a,ha,rfl⟩

theorem socket_sound {v : On P.D} {d : P.edgeEnd n} {e : F}
    (hd : d ∈ P.socketsAt n v) (he : P.ink n d = some e) :
    P.OnBase e ∧ G.Incident e.val v.val := by
  obtain ⟨p,rfl⟩ := (P.M.positions P.D).surjective v
  rcases p with a|⟨i,j⟩
  · obtain ⟨q,rfl,rfl⟩ := P.as_pin n _ hd
    rw [P.pin_ink] at he
    exact ⟨(P.role_iff e).mp ⟨_,he⟩,P.pin_incident _ he⟩
  rw [P.sockets_mark,List.mem_cons,List.mem_singleton] at hd
  rcases hd with rfl|rfl
  · obtain rfl := Option.some.inj he
    exact ⟨.inl (P.M.wire_exists P.D _ _),(P.mark_neighbours i j).1⟩
  · obtain rfl := Option.some.inj he
    exact ⟨.inl (P.M.wire_exists P.D _ _),(P.mark_neighbours i j).2⟩

theorem socket_unique {v : On P.D} {d f : P.edgeEnd n} {e : F}
    (hd : d ∈ P.socketsAt n v) (he : P.ink n d = some e)
    (hf : f ∈ P.socketsAt n v) (hg : P.ink n f = some e) : d=f := by
  obtain ⟨p,rfl⟩ := (P.M.positions P.D).surjective v
  rcases p with a|⟨i,j⟩
  · obtain ⟨q,hq,rfl⟩ := P.as_pin n _ hd
    obtain ⟨r,hr,rfl⟩ := P.as_pin n _ hf
    rw [P.pin_ink] at he hg
    have H := congrArg P.family (P.role_injective he hg)
    rw [P.pin_family,P.pin_family] at H
    rw [P.M.pin_irredundant q r H (hq.trans hr.symm)]
  rw [P.sockets_mark,List.mem_cons,List.mem_singleton] at hd hf
  rcases hd with rfl|rfl <;> rcases hf with rfl|rfl
  · rfl
  · exact (P.mark_two i j (Option.some.inj (he.trans hg.symm))).elim
  · exact (P.mark_two i j (Option.some.inj (hg.trans he.symm))).elim
  · rfl

end Plan
end
end Kuratowski.OnePart
#print axioms Kuratowski.OnePart.Plan.socket_unique
