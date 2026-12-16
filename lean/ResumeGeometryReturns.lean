import ResumeGeometryStepping

/-! Reconstruction in the other direction: every incidence of a
physical core edge, and every incidence of a present chord, occurs on
one native dart at the specified old vertex. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (n : P.M.Segment → ℕ)

def Lit (x : V) (e : F) : Prop :=
  ∃ v : On P.D, v.val=x ∧ ∃ d ∈ P.socketsAt n v, P.ink n d = some e

theorem lit_pin (a : P.M.Pin) {e : F} (h : P.role (P.pinCode a) = some e) :
    P.Lit n (P.D.branch (P.M.pinAt a)) e := by
  refine ⟨P.M.positions P.D (.inl (P.M.pinAt a)),rfl,P.M.halfLift P.D n (P.M.port a),?_,
    (P.pin_ink n a).trans h⟩
  rw [P.sockets_node]
  exact List.mem_map_of_mem (P.M.on_ring _ a rfl)

theorem lit_left (i : k.Edge) (j : Fin (P.M.count P.D i)) :
    P.Lit n (P.M.mark P.D i j) (P.wireEdge i (P.M.index P.D i j.val)) := by
  refine ⟨P.M.positions P.D (.inr ⟨i,j⟩),rfl,?_⟩
  rw [P.sockets_mark]
  exact ⟨_,List.mem_cons_self,rfl⟩

theorem lit_right (i : k.Edge) (j : Fin (P.M.count P.D i)) :
    P.Lit n (P.M.mark P.D i j) (P.wireEdge i (P.M.index P.D i (j.val+1))) := by
  refine ⟨P.M.positions P.D (.inr ⟨i,j⟩),rfl,?_⟩
  rw [P.sockets_mark]
  exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩

theorem lit_start (i : k.Edge) (j : Fin (P.rail i).length) :
    P.Lit n ((P.rail i).vertex j.castSucc) (P.wireEdge i j) := by
  by_cases h : j.val=0
  · have eq : j=P.M.index P.D i 0 := Fin.ext (h.trans (P.M.index_in P.D i (Nat.zero_le _)).symm)
    rw [eq]
    change P.Lit n ((P.M.strand P.D i).vertex _) _
    rw [P.M.index_first]
    exact P.lit_pin n (.inl (i,false)) rfl
  · have jlt : j.val-1 < P.M.count P.D i := by
      change j.val - 1 < (P.rail i).length-1
      omega
    let l := (⟨j.val-1,jlt⟩ : Fin (P.M.count P.D i))
    have eq : j=P.M.index P.D i (l.val+1) := by
      exact Fin.ext ((Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm.trans
        (P.M.index_in P.D i l.isLt).symm)
    rw [eq]
    change P.Lit n ((P.M.strand P.D i).vertex _) _
    rw [P.M.index_step]
    exact P.lit_right n i l

theorem lit_end (i : k.Edge) (j : Fin (P.rail i).length) :
    P.Lit n ((P.rail i).vertex j.succ) (P.wireEdge i j) := by
  by_cases h : j.val<P.M.count P.D i
  · let l : Fin (P.M.count P.D i) := ⟨j.val,h⟩
    have eq : j=P.M.index P.D i l.val := Fin.ext (P.M.index_in P.D i h.le).symm
    rw [eq]
    exact P.lit_left n i l
  · have eq : j=P.M.payIndex P.D i := by
      apply Fin.ext
      change j.val = (P.rail i).length-1
      change ¬j.val<(P.rail i).length-1 at h
      omega
    rw [eq]
    change P.Lit n ((P.M.strand P.D i).vertex _) _
    rw [P.M.index_last]
    exact P.lit_pin n (.inl (i,true)) rfl

theorem lit_incident {x y v : V} {e : F} (h : G.Joins e.val x y)
    (hi : G.Incident e.val v) (hx : P.Lit n x e) (hy : P.Lit n y e) : P.Lit n v e := by
  unfold Graph.Incident at hi
  rcases h with h|h <;> rw [h] at hi <;>
    rcases hi with h|h <;> rw [← h] <;> assumption

theorem socket_found (v : On P.D) (e : F) :
    (∃ d ∈ P.socketsAt n v, P.ink n d = some e) ↔ P.OnBase e ∧ G.Incident e.val v.val := by
  constructor
  · rintro ⟨d,hd,he⟩
    exact P.socket_sound n hd he
  rintro ⟨hb,hi⟩
  have H : P.Lit n v.val e := by
    obtain ⟨⟨i,j⟩|u,he⟩ := (P.role_iff e).mpr hb
    · obtain rfl := Option.some.inj he
      exact P.lit_incident n ((P.rail i).adjacent j) hi (P.lit_start n i j) (P.lit_end n i j)
    · exact P.lit_incident n ((P.rib_iff u e).mp he) hi
        (P.lit_pin n (.inr (u,false)) he) (P.lit_pin n (.inr (u,true)) he)
  obtain ⟨u,hu,hd⟩ := H
  exact (show u=v from Subtype.ext hu) ▸ hd

end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.socket_found
