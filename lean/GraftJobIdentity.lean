import GraftWorkrooms

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)

private theorem inside_off {C : P.Com} (x : InsideE P.D F C) {v : V}
    (hv : G.Incident x.val.val v) : ¬OnCore P.D v := by
  rcases hv with rfl|rfl
  · exact x.property.1.choose
  · exact x.property.2.choose

private theorem inside_group {C D : P.Com} (x : InsideE P.D F C) (y : InsideE P.D F D)
    (h : x.val.val = y.val.val) : C = D := by
  obtain ⟨hc,he⟩ := x.property.1
  obtain ⟨hd,hf⟩ := y.property.1
  have H : (⟨(G.ends x.val.val).1,hc⟩ : Off P.D) = ⟨(G.ends y.val.val).1,hd⟩ :=
    Subtype.ext (congrArg (fun e => (G.ends e).1) h)
  exact he.symm.trans ((congrArg (component P.D F) H).trans hf)

private theorem extra_inside_ne (e : P.Extra) {C : P.Com} (x : InsideE P.D F C) :
    e.val ≠ x.val.val := by
  intro h
  have H := P.inside_off x (v:=(G.ends e.val).1) (Or.inl (congrArg (fun y => (G.ends y).1) h).symm)
  exact H (P.extra_data e).2.2.1

private theorem inside_foot_ne {C D : P.Com} (x : InsideE P.D F C) (a : Foot P.D F D) :
    x.val.val ≠ a.edge.val := by
  intro h
  have H : G.Incident x.val.val a.label.val := h.symm ▸ a.joins.incident_right
  exact P.inside_off x H a.label.property

private theorem return_same_ne_out {C : P.Com} (a : P.Return C) (b : P.Out C) :
    a.val.val.edge.val ≠ b.val.val.edge.val := by
  intro h
  have H := foot_id_inj P.D F C (Subtype.ext h)
  exact b.property ((congrArg (fun f : Foot P.D F C => f.label.val) H) ▸ a.property)

theorem privateEdge_inj : Function.Injective P.privateEdge := by
  rintro (⟨C,x⟩|⟨C,x⟩) (⟨D,y⟩|⟨D,y⟩) h
  · have H := congrArg Subtype.val h
    obtain rfl := P.inside_group x.val y.val H
    exact congrArg Sum.inl (congrArg (Sigma.mk C) (Subtype.ext (Subtype.ext h)))
  · exact (P.inside_foot_ne x.val y.val.val (congrArg Subtype.val h)).elim
  · exact (P.inside_foot_ne y.val x.val.val (congrArg Subtype.val h).symm).elim
  · obtain rfl := Foot.group_unique P.D F x.val.val y.val.val (congrArg Subtype.val h)
    exact congrArg Sum.inr (congrArg (Sigma.mk C) (Subtype.ext (Subtype.ext (foot_id_inj P.D F C h))))

theorem private_thread_ne (p : P.PrivateJob) (t : P.Thread) :
    (P.privateEdge p).val ≠ P.edge t := by
  rintro h
  rcases p with ⟨C,e⟩|⟨C,l⟩ <;> rcases t with ⟨D,u⟩|e'
  · exact P.inside_foot_ne e.val u.val.val h
  · exact P.extra_inside_ne e' e.val h.symm
  · obtain rfl := Foot.group_unique P.D F l.val.val u.val.val h
    exact P.return_same_ne_out l u h
  · exact P.foot_ne_extra l.val.val e' h

theorem jobEdge_inj (r : ℕ) : Function.Injective (P.jobEdge r) := by
  rintro (t|p) (u|q) h
  · exact congrArg Sum.inl (Subtype.ext (P.edge_inj (congrArg Subtype.val h)))
  · exact (P.private_thread_ne q.val t.val (congrArg Subtype.val h).symm).elim
  · exact (P.private_thread_ne p.val u.val (congrArg Subtype.val h)).elim
  · exact congrArg Sum.inr (Subtype.ext (P.privateEdge_inj h))

def globalJob (r : ℕ) : P.RoomJob r → P.Thread ⊕ P.PrivateJob
  | .inl t => .inl t.val
  | .inr p => .inr p.val

def globallyPaidEdge : P.Thread ⊕ P.PrivateJob → F
  | .inl t => ⟨P.edge t,P.edge_active _⟩
  | .inr p => P.privateEdge p

theorem globallyPaidEdge_inj : Function.Injective P.globallyPaidEdge := by
  rintro (t|p) (u|q) h
  · exact congrArg Sum.inl (P.edge_inj (congrArg Subtype.val h))
  · exact (P.private_thread_ne q t (congrArg Subtype.val h).symm).elim
  · exact (P.private_thread_ne p u (congrArg Subtype.val h)).elim
  · exact congrArg Sum.inr (P.privateEdge_inj h)

theorem jobEdge_global (r : ℕ) (j : P.RoomJob r) :
    P.jobEdge r j = P.globallyPaidEdge (P.globalJob r j) := by cases j <;> rfl

end
end Kuratowski.OnePart.Plan
