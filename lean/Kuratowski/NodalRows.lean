import Kuratowski.NodalHats

/-! For one-row parts, charge the two possible target positions to
different supporting edge sets. With a common row, the first target
already determines the second: equal arrivals are excluded. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal Six
  FiniteWitness Bank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33) {C N : P.Com}
    {U B : Finset E} {s : Bool}

theorem bit_decodes (h : AllRow P.D F C s) {p : Perm3}
    (hp : seat P.D s (p 0)=P.origin C)
    {l m : P.Out C} (hl : P.Hat l U) (hm : P.Hat m B) (he : U=B)
    (hb : P.bit s p (P.dest l)=P.bit s p (P.dest m)) : l=m :=
  hl.read m (P.same_bit h h hp hb) (he.symm ▸ hm.sub)

theorem path_row (d : C≠N) (hc : ¬Arrange.mixed P.D F C) (h : P.BothRows C)
    (g : AllRow P.D F N s) : P.CrossGrant C N := by
  obtain ⟨A⟩ := P.basis_plain hc h
  obtain ⟨p,hp⟩ := P.row_origin g
  choose T hT ht using P.row_cover g
  apply P.grant_by C N d (fun z => A.row z.val.1) (fun z => T z.val.2)
    (fun z => P.bit s p (P.dest z.val.2))
    (fun _ => A.zone _) (fun _ => (hT _).zone)
    (fun _ => A.contains _) (fun _ => (hT _).sub (P.leg_edge _))
  · intro z
    exact Trip.to_row d (A.link _) (A.zone _) (ht _) (hT _).zone
  · intro z z' e f g'
    exact Subtype.ext (Prod.ext (A.row.injective e) (P.bit_decodes g hp (hT _) (hT _) f g'))

def code (i j : Fin 2) : Fin 9 := ⟨i.val + 2*j.val,by omega⟩

theorem code_inj {i j i' j' : Fin 2} (he : code i j=code i' j') : i=i' ∧ j=j' := by
  have hh := congrArg Fin.val he
  simp only [code] at hh
  omega

theorem opposite_rows (d : C≠N) (h : AllRow P.D F C s)
    (g : AllRow P.D F N (!s)) : P.CrossGrant C N := by
  obtain ⟨p,hp⟩ := P.row_origin h
  obtain ⟨q,hq⟩ := P.row_origin g
  choose T hT ht using P.row_cover h
  choose U hU hu using P.row_cover g
  apply P.grant_by C N d (fun z => T z.val.1) (fun z => U z.val.2)
    (fun z => code (P.bit s p (P.dest z.val.1)) (P.bit (!s) q (P.dest z.val.2)))
    (fun _ => (hT _).zone) (fun _ => (hU _).zone)
    (fun _ => (hT _).sub (P.leg_edge _)) (fun _ => (hU _).sub (P.leg_edge _))
  · intro z
    exact Trip.opposite d (ht _) (hT _).zone (hu _) (hU _).zone
  · intro z z' e f he
    obtain ⟨i,j⟩ := code_inj he
    exact Subtype.ext (Prod.ext (P.bit_decodes h hp (hT _) (hT _) e i)
      (P.bit_decodes g hq (hU _) (hU _) f j))

theorem same_rows (d : C≠N) (h : AllRow P.D F C s)
    (g : AllRow P.D F N s) : P.CrossGrant C N := by
  obtain ⟨p,hp⟩ := P.row_origin h
  have hg := hp.trans (P.row_equal h g)
  choose T hT ht using P.row_cover h
  choose U hU hu using P.row_cover g
  have diff (z : P.Clash C N) : P.bit s p (P.dest z.val.1) ≠ P.bit s p (P.dest z.val.2) :=
    fun e => z.property (P.same_bit h g hp e)
  apply P.grant_by C N d (fun z => T z.val.1) (fun z => U z.val.2)
    (fun z => (P.bit s p (P.dest z.val.1)).castSucc)
    (fun _ => (hT _).zone) (fun _ => (hU _).zone)
    (fun _ => (hT _).sub (P.leg_edge _)) (fun _ => (hU _).sub (P.leg_edge _))
  · intro z
    exact Trip.same d (ht _) (hT _).zone (hu _) (hU _).zone
  · intro z z' e f he
    have i := Fin.castSucc_injective _ he
    have j : P.bit s p (P.dest z.val.2)=P.bit s p (P.dest z'.val.2) := by
      have := diff z
      have := diff z'
      omega
    exact Subtype.ext (Prod.ext (P.bit_decodes h hp (hT _) (hT _) e i)
      (P.bit_decodes g hg (hU _) (hU _) f j))

#print axioms path_row
#print axioms opposite_rows
#print axioms same_rows
end
end Kuratowski.OnePart.Plan
