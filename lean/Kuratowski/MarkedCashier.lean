import Kuratowski.MarkedCertificate

/-! Combine the two nodal procedures with any certified mixed-pair
witnesses. The fixed opposite trace recovers the marked thread first.
Only then is a nodal path (or tripod) decoded. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

/-- Auxiliary combinatorial grants; they involve no planar drawing
or choice of weights. -/
structure Grants : Prop where
  mixed : ∀ C r, P.componentOf r ≠ .inl C → ¬Arrange.mixed P.D F C →
    MarkOf P.D (P.source r).val → P.MixedGrant C r
  nodal : ∀ C N, C≠N → ¬Arrange.mixed P.D F C → ¬Arrange.mixed P.D F N →
    P.CrossGrant C N

variable {P}
namespace Grants
variable (A : P.Grants)

abbrev mix (C : P.Com) (r : P.Thread) (d : P.componentOf r ≠ .inl C)
    (hn : ¬Arrange.mixed P.D F C) (hm : P.marked (P.componentOf r)) :=
  (A.mixed C r d hn ((P.marked_iff r).mp hm)).choose

abbrev duo (C N : P.Com) (d : C≠N)
    (hc : ¬Arrange.mixed P.D F C) (hn : ¬Arrange.mixed P.D F N) :=
  (A.nodal C N d hc hn).choose

theorem mix_read {C : P.Com} {r : P.Thread} {d : P.componentOf r ≠ .inl C}
    {hn : ¬Arrange.mixed P.D F C} {hm : P.marked (P.componentOf r)}
    (z : {l : P.Out C // P.Run C r l}) :
    let S := A.mix C r d hn hm z
    P.Amid (P.out C z.val) r S ∧ (S \ P.D.edges) ∩ P.zone (P.componentOf r) = P.trace r := by
  obtain ⟨hk,hs,eq,hl⟩ := (A.mixed C r d hn ((P.marked_iff r).mp hm)).choose_spec z
  have he := P.trace_contains r
  rw [← eq] at he
  exact ⟨⟨hk,hs,hl,(Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1).1⟩,eq⟩

theorem mix_unique {C : P.Com} {r s : P.Thread} {d : P.componentOf r ≠ .inl C}
    {dn : P.componentOf s ≠ .inl C} {hn : ¬Arrange.mixed P.D F C}
    {hm : P.marked (P.componentOf r)} {hp : P.marked (P.componentOf s)}
    {z : {l : P.Out C // P.Run C r l}} {t : {l : P.Out C // P.Run C s l}}
    (eq : P.componentOf r = P.componentOf s)
    (he : A.mix C r d hn hm z = A.mix C s dn hn hp t) :
    P.out C z.val=P.out C t.val ∧ r=s := by
  have h := (A.mix_read (d:=d) (hn:=hn) (hm:=hm) z).2
  rw [he,eq,(A.mix_read (d:=dn) (hn:=hn) (hm:=hp) t).2] at h
  have u := P.trace_inj h
  subst s
  exact ⟨congrArg (fun z => P.out C z.val) ((A.mix C r d hn hm).injective he),rfl⟩

inductive Issued (a : P.Pick) : P.Thread → P.Thread → Finset E → Prop where
  | both (r s : P.Thread) (hr : P.marked (P.componentOf r)) (hs : P.marked (P.componentOf s))
      (S : Finset E) (ticket : P.MixedProof a r s S) : Issued a r s S
  | left (C : P.Com) (s : P.Thread) (d : P.componentOf s ≠ .inl C)
      (hc : ¬Arrange.mixed P.D F C) (hs : P.marked (P.componentOf s))
      (z : {l:P.Out C // P.Run C s l}) :
      Issued a (P.out C z.val) s (A.mix C s d hc hs z)
  | right (r : P.Thread) (C : P.Com) (d : P.componentOf r ≠ .inl C) (hr : P.marked (P.componentOf r))
      (hc : ¬Arrange.mixed P.D F C) (z : {l:P.Out C // P.Run C r l}) :
      Issued a r (P.out C z.val) (A.mix C r d hc hr z)
  | neither (C N : P.Com) (d : C≠N) (hc : ¬Arrange.mixed P.D F C)
      (hn : ¬Arrange.mixed P.D F N) (z : P.Clash C N) :
      Issued a (P.out C z.val.1) (P.out N z.val.2) (A.duo C N d hc hn z)

theorem issue {a : P.Pick} {r s : P.Thread} (d : P.componentOf r ≠ P.componentOf s)
    (h : P.Granted a r s) : ∃ S, A.Issued a r s S := by
  cases h with
  | both r s hr hs t =>
    obtain ⟨S,hS⟩ := t
    exact ⟨_,.both _ _ hr hs S hS⟩
  | left _ _ _ hc hs ok => exact ⟨_,.left _ _ d.symm hc hs ⟨_,ok⟩⟩
  | right _ _ _ hr hc ok => exact ⟨_,.right _ _ d hr hc ⟨_,ok⟩⟩
  | neither _ _ _ _ hc hn ok =>
    exact ⟨_,.neither _ _ (fun h => d (congrArg Sum.inl h)) hc hn ⟨(_, _),ok⟩⟩

theorem issued_amid {a : P.Pick} {r s : P.Thread} {S : Finset E}
    (h : A.Issued a r s S) : P.Amid r s S := by
  cases h with
  | both _ _ _ _ _ h => exact ⟨h.1,h.2.1,h.2.2.1.1,h.2.2.2.1⟩
  | left _ _ d hc hs z => exact (A.mix_read (d:=d) (hn:=hc) (hm:=hs) z).1
  | right _ _ d hr hc z => exact P.amid_flip (A.mix_read (d:=d) (hn:=hc) (hm:=hr) z).1
  | neither C N d hc hn z => exact (A.nodal C N d hc hn).choose_spec z

theorem uniqueness {a : P.Pick} {r s u v : P.Thread} {S U : Finset E}
    (h : A.Issued a r s S) (g : A.Issued a u v U)
    (he : S=U) (e : P.componentOf r=P.componentOf u) (f : P.componentOf s=P.componentOf v) :
    r=u ∧ s=v := by
  cases h with
  | both r s hr hs S ht =>
    subst U
    cases g with
    | both _ _ _ _ _ gt => exact ⟨P.ident_inj ht.2.2.1 gt.2.2.1 e,P.ident_inj ht.2.2.2 gt.2.2.2 f⟩
    | left _ _ _ hc _ _ | neither _ _ _ hc _ _ => exact (hc (Eq.mp (congrArg P.marked e) hr)).elim
    | right _ _ _ _ hc _ => exact (hc (Eq.mp (congrArg P.marked f) hs)).elim
  | left C s d hc hs z =>
    cases g with
    | both _ _ hu _ _ _ | right _ _ _ hu _ _ => exact (hc (Eq.mp (congrArg P.marked e.symm) hu)).elim
    | neither _ _ _ _ hn _ => exact (hn (Eq.mp (congrArg P.marked f) hs)).elim
    | left D v _ _ _ _ =>
      have : C=D := Sum.inl.inj e
      subst D
      exact A.mix_unique f he
  | right r C d hr hc z =>
    cases g with
    | both _ _ _ hv _ _ | left _ _ _ _ hv _ => exact (hc (Eq.mp (congrArg P.marked f.symm) hv)).elim
    | neither _ _ _ hn _ _ => exact (hn (Eq.mp (congrArg P.marked e) hr)).elim
    | right _ D _ _ _ _ =>
      have : C=D := Sum.inl.inj f
      subst D
      exact (A.mix_unique e he).symm
  | neither C N d hc hn z =>
    cases g with
    | both _ _ hu _ _ _ | right _ _ _ hu _ _ => exact (hc (Eq.mp (congrArg P.marked e.symm) hu)).elim
    | left _ _ _ _ hv _ => exact (hn (Eq.mp (congrArg P.marked f.symm) hv)).elim
    | neither D M _ _ _ t =>
      have : C=D := Sum.inl.inj e
      subst D
      have : N=M := Sum.inl.inj f
      subst M
      have u := (A.duo C N d hc hn).injective he
      subst t
      exact ⟨rfl,rfl⟩

#print axioms uniqueness
end Grants
end
end Kuratowski.OnePart.Plan
