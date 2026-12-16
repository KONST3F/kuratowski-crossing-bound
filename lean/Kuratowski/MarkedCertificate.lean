import Kuratowski.MarkedRibs
import Kuratowski.MixedGrant
import Kuratowski.NodalGrant

/-! The decoder for two-owner proofs remembers a single optional
support leg per part. A witness may contain both the support leg and
the charged leg, but no unrelated outgoing leg of that part. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

abbrev Pick := P.Part → Option E
abbrev out (C : P.Com) (l : P.Out C) : P.Thread := .inl ⟨C,l⟩

def marked : P.Part → Prop
  | .inl C => Arrange.mixed P.D F C
  | .inr _ => True

theorem marked_iff (r : P.Thread) :
    P.marked (P.componentOf r) ↔ MarkOf P.D (P.source r).val := by
  rcases r with ⟨C,l⟩|e
  · exact ⟨fun h => depart_mark P.D F C P.conn P.ord h,
      fun h => ⟨_,in_labels P.D F C (P.a C),h⟩⟩
  · exact ⟨fun _ => P.lo_mark e,fun _ => trivial⟩

theorem trace_read {r t : P.Thread} (h : P.edge t ∈ P.trace r) : t=r := by
  have eq := P.zone_identifies (P.edge_zone t) (P.trace_zone r h)
  rcases r with ⟨C,l⟩|e <;> rcases t with ⟨C',m⟩|f
  · have : C' = C := Sum.inl.inj eq
    subst C'
    rw [trace,(P.alloc C).standard] at h
    rcases Finset.mem_union.mp h with hi|hg
    · obtain ⟨i,_,he⟩ := Finset.mem_map.mp hi
      have hh := (coordinateEmbed P.D F C).injective
        (a₁:=.inl i) (a₂:=.inr m.val.val) he
      contradiction
    rcases Finset.mem_insert.mp hg with ha|hb
    · exact (m.val.property (foot_id_inj P.D F C (Subtype.ext ha))).elim
    · exact P.edge_inj (Finset.mem_singleton.mp hb)
  · contradiction
  · contradiction
  · exact P.edge_inj (Finset.mem_singleton.mp h)

def Ident (a : P.Pick) (r : P.Thread) (S : Finset E) :=
  P.edge r ∈ S ∧ ∀ t : P.Thread, P.componentOf t=P.componentOf r → P.edge t∈S →
    t=r ∨ a (P.componentOf t)=some (P.edge t)

theorem ident_inj {a : P.Pick} {r t : P.Thread} {S : Finset E}
    (h : P.Ident a r S) (g : P.Ident a t S) (eq : P.componentOf r=P.componentOf t) : r=t := by
  rcases h.2 t eq.symm g.1 with h₀|h₀
  · exact h₀.symm
  rcases g.2 r eq h.1 with h₁|h₁
  · exact h₁
  rw [eq] at h₁
  exact P.edge_inj (Option.some.inj (h₁.symm.trans h₀))

def Amid (r s : P.Thread) (S : Finset E) :=
  IsKuratowski G S ∧ S \ P.D.edges ⊆ P.zone (P.componentOf r) ∪ P.zone (P.componentOf s) ∧
  P.edge r ∈ S ∧ P.edge s ∈ S

theorem amid_flip {r s : P.Thread} {S : Finset E} (h : P.Amid r s S) : P.Amid s r S :=
  ⟨h.1,by rw [Finset.union_comm]; exact h.2.1,h.2.2.symm⟩

theorem amid_couple {r s : P.Thread} {S : Finset E} (h : P.Amid r s S)
    (d : P.componentOf r ≠ P.componentOf s) : P.couple (P.componentOf r) (P.componentOf s) S :=
  ⟨d,⟨P.edge r,Finset.mem_inter.mpr ⟨h.2.2.1,P.edge_zone r⟩⟩,
    ⟨P.edge s,Finset.mem_inter.mpr ⟨h.2.2.2,P.edge_zone s⟩⟩,h.2.1⟩

def MixedProof (a : P.Pick) (r s : P.Thread) (S : Finset E) :=
  IsKuratowski G S ∧ S \ P.D.edges ⊆ P.zone (P.componentOf r) ∪ P.zone (P.componentOf s) ∧
  P.Ident a r S ∧ P.Ident a s S

theorem mixed_flip {a : P.Pick} {r s : P.Thread} {S : Finset E} (h : P.MixedProof a r s S) :
    P.MixedProof a s r S :=
  ⟨h.1,by rw [Finset.union_comm]; exact h.2.1,h.2.2.symm⟩

theorem ordinary {a : P.Pick} {r s : P.Thread} {S : Finset E}
    (d : P.componentOf r ≠ P.componentOf s) (hk : IsKuratowski G S)
    (hs : S \ P.D.edges=P.trace r ∪ P.trace s) : P.MixedProof a r s S := by
  have read {u v : P.Thread} (hu : P.componentOf u≠P.componentOf v)
      (he : S \ P.D.edges=P.trace u ∪ P.trace v) : P.Ident a u S := by
    constructor
    · have h : P.edge u ∈ S \ P.D.edges := by
        rw [he]; exact Finset.mem_union_left _ (P.trace_contains u)
      exact (Finset.mem_sdiff.mp h).1
    intro t ht hts
    have h : P.edge t ∈ S \ P.D.edges := Finset.mem_sdiff.mpr ⟨hts,P.zone_fresh (P.edge_zone t)⟩
    rw [he] at h
    rcases Finset.mem_union.mp h with h|h
    · exact .inl (P.trace_read h)
    · exact (hu (ht.symm.trans (congrArg P.componentOf (P.trace_read h)))).elim
  exact ⟨hk,by rw [hs]; exact Finset.union_subset_union (P.trace_zone _) (P.trace_zone _),
    read d hs,read d.symm (hs.trans (Finset.union_comm _ _))⟩

/-- Only geometric conditions for mixed/nonmixed pairs and the
native two-path certificate for a marked/marked pair are needed. -/
inductive Granted (a : P.Pick) : P.Thread → P.Thread → Prop where
  | both (r s : P.Thread) (hr : P.marked (P.componentOf r)) (hs : P.marked (P.componentOf s))
      (ticket : ∃ S, P.MixedProof a r s S) : Granted a r s
  | left (C : P.Com) (l : P.Out C) (s : P.Thread) (hc : ¬Arrange.mixed P.D F C)
      (hs : P.marked (P.componentOf s)) (ok : P.Run C s l) : Granted a (P.out C l) s
  | right (r : P.Thread) (C : P.Com) (l : P.Out C) (hr : P.marked (P.componentOf r))
      (hc : ¬Arrange.mixed P.D F C) (ok : P.Run C r l) : Granted a r (P.out C l)
  | neither (C N : P.Com) (l : P.Out C) (m : P.Out N) (hc : ¬Arrange.mixed P.D F C)
      (hn : ¬Arrange.mixed P.D F N) (ok : l.val.val.label.val≠m.val.val.label.val) :
      Granted a (P.out C l) (P.out N m)

theorem grant_flip {a : P.Pick} {r s : P.Thread} (h : P.Granted a r s) : P.Granted a s r := by
  cases h with
  | both r s hr hs t =>
    obtain ⟨S,hS⟩ := t
    exact .both _ _ hs hr ⟨S,P.mixed_flip hS⟩
  | left _ _ _ hc hs ok => exact .right _ _ _ hs hc ok
  | right _ _ _ hr hc ok => exact .left _ _ _ hc hr ok
  | neither _ _ _ _ hc hn ok => exact .neither _ _ _ _ hn hc ok.symm

#print axioms trace_read
#print axioms ordinary
end
end Kuratowski.OnePart.Plan
