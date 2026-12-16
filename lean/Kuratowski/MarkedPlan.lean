import Kuratowski.MarkedAnchor

/-! The canonical typed parts and requests associated to a native
subdivision. The plan is fully determined by the graph hypotheses, a
chosen base from prepare_base, and the common order on core terminals. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

structure Plan (G : Graph V E) (F : Finset E) (k : Kind) [Fintype V] [LinearOrder V]
    extends Base G F k where
  simple : G.IsSimple
  conn : ConnectedAfterTwo G F
  ord : Arrange.Ordered D

theorem plan_exists [Fintype V] (X : Subdivision k.graph G) (hG : G.IsSimple)
    (hc : ConnectedAfterTwo G F) (hX : X.edges⊆F) :
    ∃ (l : Kind) (o : LinearOrder V), @Nonempty (@Plan V E G F l _ o) := by
  obtain ⟨l,⟨B⟩⟩ := prepare_base X hG hX
  let := Arrange.order B.D
  exact ⟨l,‹LinearOrder V›,⟨⟨B,hG,hc,Arrange.in_order _⟩⟩⟩

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
abbrev Com := Component P.D F
abbrev Extra := {e : E // e∈pieceEdges P.D F (chord P.D) (.baseExtra e)}
abbrev a (C : P.Com) := departure P.D F C P.conn
abbrev tree (C : P.Com) := componentTree P.D F C P.simple.1
abbrev Out (C : P.Com) := Outgoing P.D F C (P.a C)
abbrev PairKey (C : P.Com) := Requests.Pair P.D F C (P.tree C) (P.a C)
abbrev Key (C : P.Com) := Request P.D F C (P.tree C) (P.a C)
abbrev Thread := ((C : P.Com) × P.Out C) ⊕ P.Extra
abbrev Local := (C : P.Com) × P.PairKey C
abbrev Part := P.Com ⊕ P.Extra

def alloc (C : P.Com) : Allocation P.D F C (P.tree C) (P.a C) (chord P.D) :=
  Classical.choice (allocate P.D F C (P.tree C) (P.a C) (chord P.D) P.conn P.simple)

def ports (C : P.Com) : List (E × Bool) :=
  physicalPorts P.D F C (P.tree C) (P.a C) P.simple.1

theorem ports_nodup (C : P.Com) : (P.ports C).Nodup :=
  physicalPorts_nodup P.D F C (P.tree C) (P.a C) P.simple.1

theorem extra_data (e : P.Extra) :
    e.val ∈ F ∧ e.val ∉ P.D.edges ∧ OnCore P.D (G.ends e.val).1 ∧ OnCore P.D (G.ends e.val).2 ∧
    ¬chord P.D e.val := by
  obtain ⟨h,hh⟩ := (mem_piece _ _ _ _ _).mp e.property
  exact ⟨h,((own_baseExtra_iff _ _ _ _ _).mp hh).2⟩

def lo (e : P.Extra) : On P.D :=
  ⟨min (G.ends e.val).1 (G.ends e.val).2,by
    rcases min_choice (G.ends e.val).1 (G.ends e.val).2 with h|h
    · rw [h]; exact (P.extra_data e).2.2.1
    · rw [h]; exact (P.extra_data e).2.2.2.1⟩

def hi (e : P.Extra) : On P.D :=
  ⟨max (G.ends e.val).1 (G.ends e.val).2,by
    rcases max_choice (G.ends e.val).1 (G.ends e.val).2 with h|h
    · rw [h]; exact (P.extra_data e).2.2.1
    · rw [h]; exact (P.extra_data e).2.2.2.1⟩

theorem extra_joins (e : P.Extra) : G.Joins e.val (P.lo e).val (P.hi e).val := by
  rcases le_total (G.ends e.val).1 (G.ends e.val).2 with h|h
  · exact .inl (Prod.ext (min_eq_left h).symm (max_eq_right h).symm)
  · exact .inr (Prod.ext (max_eq_left h).symm (min_eq_right h).symm)

theorem extra_link (e : P.Extra) : Link P.D (P.lo e).val (P.hi e).val {e.val} := by
  have u := Link.single P.D P.simple.1 e.val (P.extra_data e).2.1
  rcases P.extra_joins e with h|h
  · rw [h] at u; exact u
  · rw [h] at u; exact u.symm

theorem lo_mark (e : P.Extra) : MarkOf P.D (P.lo e).val := by
  rcases (on_iff_branch_or_mark _ _).mp (P.lo e).property with hn|hm
  · have hh := base_extra_mark P.toBase P.simple e.val e.property
    have hu : MarkOf P.D (P.lo e).val ∨ MarkOf P.D (P.hi e).val := by
      rcases P.extra_joins e with h|h
      · rw [h] at hh; exact hh
      · rw [h] at hh; exact hh.symm
    have less := P.ord.mark_first (hu.resolve_left (branch_not_mark P.D hn)) hn
    exact (not_lt_of_ge (min_le_max (a:=(G.ends e.val).1) (b:=(G.ends e.val).2)) less).elim
  · exact hm

def edge : P.Thread → E
  | .inl ⟨_,l⟩ => l.val.val.edge.val
  | .inr e => e.val

def source : P.Thread → On P.D
  | .inl ⟨C,_⟩ => (P.a C).label
  | .inr e => P.lo e

def target : P.Thread → On P.D
  | .inl ⟨_,l⟩ => l.val.val.label
  | .inr e => P.hi e

def componentOf : P.Thread → P.Part
  | .inl ⟨C,_⟩ => .inl C
  | .inr e => .inr e

def zoneId : P.Part → PieceId P.D F
  | .inl C => .outside C
  | .inr e => .baseExtra e.val

def zone (i : P.Part) : Finset E := pieceEdges P.D F (chord P.D) (P.zoneId i)

theorem zone_inj : Function.Injective P.zoneId := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (PieceId.outside.inj h)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext (PieceId.baseExtra.inj h))

theorem apart {i j : P.Part} (h : i ≠ j) : Disjoint (P.zone i) (P.zone j) :=
  pairwise_pieceEdges P.D F (chord P.D) (fun e => h (P.zone_inj e))

theorem off_core (i : P.Part) : Disjoint P.D.edges (P.zone i) := by
  have h : PieceId.core ≠ P.zoneId i := by cases i <;> simp [zoneId]
  have u := pairwise_pieceEdges P.D F (chord P.D) h
  rwa [exact_core_piece _ _ _ P.inside] at u

theorem off_chord (i : P.Part) {e : E} (he : e ∈ P.zone i) : ¬chord P.D e := by
  intro hc
  obtain ⟨hef,hh⟩ := (mem_piece _ _ _ _ _).mp he
  obtain ⟨hn,hx,hy⟩ := chord_outside hc
  have eq := (own_chord_iff P.D F (chord P.D) ⟨e,hef⟩ e).mpr ⟨rfl,hn,hx,hy,hc⟩
  rw [eq] at hh
  cases i <;> contradiction

theorem edge_zone (r : P.Thread) : P.edge r ∈ P.zone (P.componentOf r) := by
  rcases r with ⟨C,l⟩|e
  · exact Foot.in_piece P.D F l.val.val (chord P.D)
  · exact e.property

theorem edge_active (r : P.Thread) : P.edge r ∈ F :=
  ((mem_piece _ _ _ _ _).mp (P.edge_zone r)).choose

theorem edge_inj : Function.Injective P.edge := by
  intro r s h
  have eq : P.componentOf r = P.componentOf s := by
    by_contra hn
    exact Finset.disjoint_left.mp (P.apart hn) (P.edge_zone r) (h.symm ▸ P.edge_zone s)
  rcases r with ⟨C,l⟩|e <;> rcases s with ⟨C',m⟩|f
  · have : C = C' := Sum.inl.inj eq
    subst C'
    have hm : l = m := Subtype.ext (Subtype.ext (foot_id_inj P.D F C (Subtype.ext h)))
    rw [hm]
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext h)

def trace : P.Thread → Finset E
  | .inl ⟨C,l⟩ => (P.alloc C).trace (.inl l)
  | .inr e => {e.val}

theorem trace_link (r : P.Thread) : Link P.D (P.source r).val (P.target r).val (P.trace r) := by
  rcases r with ⟨C,l⟩|e
  · exact Link.outgoing (P.alloc C) l
  · exact P.extra_link e

theorem trace_contains (r : P.Thread) : P.edge r ∈ P.trace r := by
  rcases r with ⟨C,l⟩|e
  · exact (P.alloc C).contains (.inl l) (Finset.mem_singleton_self _)
  · exact Finset.mem_singleton_self _

theorem trace_zone (r : P.Thread) : P.trace r ⊆ P.zone (P.componentOf r) := by
  rcases r with ⟨C,l⟩|e
  · obtain ⟨_,_,_,he,hs,_⟩ := (P.alloc C).link (.inl l)
    rw [trace,← he]; exact hs
  · exact Finset.singleton_subset_iff.mpr e.property

def fromSite (r : P.Thread) := site P.D (P.source r)
def toSite (r : P.Thread) := site P.D (P.target r)
def route (r : P.Thread) := P.M.route (P.fromSite r) (P.toSite r)
def old (B : Physical P.D) (r : P.Thread) := B.pay P.M (P.fromSite r) (P.toSite r)

theorem valid (r : P.Thread) : P.M.valid (P.fromSite r) (P.toSite r) := by
  rcases r with ⟨C,l⟩|e
  · exact valid_departure P.D F C P.M P.conn P.ord P.simple.1 P.inside P.shape
      l.val.val l.property
  · obtain ⟨i,hi⟩ := P.lo_mark e
    rw [fromSite,source,site_mark P.D _ hi]
    exact valid_mark _ _ _

theorem settles (B : Physical P.D) (r : P.Thread) (hn : ¬Exceptional P.D (P.trace r)) :
    Settles G P.D.edges (P.trace r) (P.old B r) :=
  physical_payment B P.M _ _ (P.trace_link r) (P.valid r) hn

#print axioms edge_inj
#print axioms trace_zone
#print axioms settles
end Plan
#print axioms plan_exists
end
end Kuratowski.OnePart
