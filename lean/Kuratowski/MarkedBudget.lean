import Kuratowski.MarkedCashier

/-! The weighted budget of a labelled plan, independently of any
terminal orders or corridor minimizer. The charge carrier is a set of
unordered pairs of physical edges. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def external (a : P.Pick) (Q : Finset E) :=
  ∃ r s, P.componentOf r ≠ P.componentOf s ∧ Q={P.edge r,P.edge s} ∧ P.Granted a r s

def internal (Q : Finset E) := ∃ q : P.Local, Q=q.2.val

def allowed (a : P.Pick) (Q : Finset E) := P.internal Q ∨ P.external a Q

variable {P}
namespace Grants
variable (A : P.Grants)

theorem issued_flip {a : P.Pick} {r s : P.Thread} {S : Finset E}
    (h : A.Issued a r s S) : A.Issued a s r S ∨
      (∃ (C N : P.Com) (l : P.Out C) (m : P.Out N),
        r=P.out C l ∧ s=P.out N m ∧ ¬Arrange.mixed P.D F C ∧ ¬Arrange.mixed P.D F N) := by
  cases h with
  | both _ _ hr hs _ t => exact .inl (.both _ _ hs hr _ (P.mixed_flip t))
  | left _ _ d hc hs z => exact .inl (.right _ _ d hs hc z)
  | right _ _ d hr hc z => exact .inl (.left _ _ d hc hr z)
  | neither _ _ _ hc hn _ => exact .inr ⟨_,_,_,_,rfl,rfl,hc,hn⟩

end Grants

variable (P)
def sortedExternal (index : P.Part → ℕ) (a : P.Pick) (Q : Finset E) :=
  ∃ r s, index (P.componentOf r) < index (P.componentOf s) ∧ Q={P.edge r,P.edge s} ∧
    P.Granted a r s

theorem sort_external {index : P.Part → ℕ} (hi : Function.Injective index) (a : P.Pick)
    {Q : Finset E} (h : P.external a Q) : P.sortedExternal index a Q := by
  obtain ⟨r,s,d,q,k⟩ := h
  rcases lt_or_gt_of_ne (hi.ne d) with e|e
  · exact ⟨r,s,e,q,k⟩
  · exact ⟨s,r,e,q.trans (Finset.pair_comm _ _),P.grant_flip k⟩

theorem two_draws (A : P.Grants) (a : P.Pick) (index : P.Part → ℕ)
    (hi : Function.Injective index) :
    ∃ B : {Q // P.external a Q} → Finset E, Function.Injective B ∧ ∀ z,
      IsKuratowski G (B z) ∧ P.doubles (B z) ∧ z.val ⊆ B z := by
  have one (z : {Q // P.external a Q}) :
      ∃ (S : Finset E) (r s : P.Thread), index (P.componentOf r) < index (P.componentOf s) ∧
        z.val={P.edge r,P.edge s} ∧ A.Issued a r s S := by
    obtain ⟨r,s,lt,eq,h⟩ := P.sort_external hi a z.property
    obtain ⟨S,hS⟩ := A.issue (fun h => lt.ne (congrArg index h)) h
    exact ⟨S,r,s,lt,eq,hS⟩
  refine ⟨fun z => (one z).choose,?_,?_⟩
  · intro z t ht
    obtain ⟨r,s,lz,eq,h⟩ := (one z).choose_spec
    obtain ⟨u,v,lt,et,g⟩ := (one t).choose_spec
    change (one z).choose=(one t).choose at ht
    rw [ht] at h
    have d := P.amid_couple (A.issued_amid h) (fun h => lz.ne (congrArg index h))
    have d' := P.amid_couple (A.issued_amid g) (fun h => lt.ne (congrArg index h))
    rcases P.couple_identifies d d' with ⟨e,f⟩|⟨e,f⟩
    · obtain ⟨rfl,rfl⟩ := A.uniqueness h g rfl e f
      exact Subtype.ext (eq.trans et.symm)
    · rw [e,f] at lz
      exact (lt_asymm lz lt).elim
  · intro z
    obtain ⟨r,s,lt,eq,h⟩ := (one z).choose_spec
    have g := A.issued_amid h
    refine ⟨g.1,⟨_,_,P.amid_couple g (fun h => lt.ne (congrArg index h))⟩,?_⟩
    rw [eq]
    exact Finset.insert_subset g.2.2.1 (Finset.singleton_subset_iff.mpr g.2.2.2)

variable [Fintype E]
abbrev OutsidePair (a : P.Pick) := {Q // P.external a Q}
abbrev InsidePair := {Q // P.internal Q}
def crossCost (a : P.Pick) (w : E → ℕ) :=
  ∑ z : P.OutsidePair a,edgeMass w z.val

theorem double_budget (A : P.Grants) (a : P.Pick) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    P.crossCost a w ≤ ∑ S ∈ P.doublePool,edgeMass w S := by
  let index := Fintype.equivFin P.Part
  obtain ⟨B,hB,h⟩ := P.two_draws A a (fun i => (index i).val) (fun _ _ h =>
    index.injective (Fin.ext h))
  refine sum_vouchers _ _ _ B ?_ hB (fun z => OnePartLedger.edgeMass_mono w hw (h z).2.2)
  intro z
  obtain ⟨hk,hd,_⟩ := h z
  refine Finset.mem_filter.mpr ⟨(mem_kuratowskiSets _ _ _).mpr ⟨?_,hk⟩,hd⟩
  obtain ⟨i,j,_,_,_,hs⟩ := hd
  exact P.exterior_active (hs.trans (Finset.union_subset (P.zone_active _) (P.zone_active _)))

theorem internal_budget (w : E → ℕ) :
    (∑ z : P.InsidePair,edgeMass w z.val) ≤ P.localCost w := by
  let U (z : P.InsidePair) := z.property.choose
  have read (z : P.InsidePair) : z.val=(U z).2.val := z.property.choose_spec
  have inj : Function.Injective U := by
    intro z t h
    exact Subtype.ext (by rw [read z,read t,h])
  exact sum_vouchers Finset.univ (fun q : P.Local => edgeMass w q.2.val) _ U
    (fun _ => Finset.mem_univ _) inj (fun z => by rw [read z])

def roomCost (a : P.Pick) (w : E → ℕ) :=
  (∑ z : P.InsidePair,edgeMass w z.val) + P.crossCost a w

def fixedCost (w : E → ℕ) :=
  w (P.centreEdge false) * w (P.centreEdge true) +
    P.oldCost (P.M.physical P.D) w + P.ribCost w

theorem weighted_budget (A : P.Grants) (a : P.Pick) (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    P.fixedCost w + P.roomCost a w ≤ weightedCount G w F := by
  have h0 := P.base_budget w hw
  have h1 := P.single_budget (P.M.physical P.D) w hw
  have hi := P.internal_budget w
  have h2 := P.double_budget A a w hw
  have h3 := P.rib_budget w hw
  have h4 := P.total_budget w
  unfold fixedCost roomCost
  omega

#print axioms weighted_budget
end
end Kuratowski.OnePart.Plan
