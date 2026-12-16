import Kuratowski.MixedFiveTripod
import Kuratowski.MixedCredit

/-! A mixed path in the complete base. Outside the exceptional
triangle the eligible graph contains either a complete graph minus
a matching or a spanning complete bipartite graph. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K5)

open Pass
variable {C : P.Com} {r : P.Thread} {i : Kind.K5.Edge} {c : Fin 5}

theorem paid5 (d : P.componentOf r ≠ .inl C)
    (hi : (P.D.wire i).Interior (P.source r).val) {a b : Fin 5} (hne : a ≠ b)
    (ok : pair5 i (P.toSite r) a b = true) :
    P.Credit C r (P.D.branch a) (P.D.branch b) := by
  rcases lt_or_gt_of_ne hne with h|h
  · apply P.credit_pair d ⟨i,hi⟩ a b
    rw [fromSite,site_mark _ _ hi]
    exact test5 _ _ _ _ h ok
  apply P.credit_symm
  apply P.credit_pair d ⟨i,hi⟩ b a
  rw [fromSite,site_mark _ _ hi]
  exact test5 _ _ _ _ h ((pair5_sym i _ a b) ▸ ok)

private theorem ordinary5 (d : P.componentOf r ≠ .inl C) (hc : ¬Arrange.mixed P.D F C)
    (hi : (P.D.wire i).Interior (P.source r).val)
    (hn : singular5 i (P.toSite r)=false) : P.MixedGrant C r := by
  apply P.reach_grant d
  apply cut_dense (R:=P.Credit C r) (three_labels P.D F C P.conn) (fun _ _ h => P.credit_symm h)
  intro x hx y hy z hz hxy hxz hxy' hxz'
  obtain ⟨a,rfl⟩ := P.branch_label hc hx
  obtain ⟨b,rfl⟩ := P.branch_label hc hy
  obtain ⟨u,rfl⟩ := P.branch_label hc hz
  have ab : a≠b := fun e => hxy (congrArg _ e)
  have au : a≠u := fun e => hxz (congrArg _ e)
  exact congrArg P.D.branch (pair5_miss _ _ _ _ _ hn ab au
    (Bool.eq_false_iff.mpr (fun h => hxy' (P.paid5 d hi ab h)))
    (Bool.eq_false_iff.mpr (fun h => hxz' (P.paid5 d hi au h))))

private theorem inner5 (hn : ¬Five.inc i c) (hc : ¬Arrange.mixed P.D F C) :
    ∃ x ∈ footLabels P.D F C,x ∈ P.triangle5 i c := by
  apply Finset.not_disjoint_iff.mp
  intro hd
  let Z := (Finset.univ : Finset (Fin 5)).image (fun a => P.D.branch a)
  have sub : footLabels P.D F C ∪ P.triangle5 i c ⊆ Z := by
    intro x hx
    apply Finset.mem_image.mpr
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨a,rfl⟩ := P.branch_label hc h
      exact ⟨a,Finset.mem_univ _,rfl⟩
    simp only [triangle5,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact ⟨_,Finset.mem_univ _,rfl⟩
  have le : Z.card ≤ 5 := Finset.card_image_le.trans (by decide)
  have h := (Finset.card_le_card sub).trans le
  have a : P.D.branch i.val.1≠P.D.branch c := fun e => hn (.inl (P.D.branch.injective e))
  have b : P.D.branch i.val.2≠P.D.branch c := fun e => hn (.inr (P.D.branch.injective e))
  have e : P.D.branch i.val.1≠P.D.branch i.val.2 :=
    fun e => ne_of_lt i.property (P.D.branch.injective e)
  rw [Finset.card_union_of_disjoint hd,triangle5,Finset.card_insert_of_notMem
    (by simp [e,a]),Finset.card_pair b] at h
  have := three_labels P.D F C P.conn
  omega

private theorem triangle_test5 : ∀ (i : Kind.K5.Edge) (c a b : Fin 5),
    ¬ Five.inc i c → (a=i.val.1 ∨ a=i.val.2 ∨ a=c) → (b≠i.val.1 ∧ b≠i.val.2 ∧ b≠c) →
    pair5 i (.inl c) a b = true := by
  unfold Kind.Edge Five.inc Graph.Incident Kind.graph Kind.Vertex
  decide +kernel

theorem mixed_five (d : P.componentOf r ≠ .inl C)
    (hc : ¬Arrange.mixed P.D F C) (hr : MarkOf P.D (P.source r).val) :
    P.MixedGrant C r := by
  obtain ⟨i,hi⟩ := hr
  by_cases hn : singular5 i (P.toSite r)=false
  · exact P.ordinary5 d hc hi hn
  obtain ⟨c,he,hn'⟩ : ∃ c : Fin 5,P.D.branch c=(P.target r).val ∧ ¬ Five.inc i c := by
    cases h : P.toSite r with
    | inr j => rw [h] at hn;exact (hn rfl).elim
    | inl c =>
      have t := lives P.D (P.target r)
      rw [←show P.toSite r=site P.D (P.target r) from rfl,h] at t
      refine ⟨c,t,?_⟩
      rw [h] at hn
      rintro (ha|ha)
      · change i.val.1=c at ha
        simp [singular5,host5,ha] at hn
      · change i.val.2=c at ha
        simp [singular5,host5,ha] at hn
  by_cases inside : footLabels P.D F C ⊆ P.triangle5 i c
  · exact P.triple_grant5 d hi he hn' inside
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp inside
  obtain ⟨y,hy,hy'⟩ := P.inner5 hn' hc
  have cross (u v : V) (hu : u∈footLabels P.D F C) (hv : v∈footLabels P.D F C)
      (hin : u∈P.triangle5 i c) (hout : v∉P.triangle5 i c) : P.Credit C r u v := by
    obtain ⟨a,rfl⟩ := P.branch_label hc hu
    obtain ⟨b,rfl⟩ := P.branch_label hc hv
    have ne : a≠b := fun e => hout (e ▸ hin)
    apply P.paid5 d hi ne
    rw [toSite,site_branch _ _ he]
    apply triangle_test5 _ _ _ _ hn'
    · simpa [triangle5] using hin
    · simpa [triangle5] using hout
  apply P.reach_grant d
  apply hub (R:=P.Credit C r) x y hx hy (.inr ⟨P.credit_symm (cross _ _ hy hx hy' hx'),cross _ _ hy hx hy' hx'⟩)
  intro z hz
  by_cases h : z∈P.triangle5 i c
  · have e : P.Credit C r z x := cross _ _ hz hx h hx'
    exact .inr (.inr (.inl ⟨e,P.credit_symm e⟩))
  have e : P.Credit C r y z := cross _ _ hy hz hy' h
  exact .inr (.inr (.inr ⟨P.credit_symm e,e⟩))

#print axioms mixed_five
end
end Kuratowski.OnePart.Plan
