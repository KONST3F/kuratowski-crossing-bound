import Kuratowski.TripodPolicy

/-! Payment of every same-colour node-node request, including the
protected old carrier. The support, not a choice of presentation of the
subdivision, distinguishes the payments. -/
namespace Kuratowski.OnePart.Six
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
  K33Tripod FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : Graph V E} {D : Subdivision Kind.K33.graph G}
    {x y z : V} {P R F : Finset E}

variable [Fintype V] {C : Component D F} {chord : E → Prop} {S : Finset E}
    {pick : Bool → Perm3}

structure Paid (D : Subdivision Kind.K33.graph G) (F : Finset E)
    (C : Component D F) (chord : E → Prop) (pick : Bool → Perm3)
    (P S : Finset E) where
  s : Bool
  p : Perm3
  z : V
  request : Link D (seat D s (p 0)) (seat D s (p 1)) P
  terminal : OnCore D z
  first : seat D s (p 0)≠z
  second : seat D s (p 1)≠z
  fork : Fork D (seat D s (p 0)) (seat D s (p 1)) z P
  restrict : fork.tree.trace ⊆ pieceEdges D F chord (.outside C)
  real : IsKuratowski G S
  exact_trace : S \ D.edges = fork.tree.trace
  key : AllRow D F C s →
    ∀ (i : Kind.K33.Edge) e, e∈(D.wire i).edges → (e∈S ↔ col s i≠pick s (p 2))
  other : ¬AllRow D F C s → ∀ i,seat D s i≠z

namespace Paid
variable (U : Paid D F C chord pick P S) (W : Paid D F C chord pick R S)

include U in
theorem sub : P ⊆ S \ D.edges := by rw [U.exact_trace]; exact U.fork.sub

include U in
theorem unlinked (x y : V) : ¬Link D x y (S \ D.edges) := by
  rw [U.exact_trace]
  exact U.fork.not_link (seat_on _ _ _) (seat_on _ _ _) U.terminal U.request.ne U.first U.second x y

include W in
theorem touches {v : V} (hv : OnCore D v) (h : Touch G R v) :
    v = seat D U.s (U.p 0) ∨ v = seat D U.s (U.p 1) ∨ v = U.z := by
  obtain ⟨e,he,hi⟩ := h
  have sub := W.sub he
  rw [U.exact_trace] at sub
  exact U.fork.touch hv ⟨e,sub,hi⟩

theorem same_side : W.s=U.s := by
  by_contra hn
  have bound (i : Fin 3) (h : Touch G R (seat D W.s i)) : seat D W.s i=U.z := by
    rcases U.touches W (seat_on D W.s i) h with h|h|h
    · exact (hn (seat_class h)).elim
    · exact (hn (seat_class h)).elim
    · exact h
  exact W.request.ne ((bound _ (touch_start W.request)).trans
    (bound _ (touch_start W.request.symm)).symm)

theorem same_code (h : AllRow D F C U.s) : W.p 2 = U.p 2 := by
  have hs := U.same_side W
  have h' : AllRow D F C W.s := hs.symm ▸ h
  have code := W.key h'
  rw [hs] at code
  let j := pick U.s (U.p 2)
  obtain ⟨i,hi⟩ : ∃ i,col U.s i=j := by
    exact ⟨(j,j),by cases U.s <;> rfl⟩
  obtain ⟨e,he,_⟩ := (D.wire i).initial_incident
  have hh : e∉S := fun hx => (U.key h i e he).mp hx hi
  have hne := mt (code i e he).mpr hh
  exact (pick U.s).injective ((not_not.mp hne).symm.trans hi)

theorem match_pair (i : Fin 3) (hi : i≠2) (h : Touch G R (seat D W.s (W.p i))) :
    seat D W.s (W.p i)=seat D U.s (U.p 0) ∨ seat D W.s (W.p i)=seat D U.s (U.p 1) := by
  by_cases q : AllRow D F C U.s
  · have hn := U.same_code W q
    rw [U.same_side W]
    rcases three_cases U.p (W.p i) with h₀|h₁|h₂
    · exact .inl (congrArg _ h₀)
    · exact .inr (congrArg _ h₁)
    · exact (hi (W.p.injective (h₂.trans hn.symm))).elim
  rcases U.touches W (seat_on D _ _) h with e|e|e
  · exact .inl e
  · exact .inr e
  · rw [U.same_side W] at e
    exact (U.other q _ e).elim

include U W in
theorem decode : P=R := by
  have h := U.match_pair W 0 (by decide) (touch_start W.request)
  have g := U.match_pair W 1 (by decide) (touch_start W.request.symm)
  have hp := W.request
  have sub := W.sub
  rw [U.exact_trace] at sub
  rcases h with h|h <;> rcases g with g|g
  · exact (hp.ne (h.trans g.symm)).elim
  · rw [h,g] at hp
    exact U.fork.decode U.request hp sub
  · rw [h,g] at hp
    exact U.fork.decode U.request hp.symm sub
  · exact (hp.ne (h.trans g.symm)).elim

end Paid
variable [LinearOrder V] {TD : TreeData (frame D F C).inside} {a : Foot D F C}
    (A : Allocation D F C TD a chord) (B : Physical D) (M : Mode .K33)
    (ord : Arrange.Ordered D) (hc : ConnectedAfterTwo G F) (hG : G.Loopless)

include hG hc ord in
theorem pay_one (ha : a = departure D F C hc) (hp : Seats D M a.label.val pick)
    (r : Request D F C TD a) (hex : sameColour D (A.trace r)) :
    ∃ S,Nonempty (Paid D F C chord pick (A.trace r) S) ∧ (∀ e∈due B M r,e∈S) := by
  obtain ⟨s,p,l⟩ := bank_norm hex
  obtain ⟨_,_,Q,he,hu,_⟩ := A.link r
  rw [he] at hu
  have hx := seat_on D s (p 0)
  have hy := seat_on D s (p 1)
  by_cases pure : AllRow D F C s
  · have xz := seat_ne D s p (by decide : (0 : Fin 3)≠2)
    have yz := seat_ne D s p (by decide : (1 : Fin 3)≠2)
    obtain ⟨U,sub⟩ := augment hG l hu hx hy (all_row_full hc pure (p 2)) xz yz
    obtain ⟨S,hS,hE,code⟩ := U.pivot (pick s (p 2))
    refine ⟨S,⟨⟨s,p,_,l,seat_on _ _ _,xz,yz,U,sub,hS,hE,fun _ => code,
      fun hn => (hn pure).elim⟩⟩,?_⟩
    rw [due_map]
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact (code i _ (B.onWire i)).mpr (pure_safe A M hp l i hi)
  by_cases hm : Arrange.mixed D F C
  · have hz := depart_mark D F C hc ord hm
    have ne (i : Fin 3) : seat D s i ≠ (departure D F C hc).label.val :=
      fun h => branch_not_mark D ⟨_,h⟩ hz
    obtain ⟨U,sub⟩ := augment hG l hu hx hy (in_labels D F C _) (ne (p 0)) (ne (p 1))
    obtain ⟨S,hS,hE⟩ := U.mark_pivot hz
    refine ⟨S,⟨⟨s,p,_,l,(departure D F C hc).label.property,ne _,ne _,U,sub,hS,hE,
      fun hp => (pure hp).elim,fun _ => ne⟩⟩,?_⟩
    rw [due_map,mixed_free A M l ord hc ha hm]
    simp
  obtain ⟨b,hb,safe⟩ := other_safe A M l hc ha hm pure
  have ne (i : Fin 3) : seat D s i ≠ seat D (!s) b := by
    intro h
    have h' := seat_class h
    cases s <;> contradiction
  obtain ⟨U,sub⟩ := augment hG l hu hx hy hb (ne (p 0)) (ne (p 1))
  obtain ⟨S,hS,hE,kept⟩ := U.opposite_pivot
  refine ⟨S,⟨⟨s,p,_,l,seat_on _ _ _,ne _,ne _,U,sub,hS,hE,fun hp => (pure hp).elim,
    fun _ => ne⟩⟩,?_⟩
  rw [due_map]
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact kept i (safe i hi) (B.onWire i)

include hG hc ord in
/-- The map is on requests, not just endpoint pairs. It carries the
entire allocated path and every requested old edge. Its exterior
support can never be mistaken for a two-terminal path payment. -/
theorem tripod_payment (ha : a = departure D F C hc) :
    ∃ S : {r // sameColour D (A.trace r)} ↪ Finset E,∀ r,
      IsKuratowski G (S r) ∧ A.trace r.val ⊆ S r \ D.edges ∧
      S r \ D.edges ⊆ pieceEdges D F chord (.outside C) ∧
      (∀ e∈due B M r.val,e∈S r) ∧ ∀ x y,¬Link D x y (S r \ D.edges) := by
  obtain ⟨pick,hp⟩ := seats D M a.label.val
  let R := {r // sameColour D (A.trace r)}
  have exists_paid (r : R) := pay_one A B M ord hc hG ha hp r.val r.property
  let S (r : R) := (exists_paid r).choose
  have paid (r : R) : Nonempty (Paid D F C chord pick (A.trace r.val) (S r)) :=
    (exists_paid r).choose_spec.1
  have inj : Function.Injective S := by
    intro r t e
    have eq := paid r
    rw [e] at eq
    exact Subtype.ext (A.trace.injective (Paid.decode eq.some (paid t).some))
  refine ⟨⟨S,inj⟩,fun r => ?_⟩
  let U := (paid r).some
  exact ⟨U.real,U.sub,U.exact_trace.symm ▸ U.restrict,(exists_paid r).choose_spec.2,U.unlinked⟩

#print axioms Paid.decode
#print axioms pay_one
#print axioms tripod_payment
end
end Kuratowski.OnePart.Six
