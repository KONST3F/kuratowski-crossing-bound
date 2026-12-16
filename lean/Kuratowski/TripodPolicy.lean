import Kuratowski.TripodRebase

/-! A single position code for every unordered pair of contacts on the
same side. Only the two anchored pairs can carry an old edge charge,
and their forbidden positions do not depend on the entering legs. -/
namespace Kuratowski.OnePart.Six
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
  K33Tripod FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : Graph V E} {D : Subdivision Kind.K33.graph G}
    {x y z : V} {P R F : Finset E}

theorem three_cases (p : Perm3) (a : Fin 3) : a=p 0 ∨ a=p 1 ∨ a=p 2 := by
  obtain ⟨i,rfl⟩ := p.surjective a
  fin_cases i <;> simp

private theorem reserve (a : Fin 3) (ban : Fin 3 → Option (Fin 3)) :
    ∃ f : Perm3, ∀ b c : Fin 3, a≠b → a≠c → b≠c → some (f c)≠ban b := by
  let p := Equiv.swap (0:Fin 3) a
  have ha : p 0 = a := Equiv.swap_apply_left _ _
  obtain ⟨u,v,_,uv,_,_,hu,hv⟩ := Exterior.assign_three_positions (ban (p 1)) (ban (p 2))
  obtain ⟨q,h₀,h₁⟩ := perm2 (by decide : 2≤3) u v uv
  change q 0 = u at h₀
  change q 1 = v at h₁
  let f := p.symm.trans ((Equiv.swap (0:Fin 3) 2).trans q)
  have f₂ : f (p 2)=u := by simp [f,h₀]
  have f₁ : f (p 1)=v := by simp [f,h₁,Equiv.swap_apply_def]
  refine ⟨f,fun b c ab ac bc => ?_⟩
  rw [← ha] at ab ac
  rcases (three_cases p b).resolve_left ab.symm with rfl|rfl <;>
      rcases (three_cases p c).resolve_left ac.symm with rfl|rfl
  · contradiction
  · rwa [f₂]
  · rwa [f₁]
  · contradiction

private theorem head_eq {α : Type} {L : List α} (h : L.length≤1) {x : α} (hx : x∈L) :
    L.head?=some x := by
  rcases L with _ | ⟨a,_|⟨b,t⟩⟩
  · contradiction
  · rw [List.eq_of_mem_singleton hx];rfl
  · simp at h

def Seats (D : Subdivision Kind.K33.graph G) (M : Mode .K33) (x : V)
    (pick : Bool → Perm3) :=
  ∀ (s : Bool) (a b c : Fin 3), seat D s a=x → a≠b → a≠c → b≠c →
    ∀ i∈M.old (.inl (bank s a)) (.inl (bank s b)), col s i≠pick s c

theorem seats (D : Subdivision Kind.K33.graph G) (M : Mode .K33) (x : V) :
    ∃ pick,Seats D M x pick := by
  have one (s : Bool) : ∃ f : Perm3, ∀ a b c, seat D s a=x → a≠b → a≠c → b≠c →
      ∀ i∈M.old (.inl (bank s a)) (.inl (bank s b)), col s i≠f c := by
    by_cases h : ∃ a,seat D s a=x
    · obtain ⟨a,rfl⟩ := h
      let ban (b : Fin 3) := (M.old (.inl (bank s a)) (.inl (bank s b))).head?.map (col s)
      obtain ⟨f,ok⟩ := reserve a ban
      refine ⟨f,?_⟩
      intro a' b c ha' ab ac bc i hi hi'
      obtain rfl := seat_inj ha'
      apply ok b c ab ac bc
      have hh := head_eq (Mode.sixNodes M _ _).1 hi
      simp only [ban,hh,Option.map_some,hi']
    · exact ⟨Equiv.refl _,fun a _ _ ha => (h ⟨a,ha⟩).elim⟩
  exact ⟨fun s => (one s).choose,fun s => (one s).choose_spec⟩

variable [Fintype V] [LinearOrder V] {C : Component D F}
    {TD : TreeData (frame D F C).inside} {a : Foot D F C} {chord : E → Prop}
    {s : Bool} {p : Perm3}

/-- Old carriers charged to an individual request; branch-to-branch
exits incur at most one, and internal crossings incur none. -/
def carriers (M : Mode .K33) : Request D F C TD a → List Kind.K33.Edge
  | .inl l => M.old (site D a.label) (site D l.val.val.label)
  | .inr _ => []

def due (B : Physical D) (M : Mode .K33) : Request D F C TD a → List E
  | .inl l => B.pay M (site D a.label) (site D l.val.val.label)
  | .inr _ => []

theorem due_map (B : Physical D) (M : Mode .K33) (r : Request D F C TD a) :
    due B M r = (carriers M r).map B.atWire := by cases r <;> rfl

theorem carrier_data (A : Allocation D F C TD a chord) (M : Mode .K33)
    {r : Request D F C TD a} (l : Link D (seat D s (p 0)) (seat D s (p 1)) (A.trace r))
    (hne : carriers M r ≠ []) :
    ∃ i j : Fin 3,seat D s i = a.label.val ∧ i≠j ∧ i≠p 2 ∧ j≠p 2 ∧
      carriers M r = M.old (.inl (bank s i)) (.inl (bank s j)) := by
  rcases r with t|_
  · have path := Link.outgoing A t
    have row {u : V} (hu : OnCore D u) (ht : Touch G (A.trace (.inl t)) u) :
        ∃ i, seat D s i = u ∧ i ≠ p 2 := by
      rcases touch_link l hu ht with he|he
      · exact ⟨p 0,he.symm,p.injective.ne (by decide)⟩
      · exact ⟨p 1,he.symm,p.injective.ne (by decide)⟩
    obtain ⟨i,hi,hu⟩ := row a.label.property (touch_start path)
    obtain ⟨j,hj,hv⟩ := row t.val.val.label.property (touch_start path.symm)
    refine ⟨i,j,hi,fun h => path.ne (hi.symm.trans ((congrArg (seat D s) h).trans hj)),hu,hv,?_⟩
    rw [carriers,site_branch D a.label hi,site_branch D t.val.val.label hj]
  · exact (hne rfl).elim

theorem pure_safe (A : Allocation D F C TD a chord) (M : Mode .K33)
    {pick : Bool → Perm3} (hp : Seats D M a.label.val pick)
    {r : Request D F C TD a} (l : Link D (seat D s (p 0)) (seat D s (p 1)) (A.trace r)) :
    ∀ i∈carriers M r,col s i ≠ pick s (p 2) := by
  by_cases hn : carriers M r = []
  · simp [hn]
  obtain ⟨i,j,hi,hij,hu,hv,hr⟩ := carrier_data A M l hn
  rw [hr]
  exact hp _ _ _ _ hi hij hu hv

omit [LinearOrder V] in
def AllRow (D : Subdivision Kind.K33.graph G) (F : Finset E) (C : Component D F) (s : Bool) :=
  ∀ x∈footLabels D F C, ∃ i : Fin 3,seat D s i=x

omit [LinearOrder V] in
theorem all_row_full (hc : ConnectedAfterTwo G F) (h : AllRow D F C s) (i : Fin 3) :
    seat D s i ∈ footLabels D F C := by
  let L := (Finset.univ : Finset (Fin 3)).image (seat D s)
  have sub : footLabels D F C ⊆ L := by
    intro x hx
    obtain ⟨j,hj⟩ := h _ hx
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have card : L.card ≤ 3 := Finset.card_image_le.trans (by decide)
  rw [Finset.eq_of_subset_of_card_le sub (card.trans (three_labels D F C hc))]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

omit [LinearOrder V] in
theorem by_shade (hm : ¬Arrange.mixed D F C) {x : V} (hx : x∈footLabels D F C)
    (hs : shade D x=s) : ∃ i,seat D s i=x := by
  obtain ⟨f,rfl⟩ := (mem_footLabels D F C _).mp hx
  obtain ⟨(i|i),hi⟩ := nodal D F C hm f
  · have hh := (shaded D false i).symm.trans ((congrArg (shade D) hi).trans hs)
    rw [← hh]
    exact ⟨_,hi⟩
  · have hh := (shaded D true i).symm.trans ((congrArg (shade D) hi).trans hs)
    rw [← hh]
    exact ⟨_,hi⟩

omit [LinearOrder V] in
theorem has_other (hm : ¬Arrange.mixed D F C) (h : ¬AllRow D F C s) :
    ∃ b, seat D (!s) b ∈ footLabels D F C := by
  by_contra hn
  apply h
  intro x hx
  by_cases hs : shade D x=s
  · exact by_shade hm hx hs
  have hh : shade D x=(!s) := by cases he : shade D x <;> cases s <;> simp_all
  obtain ⟨b,hb⟩ := by_shade hm hx hh
  exact (hn ⟨b,hb.symm ▸ hx⟩).elim

theorem other_safe (A : Allocation D F C TD a chord) (M : Mode .K33)
    {r : Request D F C TD a} (l : Link D (seat D s (p 0)) (seat D s (p 1)) (A.trace r))
    (hc : ConnectedAfterTwo G F) (ha : a = departure D F C hc)
    (hm : ¬Arrange.mixed D F C) (h : ¬AllRow D F C s) :
    ∃ b,seat D (!s) b ∈ footLabels D F C ∧ ∀ i∈carriers M r,col s i ≠ b := by
  obtain ⟨b,hb⟩ := has_other hm h
  by_cases hn : carriers M r = []
  · exact ⟨b,hb,by simp [hn]⟩
  obtain ⟨i,j,hi,_,_,_,hr⟩ := carrier_data A M l hn
  have second : ∃ c, seat D (!s) c∈footLabels D F C ∧ c≠b := by
    by_contra hno
    have hu : Arrange.uniqueColour D F C (shade D) (seat D (!s) b) := by
      refine ⟨hb,?_⟩
      intro x hx hs
      obtain ⟨c,rfl⟩ := by_shade hm hx (hs.trans (shaded _ _ _))
      by_cases eq : c=b
      · rw [eq]
      · exact (hno ⟨c,hx,eq⟩).elim
    rw [ha,depart_unique D F C hc hm _ hu] at hi
    have hh := seat_class hi
    cases s <;> contradiction
  obtain ⟨c,hc',hn'⟩ := second
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hn
  have lim : (carriers M r).length≤1 := by rw [hr];exact (Mode.sixNodes _ _ _).1
  obtain ⟨d,hd,hd'⟩ := Exterior.choose_avoiding (fun i => seat D (!s) i∈footLabels D F C)
    (x:=col s u) hc' hb hn'
  refine ⟨d,hd,?_⟩
  intro i hi
  rw [Option.some.inj ((head_eq lim hi).symm.trans (head_eq lim hu))]
  exact hd'.symm

theorem mixed_free (A : Allocation D F C TD a chord) (M : Mode .K33)
    {r : Request D F C TD a} (l : Link D (seat D s (p 0)) (seat D s (p 1)) (A.trace r))
    (ord : Arrange.Ordered D) (hc : ConnectedAfterTwo G F) (ha : a = departure D F C hc)
    (hm : Arrange.mixed D F C) : carriers M r = [] := by
  by_contra hn
  obtain ⟨i,_,hi,_⟩ := carrier_data A M l hn
  rw [ha] at hi
  exact branch_not_mark D ⟨_,hi⟩ (depart_mark D F C hc ord hm)

#print axioms seats
#print axioms pure_safe
#print axioms other_safe
#print axioms mixed_free
end
end Kuratowski.OnePart.Six
