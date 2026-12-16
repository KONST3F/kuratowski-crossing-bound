import Kuratowski.BGEarAssembly

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}
variable {G : Graph V E} {H : Graph U L}

noncomputable def oldVertices [Fintype V] (D : Subdivision H G) : Finset V := by
  classical
  exact Finset.univ.filter (subdividedUses D)

@[simp] theorem mem_oldVertices [Fintype V] (D : Subdivision H G) (v : V) :
    v∈oldVertices D ↔ subdividedUses D v := by
  classical
  simp [oldVertices]

def wireVertices [DecidableEq V] {s t : V} (P : G.Path s t) : Finset V :=
  Finset.univ.image P.vertex

@[simp] theorem mem_wireVertices [DecidableEq V] {s t : V} (P : G.Path s t) (v : V) :
    v∈wireVertices P ↔ Use G P v := by simp [wireVertices,Use]

theorem no_old_edge_out_of_branch [Fintype L] (D : Subdivision H G) {j : L}
    {x y : V} (hx : (D.wire j).Interior x)
    (hy : ¬Use G (D.wire j) y) {e : E} (he : G.Joins e x y) : e∉D.edges := by
  intro heold
  obtain ⟨k,hk⟩ := (Subdivision.mem_edges D e).mp heold
  obtain ⟨i,hi⟩ := (D.wire k).incident_vertex hk he.incident_left
  have hi₀ : i≠0 := by
    intro h
    rw [h,(D.wire k).first] at hi
    exact D.interior_avoids_branch j (H.ends k).1 (hi.symm ▸ hx)
  have hi₁ : i≠Fin.last (D.wire k).length := by
    intro h
    rw [h,(D.wire k).last] at hi
    exact D.interior_avoids_branch j (H.ends k).2 (hi.symm ▸ hx)
  have hkx : (D.wire k).Interior x := ⟨i,hi₀,hi₁,hi⟩
  have hkj : k=j := by
    by_contra h
    exact D.internal_disjoint _ _ h _ hkx hx
  subst k
  exact hy ((D.wire j).incident_vertex hk he.incident_right)

theorem clean_ear_outside_edges [Fintype L] (D : Subdivision H G) {x y : V}
    (p : G.Path x y) (hfresh : ∀ v, p.Interior v → ¬subdividedUses D v)
    (hends : ∀ e, G.Joins e x y → e∉D.edges) (j : L) :
    Disjoint p.edges (D.wire j).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hD := (Subdivision.mem_edges D e).mpr ⟨j,hf⟩
  obtain ⟨i,hi⟩ := p.mem_edges e |>.mp he
  have ha := p.adjacent i
  rw [hi] at ha
  have hl : subdividedUses D (p.vertex i.castSucc) := incident_to_support_is_used D hD ha.incident_left
  have hr : subdividedUses D (p.vertex i.succ) := incident_to_support_is_used D hD ha.incident_right
  have h₀ : i.castSucc=0 := by
    by_contra h
    have hh : i.castSucc≠Fin.last p.length := by
      intro hh
      have hh' := congrArg (fun x : Fin (p.length+1) => x.val) hh
      have hi' := i.isLt
      change i.val=p.length at hh'
      omega
    exact hfresh _ ⟨i.castSucc,h,hh,rfl⟩ hl
  have h₁ : i.succ=Fin.last p.length := by
    by_contra h
    have hh : i.succ≠0 := by
      intro hh
      have hh' := congrArg (fun x : Fin (p.length+1) => x.val) hh
      change i.val+1=0 at hh'
      omega
    exact hfresh _ ⟨i.succ,hh,h,rfl⟩ hr
  rw [h₀,h₁,p.first,p.last] at ha
  exact hends e ha hD


section
variable [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V]

def attach_actual_ear (D : Subdivision H G) {j : L}
    (T : AttachedEar G (oldVertices D) (wireVertices (D.wire j))
      (D.branch (H.ends j).1) (D.branch (H.ends j).2))
    {S : Finset L} (I : SplitSites D S) (K : EarLink H S)
    (hl : T.left=I.branch K.ends.1) (hr : T.right=I.branch K.ends.2)
    (hi : (D.wire j).Interior T.left) : EarAttach I K where
  wire := retarget T.wire hl hr
  fresh_interiors := by
    intro v h hv
    exact T.interiors_fresh v h ((mem_oldVertices D v).mpr hv)
  outside_edges := by
    intro e
    have hh := clean_ear_outside_edges D T.wire
      (fun v h hv => T.interiors_fresh v h ((mem_oldVertices D v).mpr hv))
      (fun e he => no_old_edge_out_of_branch D hi
        (fun h => T.right_other ((mem_wireVertices _ _).mpr h)) he) e
    exact hh

omit [Fintype L] [DecidableEq L] in
theorem attached_left_position (D : Subdivision H G) (j : L)
    (T : AttachedEar G (oldVertices D) (wireVertices (D.wire j))
      (D.branch (H.ends j).1) (D.branch (H.ends j).2)) :
    ∃ k : Fin ((D.wire j).length+1), 0<k.val ∧ k.val<(D.wire j).length ∧
      (D.wire j).vertex k=T.left := by
  obtain ⟨k,hk⟩ := (mem_wireVertices _ _).mp T.left_branch
  have hn₀ : k≠0 := by
    intro h
    rw [h,(D.wire j).first] at hk
    exact T.avoids_left_end ⟨0,T.wire.first.trans hk.symm⟩
  have hn₁ : k≠Fin.last (D.wire j).length := by
    intro h
    rw [h,(D.wire j).last] at hk
    exact T.avoids_right_end ⟨0,T.wire.first.trans hk.symm⟩
  have ha : k.val≠0 := fun h => hn₀ (Fin.ext h)
  have hb : k.val≠(D.wire j).length := fun h => hn₁ (Fin.ext h)
  exact ⟨k,Nat.pos_of_ne_zero ha,by have hk' := k.isLt; omega,hk⟩

def oneSite (D : Subdivision H G) (j : L) (i : Fin ((D.wire j).length+1))
    (h₁ : 0<i.val) (h₂ : i.val<(D.wire j).length) : SplitSites D ({j} : Finset L) where
  number e := by
    have h : e.1=j := Finset.mem_singleton.mp e.2
    exact h.symm ▸ i
  positive := by
    rintro ⟨e,he⟩
    have h : e=j := Finset.mem_singleton.mp he
    subst e
    exact h₁
  before_last := by
    rintro ⟨e,he⟩
    have h : e=j := Finset.mem_singleton.mp he
    subst e
    exact h₂

def twoSites (D : Subdivision H G) (j k : L) (i : Fin ((D.wire j).length+1))
    (r : Fin ((D.wire k).length+1))
    (h₁ : 0<i.val) (h₂ : i.val<(D.wire j).length)
    (h₃ : 0<r.val) (h₄ : r.val<(D.wire k).length) : SplitSites D ({j,k} : Finset L) where
  number e := if h : e.1=j then h.symm ▸ i else
    ((Finset.mem_insert.mp e.2).resolve_left h |> Finset.mem_singleton.mp).symm ▸ r
  positive := by
    rintro ⟨e,he⟩
    split
    · rename_i h
      change e=j at h
      subst e
      exact h₁
    · rename_i h
      have hh := Finset.mem_singleton.mp ((Finset.mem_insert.mp he).resolve_left h)
      subst e
      exact h₃
  before_last := by
    rintro ⟨e,he⟩
    split
    · rename_i h
      change e=j at h
      subst e
      exact h₂
    · rename_i h
      have hh := Finset.mem_singleton.mp ((Finset.mem_insert.mp he).resolve_left h)
      subst e
      exact h₄

omit [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V] in
theorem unit_wire_not_split (D : Subdivision H G) {S : Finset L} (I : SplitSites D S)
    (e : L) (he : (D.wire e).length=1) : e∉S := by
  intro h
  have ha := I.positive ⟨e,h⟩
  have hb := I.before_last ⟨e,h⟩
  change (I.number ⟨e,h⟩).val < (D.wire e).length at hb
  omega

theorem attached_ear_extension (D : Subdivision H G) (j : L)
    (T : AttachedEar G (oldVertices D) (wireVertices (D.wire j))
      (D.branch (H.ends j).1) (D.branch (H.ends j).2)) :
    ∃ (S : Finset L) (I : SplitSites D S) (K : EarLink H S) (A : EarAttach I K),
      D.edges ⊂ (earSubdivision I A).edges := by
  classical
  obtain ⟨i,hi,hi',hI⟩ := attached_left_position D j T
  have hiInt : (D.wire j).Interior T.left :=
    ⟨i,fun h => (Nat.ne_of_gt hi) (congrArg Fin.val h),
     fun h => (Nat.ne_of_lt hi') (congrArg Fin.val h),hI⟩
  rcases (mem_oldVertices D T.right).mp T.right_old with ⟨y,hy⟩ | ⟨k,hk⟩
  · have hy' : y≠(H.ends j).1 ∧ y≠(H.ends j).2 := by
      constructor
      · intro h
        have hmem : Use G (D.wire j) T.right :=
          ⟨0,(D.wire j).first.trans ((congrArg D.branch h).symm.trans hy)⟩
        exact T.right_other ((mem_wireVertices _ _).mpr hmem)
      · intro h
        have hmem : Use G (D.wire j) T.right :=
          ⟨Fin.last _,(D.wire j).last.trans ((congrArg D.branch h).symm.trans hy)⟩
        exact T.right_other ((mem_wireVertices _ _).mpr hmem)
    let p : ↥({j} : Finset L) := ⟨j,by simp⟩
    let I := oneSite D j i hi hi'
    let K := EarLink.toOld p y hy' (fun e => Subtype.ext (Finset.mem_singleton.mp e.2))
    have hl : T.left=I.branch K.ends.1 := hI.symm
    have hr : T.right=I.branch K.ends.2 := hy.symm
    let A := attach_actual_ear D T I K hl hr hiInt
    exact ⟨_,I,K,A,ear_strict I A⟩
  · obtain ⟨r,hr₀,hr₁,hr⟩ := hk
    have hrc₀ : 0<r.val := Nat.pos_of_ne_zero (fun h => hr₀ (Fin.ext h))
    have hrc₁ : r.val < (D.wire k).length := by
      have h := r.isLt
      have h' : r.val≠(D.wire k).length := fun h => hr₁ (Fin.ext h)
      omega
    have hjk : j≠k := by
      intro h
      subst k
      exact T.right_other ((mem_wireVertices _ _).mpr ⟨r,hr⟩)
    let p : ↥({j,k} : Finset L) := ⟨j,by simp⟩
    let q : ↥({j,k} : Finset L) := ⟨k,by simp⟩
    let I := twoSites D j k i r hi hi' hrc₀ hrc₁
    let K : EarLink H ({j,k} : Finset L) := EarLink.toNew p q (fun h => hjk (congrArg Subtype.val h))
      (fun e => (Finset.mem_insert.mp e.2).imp Subtype.ext (fun h => Subtype.ext (Finset.mem_singleton.mp h)))
    have hl : T.left=I.branch K.ends.1 := by
      change T.left=(D.wire j).vertex (I.number p)
      simpa [I,twoSites,p] using hI.symm
    have hr' : T.right=I.branch K.ends.2 := by
      change T.right=(D.wire k).vertex (I.number q)
      simpa [I,twoSites,q,Ne.symm hjk] using hr.symm
    let A := attach_actual_ear D T I K hl hr' hiInt
    exact ⟨_,I,K,A,ear_strict I A⟩

#print axioms attach_actual_ear
#print axioms attached_ear_extension

omit [Fintype L] [DecidableEq L] in
theorem actual_ear_when_long [Fintype U] [DecidableEq U]
    (D : Subdivision H G) (j : L) (hlong : 1<(D.wire j).length)
    (hsize : 4≤Fintype.card U)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    Nonempty (AttachedEar G (oldVertices D) (wireVertices (D.wire j))
      (D.branch (H.ends j).1) (D.branch (H.ends j).2)) := by
  classical
  let P := D.wire j
  let i : Fin (P.length+1) := ⟨1,by change 1<(D.wire j).length+1; omega⟩
  let x := P.vertex i
  have hx : x∈wireVertices P := (mem_wireVertices _ _).mpr ⟨i,rfl⟩
  have hx₀ : x≠D.branch (H.ends j).1 := by
    intro hh
    have h := P.vertex.injective (hh.trans P.first.symm)
    have h' := congrArg (fun z : Fin (P.length+1) => z.val) h
    change 1=0 at h'
    omega
  have hx₁ : x≠D.branch (H.ends j).2 := by
    intro hh
    have h := P.vertex.injective (hh.trans P.last.symm)
    have h' := congrArg (fun z : Fin (P.length+1) => z.val) h
    change 1=(D.wire j).length at h'
    omega
  have hy : ∃ a : U, a≠(H.ends j).1 ∧ a≠(H.ends j).2 := by
    by_contra hn
    let B : Finset U := {(H.ends j).1,(H.ends j).2}
    have hsub : (Finset.univ : Finset U)⊆B := by
      intro a _
      by_contra h
      exact hn ⟨a,(fun he => h (Finset.mem_insert.mpr (Or.inl he))),
        (fun he => h (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))))⟩
    have hh := Finset.card_le_card hsub
    rw [Finset.card_univ] at hh
    have hB : B.card≤2 := by
      exact Finset.card_insert_le _ _
    omega
  obtain ⟨a,ha₀,ha₁⟩ := hy
  have ha : D.branch a∉wireVertices P := by
    intro hh
    obtain ⟨k,hk⟩ := (mem_wireVertices _ _).mp hh
    by_cases h : k=0
    · rw [h,P.first] at hk
      exact ha₀ (D.branch.injective hk.symm)
    by_cases h' : k=Fin.last P.length
    · rw [h',P.last] at hk
      exact ha₁ (D.branch.injective hk.symm)
    · exact D.interior_avoids_branch j a ⟨k,h,h',hk⟩
  have hu : D.branch (H.ends j).1∈wireVertices P := (mem_wireVertices _ _).mpr ⟨0,P.first⟩
  have hv : D.branch (H.ends j).2∈wireVertices P := (mem_wireVertices _ _).mpr ⟨Fin.last _,P.last⟩
  exact ear_of_subdivided_branch G hu hv hx hx₀ hx₁
    ⟨(mem_oldVertices _ _).mpr (Or.inl ⟨a,rfl⟩),ha⟩ hc

theorem long_wire_extension [Fintype U] [DecidableEq U]
    (D : Subdivision H G) (j : L) (hlong : 1<(D.wire j).length)
    (hsize : 4≤Fintype.card U)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    ∃ (S : Finset L) (I : SplitSites D S) (K : EarLink H S) (A : EarAttach I K),
      D.edges ⊂ (earSubdivision I A).edges := by
  obtain ⟨T⟩ := actual_ear_when_long D j hlong hsize hc
  exact attached_ear_extension D j T

def oneWire {a b : V} {e : E} (hab : a≠b) (he : G.Joins e a b) : G.Path a b where
  length := 1
  positive := by decide
  vertex := ⟨Fin.cases a (fun _ => b), by
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
    · intro _
      rfl
    · intro h
      exact False.elim (hab h)
    · intro h
      exact False.elim (hab h.symm)
    · intro _
      apply congrArg Fin.succ
      have ha := u.isLt
      have hb := v.isLt
      exact Fin.ext (by omega)⟩
  edge := ⟨fun _ => e,by
    intro i j _
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by omega)⟩
  first := rfl
  last := rfl
  adjacent := fun i => by
    have h : i=0 := by
      have hi := i.isLt
      exact Fin.ext (by omega)
    subst i
    exact he

omit [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V] in
theorem oneWire_interior_empty {a b : V} {e : E} (hab : a≠b)
    (he : G.Joins e a b) (v : V) : ¬(oneWire hab he).Interior v := by
  rintro ⟨i,h₀,h₁,_⟩
  have hi := i.isLt
  change i.val<2 at hi
  by_cases hh : i.val=0
  · exact h₀ (Fin.ext hh)
  · exact h₁ (Fin.ext (by change i.val=1; omega))

omit [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V] in
theorem oneWire_edge {a b : V} {e f : E} (hab : a≠b) (he : G.Joins e a b)
    (h : f∈(oneWire hab he).edges) : f=e := by
  obtain ⟨i,hi⟩ := ((oneWire hab he).mem_edges f).mp h
  exact hi.symm

omit [Fintype V] [DecidableEq L] [DecidableEq V] in
theorem insert_actual_omitted_edge (D : Subdivision H G) {a b : U} {e : E}
    (hne : a≠b) (h : G.Joins e (D.branch a) (D.branch b)) (he : e∉D.edges) :
    ∃ T : Subdivision (H.addVirtual a b) G, D.edges ⊂ T.edges ∧
      (∀ a, T.branch a=D.branch a) ∧ (∀ j, (T.wire (some j)).edges=(D.wire j).edges) := by
  let p := oneWire (fun hh => hne (D.branch.injective hh)) h
  have hI : ∀ v, p.Interior v → ¬subdividedUses D v :=
    fun v hv => False.elim (oneWire_interior_empty _ _ v hv)
  have heD : ∀ j, Disjoint p.edges (D.wire j).edges := by
    intro j
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hh := oneWire_edge _ _ hf
    exact he ((Subdivision.mem_edges D e).mpr ⟨j,hh ▸ hg⟩)
  exact ⟨_,insert_old_strict D p hI heD,fun _ => rfl,insert_old_keep_branch D p hI heD⟩

#print axioms long_wire_extension
#print axioms insert_actual_omitted_edge

end
end Kuratowski.UnitRouting.Stage
