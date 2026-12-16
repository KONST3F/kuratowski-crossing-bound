import Kuratowski.MarkedLinks

/-! A sharper, weight-free nodal ledger for charges between distinct parts.
Choose one incoming tree edge at every nonroot terminal in the graph of
eligible pairs. Pair each *physical* outgoing leg with one fixed leg of
the parent. The resulting unordered two-leg traces are already injective;
no summation over prices and no new path matching are needed. -/
namespace Kuratowski.OnePart.Nodal
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {S : Finset V} {root : V} {R : V→V→Prop}

def Reach (S : Finset V) (root : V) (R : V→V→Prop) : Prop :=
  ∀ C : Finset V, C⊆S → root∈C → C≠S → ∃ t∈S, t∉C ∧ ∃ x∈C, R t x

structure Parents (S : Finset V) (root : V) (R : V→V→Prop) where
  up : V→V
  fixed : up root=root
  member : ∀ t∈S, up t∈S
  eligible : ∀ t∈S, t≠root → R t (up t)
  noBack : ∀ t∈S, t≠root → up (up t)≠t

theorem Parents.move (P : Parents S root R) {t : V} (ht : t∈S) (hne : t≠root) :
    t ≠ P.up t := fun h => P.noBack t ht hne ((congrArg P.up h).symm.trans h.symm)

private theorem add_parent {C : Finset V} (P : Parents C root R) (hr : root∈C)
    {t x : V} (ht : t∉C) (hx : x∈C) (he : R t x) :
    Nonempty (Parents (insert t C) root R) := by
  let f (z : V) := if z=t then x else P.up z
  have act : f t=x := by simp [f]
  have keep {z : V} (hz : z∈C) : f z=P.up z := ite_eq_right (fun h : z=t => ht (h ▸ hz))
  refine ⟨⟨f,(keep hr).trans P.fixed,?_,?_,?_⟩⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_insert_of_mem (act.symm ▸ hx)
    · rw [keep hz]; exact Finset.mem_insert_of_mem (P.member z hz)
  · intro z hz hn
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [act]; exact he
    · rw [keep hz]; exact P.eligible z hz hn
  · intro z hz hn
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [act,keep hx]; exact fun h => ht (h ▸ P.member _ hx)
    · rw [keep hz,keep (P.member z hz)]; exact P.noBack z hz hn

theorem parents (hr : root∈S) (h : Reach S root R) : Nonempty (Parents S root R) := by
  suffices ∀ n : ℕ, ∀ C : Finset V, S.card-C.card=n → C⊆S → root∈C →
      Nonempty (Parents C root R) → Nonempty (Parents S root R) by
    refine this _ {root} rfl (Finset.singleton_subset_iff.mpr hr) (Finset.mem_singleton_self _) ?_
    exact ⟨⟨id,rfl,fun _ hz => hz,fun _ hz hn => (hn (Finset.mem_singleton.mp hz)).elim,
      fun _ hz hn => (hn (Finset.mem_singleton.mp hz)).elim⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro C hnum hs hc ⟨P⟩
    by_cases hcs : C=S
    · subst C; exact ⟨P⟩
    obtain ⟨t,ht,ht',x,hx,he⟩ := h C hs hc hcs
    have hu := Finset.insert_subset_iff.mpr ⟨ht,hs⟩
    have H := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem ht'] at H
    exact ih _ (by rw [Finset.card_insert_of_notMem ht']; omega) (insert t C)
      rfl hu (Finset.mem_insert_of_mem hc) (add_parent P hc ht' hx he)

/-- Connectivity via two centres. Loops are immaterial and directed
relations suffice as long as both inward directions are available. -/
theorem hub (a b : V) (ha : a∈S) (hb : b∈S)
    (hab : a=b ∨ R a b ∧ R b a)
    (h : ∀ x∈S, x=a ∨ x=b ∨ (R x a ∧ R a x) ∨ R x b ∧ R b x) :
    Reach S root R := by
  intro C hC hr hne
  by_contra hn
  have cl {x y : V} (hx : x∈S) (hy : y∈C) (he : R x y) : x∈C :=
    by_contra fun hp => hn ⟨x,hx,hp,y,hy,he⟩
  have one : a∈C ∨ b∈C := by
    rcases h root (hC hr) with e|e|e|e
    · exact .inl (e ▸ hr)
    · exact .inr (e ▸ hr)
    · exact .inl (cl ha hr e.2)
    · exact .inr (cl hb hr e.2)
  have both : a∈C ∧ b∈C := by
    rcases hab with rfl|hh
    · exact ⟨one.elim id id,one.elim id id⟩
    exact one.elim (fun h => ⟨h,cl hb h hh.2⟩) (fun h => ⟨cl ha h hh.1,h⟩)
  apply hne
  refine Finset.Subset.antisymm hC ?_
  intro x hx
  rcases h x hx with rfl|rfl|e|e
  · exact both.1
  · exact both.2
  · exact cl hx both.1 e.1
  · exact cl hx both.2 e.1

theorem cut_dense (hcard : 3≤S.card) (sym : ∀ x y, R x y → R y x)
    (miss : ∀ x∈S, ∀ y∈S, ∀ z∈S, x≠y → x≠z → ¬R x y → ¬R x z → y=z) :
    Reach S root R := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  have select : ∃ b∈S, a≠b ∧ R a b := by
    obtain ⟨b,hb,c,hc,hne⟩ := Finset.one_lt_card.mp
      (show 1<(S.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hb
    obtain ⟨h₃,h₄⟩ := Finset.mem_erase.mp hc
    by_cases h : R a b
    · exact ⟨b,h₂,h₁.symm,h⟩
    exact ⟨c,h₄,h₃.symm,by_contra fun hn => hne (miss a ha b h₂ c h₄ h₁.symm h₃.symm h hn)⟩
  obtain ⟨b,hb,hne,he⟩ := select
  apply hub a b ha hb (.inr ⟨he,sym _ _ he⟩)
  intro x hx
  by_cases hxa : x=a
  · exact .inl hxa
  by_cases hxb : x=b
  · exact .inr (.inl hxb)
  by_cases h : R x a
  · exact .inr (.inr (.inl ⟨h,sym _ _ h⟩))
  have hk : R x b := by_contra fun hn => hne (miss x hx a ha b hb hxa hxb h hn)
  exact .inr (.inr (.inr ⟨hk,sym _ _ hk⟩))

theorem cut_bipartite (c : V→Bool) (a b : V) (ha : a∈S) (hb : b∈S) (hc : c a ≠ c b)
    (span : ∀ x∈S, ∀ y, (y=a ∨ y=b) → c x ≠ c y → R x y ∧ R y x) :
    Reach S root R := by
  apply hub a b ha hb (.inr (span a ha b (.inr rfl) hc))
  intro x hx
  by_cases h : c x=c a
  · exact .inr (.inr (.inr (span x hx b (.inr rfl) (h ▸ hc))))
  exact .inr (.inr (.inl (span x hx a (.inl rfl) h)))

section Contacts
variable [Fintype V] [LinearOrder V] {G : Graph V E} {k : Kind}
variable {X : Subdivision k.graph G} {F : Finset E} {C : Component X F}
    {a : Foot X F C}

omit [LinearOrder V] in
theorem foot_mem (b : Foot X F C) : b.label.val∈footLabels X F C :=
  (mem_footLabels X F C _).mpr ⟨b,rfl⟩

abbrev Charged (a : Foot X F C) := Outgoing X F C a

variable (TD : TreeData (frame X F C).inside)
    (P : Parents (footLabels X F C) a.label.val R)

def mate (l : Charged a) : Foot X F C :=
  ((mem_footLabels X F C _).mp (P.member _ (foot_mem l.val.val))).choose

omit [LinearOrder V] in
theorem mate_label (l : Charged a) :
    (mate P l).label.val=P.up l.val.val.label.val :=
  ((mem_footLabels X F C _).mp (P.member _ (foot_mem l.val.val))).choose_spec

omit [LinearOrder V] in
theorem can_pair (l : Charged a) :
    R l.val.val.label.val (mate P l).label.val ∧ l.val.val.label.val≠(mate P l).label.val := by
  rw [mate_label]
  exact ⟨P.eligible _ (foot_mem l.val.val) l.property,P.move (foot_mem l.val.val) l.property⟩

def row (l : Charged a) : Finset E :=
  (TD.chain ((frame X F C).foot l.val.val).1 ((frame X F C).foot (mate P l)).1).map
    (treeMap X F C) ∪ {(mate P l).edge.val,l.val.val.edge.val}

theorem row_native (chord : E → Prop) (l : Charged a) :
    ∃ Q : G.Path (mate P l).label.val l.val.val.label.val,
      Q.edges=row TD P l ∧ Q.edges ⊆ pieceEdges X F chord (.outside C) ∧
        ∀ x, Q.Interior x → BelongsTo X F C x := by
  have hn := (can_pair P l).2
  let m : Leg X F C (mate P l) := ⟨l.val.val,fun h => hn (congrArg (fun f => f.label.val) h)⟩
  obtain ⟨Q,h,hs,hi⟩ := native_path X F C TD (mate P l) chord m hn
  rw [generator_physical] at h
  exact ⟨Q,h,hs,hi⟩

theorem read_row (l : Charged a) (b : Foot X F C) :
    b.edge.val ∈ row TD P l ↔ b=mate P l ∨ b=l.val.val := by
  have hlo : b.edge.val ∉ (TD.chain ((frame X F C).foot l.val.val).1
      ((frame X F C).foot (mate P l)).1).map (treeMap X F C) := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    have hh : Sum.inl i=Sum.inr b := (coordinateEmbed X F C).injective hi
    contradiction
  rw [row,Finset.mem_union,or_iff_right hlo,Finset.mem_insert,Finset.mem_singleton]
  exact or_congr
    ⟨fun h => foot_id_inj X F C (Subtype.ext h),fun h => h ▸ rfl⟩
    ⟨fun h => foot_id_inj X F C (Subtype.ext h),fun h => h ▸ rfl⟩

theorem row_inj : Function.Injective (row TD P) := by
  intro l m he
  by_contra hn
  have hlm : l.val.val≠m.val.val := fun h => hn (Subtype.ext (Subtype.ext h))
  have hl := (read_row TD P l l.val.val).mpr (.inr rfl)
  have hm := (read_row TD P m m.val.val).mpr (.inr rfl)
  rw [he] at hl
  rw [←he] at hm
  have ha := ((read_row TD P m l.val.val).mp hl).resolve_right hlm
  have hb := ((read_row TD P l m.val.val).mp hm).resolve_right hlm.symm
  apply P.noBack _ (foot_mem l.val.val) l.property
  have hh : m.val.val.label.val=P.up l.val.val.label.val :=
    (congrArg (fun f : Foot X F C => f.label.val) hb).trans (mate_label P l)
  rw [←hh,←mate_label P m,←ha]

include TD in
theorem rooted_bank (chord : E → Prop) (h : Reach (footLabels X F C) a.label.val R) :
    ∃ t : Charged a ↪ Finset E, ∀ l,
      l.val.val.edge.val ∈ t l ∧ t l ⊆ pieceEdges X F chord (.outside C) ∧
      ∃ b : Foot X F C, R l.val.val.label.val b.label.val ∧
        Link X b.label.val l.val.val.label.val (t l) ∧
        ∀ d : Foot X F C, d.edge.val ∈ t l ↔ d=b ∨ d=l.val.val := by
  obtain ⟨P⟩ := parents (foot_mem a) h
  refine ⟨⟨row TD P,row_inj TD P⟩,?_⟩
  intro l
  obtain ⟨Q,he,hs,hi⟩ := row_native TD P chord l
  have H := Link.of_piece Q hs hi
  rw [he] at hs H
  exact ⟨(read_row TD P l _).mpr (.inr rfl),hs,mate P l,(can_pair P l).1,H,read_row TD P l⟩

end Contacts

section Decode

variable {I J : Type} {L R K : Finset E}
    (l : I ↪ Finset E) (r : I → J ↪ Finset E)
    (hL : ∀ i, l i ⊆ L) (hR : ∀ i j, r i j ⊆ R)
    (hd : Disjoint L R)
    (W : I × J → Finset E)
    (ho : ∀ z, W z \ K = l z.1 ∪ r z.1 z.2)

include hL hR hd ho in
theorem decode (z : I × J) :
    (W z \ K) ∩ L=l z.1 ∧ (W z \ K) ∩ R=r z.1 z.2 := by
  rw [ho]
  constructor
  · ext e
    simpa only [Finset.mem_inter,Finset.mem_union] using
      (show (e∈l z.1 ∨ e∈r z.1 z.2) ∧ e∈L ↔ e∈l z.1 from
        ⟨fun h => h.1.resolve_right (fun hr => Finset.disjoint_left.mp hd h.2 (hR _ _ hr)),
         fun h => ⟨Or.inl h,hL _ h⟩⟩)
  · ext e
    simpa only [Finset.mem_inter,Finset.mem_union] using
      (show (e∈l z.1 ∨ e∈r z.1 z.2) ∧ e∈R ↔ e∈r z.1 z.2 from
        ⟨fun h => h.1.resolve_left (fun hl => Finset.disjoint_left.mp hd (hL _ hl) h.2),
         fun h => ⟨Or.inr h,hR _ _ h⟩⟩)

/- The right eligible graph may depend on the *left* leg. This
is the order required when the second pair must avoid the first. -/
include hL hR hd ho in
theorem dependent_injection : Function.Injective W := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  obtain ⟨p,q⟩ := decode l r hL hR hd W ho (a,b)
  obtain ⟨p',q'⟩ := decode l r hL hR hd W ho (a',b')
  rw [eq] at p q
  have ha : a=a' := l.injective (p.symm.trans p')
  subst a'
  exact congrArg (Prod.mk a) ((r a).injective (q.symm.trans q'))

include hL hR ho in
theorem avoids_single_zone (z : I × J) (hl : (l z.1).Nonempty) (hr : (r z.1 z.2).Nonempty)
    {A : Finset E} (hs : Disjoint A L ∨ Disjoint A R) : ¬ W z \ K ⊆ A := by
  intro h
  rw [ho] at h
  rcases hs with hs|hs
  · obtain ⟨e,he⟩ := hl
    exact Finset.disjoint_left.mp hs (h (Finset.mem_union_left _ he)) (hL _ he)
  · obtain ⟨e,he⟩ := hr
    exact Finset.disjoint_left.mp hs (h (Finset.mem_union_right _ he)) (hR _ _ he)
end Decode
#print axioms dependent_injection
#print axioms avoids_single_zone
#print axioms parents
#print axioms cut_dense
#print axioms cut_bipartite
#print axioms rooted_bank
end
end Kuratowski.OnePart.Nodal

