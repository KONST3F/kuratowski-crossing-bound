import Mathlib.Data.List.Rotate

/-! Exact local alternatives for splitting a contracted vertex. The cyclic
word contains distinct rim neighbors; each may represent one or both original
spokes. Sublist witnesses retain the order of the actual neighbors. -/
namespace Kuratowski.CircularOwnership
open scoped Classical
universe u

inductive Owner where
  | one (side : Bool)
  | shared
  deriving DecidableEq

variable {A : Type u} (owner : A → Owner)

def Monochrome (side : Bool) (L : List A) : Prop :=
  ∀ x∈L, owner x=.one side

def Admits (x : A) (side : Bool) : Prop := owner x=.shared ∨ owner x=.one side

def InCircularOrder (R W : List A) : Prop :=
  ∃ L, R ~r L ∧ W.Sublist L

def Alternates (R : List A) : Prop :=
  ∃ (s : Bool) (a b c d : A), InCircularOrder R [a,b,c,d] ∧
    Admits owner a s ∧ Admits owner b (!s) ∧ Admits owner c s ∧ Admits owner d (!s)

def ThreeShared (R : List A) : Prop :=
  ∃ a b c, InCircularOrder R [a,b,c] ∧
    owner a=.shared ∧ owner b=.shared ∧ owner c=.shared

/-- Two blocks of single-owner ports, with zero, one, or two shared
boundary positions. This is the exact order allowing a planar split. -/
inductive SplitOrder (R : List A) : Prop where
  | zero (s : Bool) (L M : List A)
      (hOrder : R ~r (L++M)) (hL : Monochrome owner s L) (hM : Monochrome owner (!s) M)
  | one (s : Bool) (p : A) (L M : List A) (hp : owner p=.shared)
      (hOrder : R ~r (p::(L++M))) (hL : Monochrome owner s L) (hM : Monochrome owner (!s) M)
  | two (s : Bool) (p q : A) (L M : List A) (hp : owner p=.shared) (hq : owner q=.shared)
      (hOrder : R ~r (p::(L++q::M))) (hL : Monochrome owner s L) (hM : Monochrome owner (!s) M)

theorem split_rotate {R L : List A} (h : R ~r L) (hL : SplitOrder owner L) :
    SplitOrder owner R := by
  cases hL with
  | zero s a b ho ha hb => exact .zero s a b (h.trans ho) ha hb
  | one s p a b hp ho ha hb => exact .one s p a b hp (h.trans ho) ha hb
  | two s p q a b hp hq ho ha hb => exact .two s p q a b hp hq (h.trans ho) ha hb

theorem alternate_rotate {R L : List A} (h : R ~r L) (hL : Alternates owner L) :
    Alternates owner R := by
  obtain ⟨s,a,b,c,d,⟨M,ho,hsub⟩,ha,hb,hc,hd⟩ := hL
  exact ⟨s,a,b,c,d,⟨M,h.trans ho,hsub⟩,ha,hb,hc,hd⟩

theorem shared_rotate {R L : List A} (h : R ~r L) (hL : ThreeShared owner L) :
    ThreeShared owner R := by
  obtain ⟨a,b,c,⟨M,ho,hsub⟩,ha,hb,hc⟩ := hL
  exact ⟨a,b,c,⟨M,h.trans ho,hsub⟩,ha,hb,hc⟩

private theorem mono_nil (s : Bool) : Monochrome owner s [] := by simp [Monochrome]

private theorem mono_cons {s : Bool} {x : A} {L : List A} (h : owner x=.one s)
    (hL : Monochrome owner s L) : Monochrome owner s (x::L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h
  · exact hL _ hp

private theorem mono_append {s : Bool} {L M : List A}
    (hL : Monochrome owner s L) (hM : Monochrome owner s M) : Monochrome owner s (L++M) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hL p) (hM p)

private theorem list_cut (P : A → Prop) (L : List A) :
    (∀ x∈L,P x) ∨ ∃ a x b, L=a++x::b ∧ (∀ y∈a,P y) ∧ ¬P x := by
  classical
  induction L with
  | nil => exact Or.inl (by simp)
  | cons p L ih =>
    by_cases h : P p
    · rcases ih with H|⟨a,x,b,e,ha,hx⟩
      · exact Or.inl (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) (H x))
      · exact Or.inr ⟨p::a,x,b,by simp [e],fun x hx =>
          (List.mem_cons.mp hx).elim (fun e => e ▸ h) (ha x),hx⟩
    · exact Or.inr ⟨[],p,L,rfl,by simp,h⟩

private theorem nonshared_opposite {p : A} (s : Bool)
    (h : owner p≠.shared) (hn : owner p≠.one s) : owner p=.one (!s) := by
  cases hp : owner p with
  | shared => exact (h hp).elim
  | one r => cases s <;> cases r <;> simp_all

private theorem one_owner {p : A} (h : owner p≠.shared) : ∃ s, owner p=.one s := by
  cases hp : owner p with
  | shared => exact (h hp).elim
  | one s => exact ⟨s,rfl⟩

private theorem own_map_monochrome {L : List A} (s : Bool)
    (h : ∀ x∈L, owner x≠.shared) :
    Monochrome owner s L ∨ ∃ a x b, L=a++x::b ∧ Monochrome owner s a ∧ owner x=.one (!s) := by
  rcases list_cut (fun x => owner x=.one s) L with H|⟨a,x,b,e,ha,hx⟩
  · exact Or.inl H
  · exact Or.inr ⟨a,x,b,e,ha,nonshared_opposite owner s (h x (by simp [e])) hx⟩ 

private theorem sublist_cons_tail {p : A} {L R : List A} (h : L.Sublist R) :
    (p::L).Sublist (p::R) := List.cons_sublist_cons.mpr h

private theorem single_before {p : A} {L R : List A} (h : L.Sublist R) (Q : List A) :
    (p::L).Sublist (Q++p::R) :=
  (sublist_cons_tail h).trans (List.sublist_append_right Q _)

private theorem zero_shared {R : List A} (h : ∀ x∈R, owner x≠.shared) :
    SplitOrder owner R ∨ Alternates owner R := by
  cases R with
  | nil => exact Or.inl (.zero true [] [] (List.IsRotated.refl _) (mono_nil owner true) (mono_nil owner false))
  | cons a r =>
    obtain ⟨s,ha⟩ := one_owner owner (h a (by simp))
    have hr : ∀ x∈r,owner x≠.shared := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases own_map_monochrome owner s hr with H|⟨L,b,R,hR,hL,hb⟩
    · exact Or.inl (.zero s (a::r) [] (by simp [List.IsRotated.refl])
        (mono_cons owner ha H) (mono_nil owner (!s)))
    · subst r
      have hR' : ∀ x∈R,owner x≠.shared := fun x hx => hr x (by simp [hx])
      rcases own_map_monochrome owner (!s) hR' with H|⟨M,c,Q,hQ,hM,hc⟩
      · exact Or.inl (.zero s (a::L) (b::R) (List.IsRotated.refl _)
          (mono_cons owner ha hL) (mono_cons owner hb H))
      · subst R
        have hc' : owner c=.one s := by simpa using hc
        have hQ' : ∀ x∈Q,owner x≠.shared := fun x hx => hR' x (by simp [hx])
        rcases own_map_monochrome owner s hQ' with H|⟨N,d,B,hB,_,hd⟩
        · have ho : (a::(L++b::(M++c::Q))) ~r ((c::Q)++(a::L)++(b::M)) := by
            simpa only [List.append_assoc,List.cons_append] using
              (List.isRotated_append (l := (a::L)++(b::M)) (l' := c::Q))
          exact Or.inl (.zero s ((c::Q)++(a::L)) (b::M) ho
            (mono_append owner (mono_cons owner hc' H) (mono_cons owner ha hL))
            (mono_cons owner hb hM))
        · subst Q
          have hd₀ : ([d] : List A).Sublist (N++d::B) := List.singleton_sublist.mpr (by simp)
          have hsub : [a,b,c,d].Sublist (a::(L++b::(M++c::(N++d::B)))) :=
            sublist_cons_tail (single_before (single_before hd₀ M) L)
          exact Or.inr ⟨s,a,b,c,d,⟨_,List.IsRotated.refl _,hsub⟩,
            Or.inr ha,Or.inr hb,Or.inr hc',Or.inr hd⟩

private theorem one_shared {r : A} (hs : owner r=.shared) {L : List A}
    (hL : ∀ x∈L, owner x≠.shared) :
    SplitOrder owner (r::L) ∨ Alternates owner (r::L) := by
  cases L with
  | nil =>
    exact Or.inl (.one true r [] [] hs (List.IsRotated.refl _)
      (mono_nil owner true) (mono_nil owner false))
  | cons a R =>
    obtain ⟨s,ha⟩ := one_owner owner (hL a (by simp))
    have hr : ∀ x∈R,owner x≠.shared := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    rcases own_map_monochrome owner s hr with H|⟨B,b,S,hS,hB,hb⟩
    · exact Or.inl (.one s r (a::R) [] hs (by simp [List.IsRotated.refl])
        (mono_cons owner ha H) (mono_nil owner (!s)))
    · subst R
      have hS' : ∀ x∈S,owner x≠.shared := fun x hx => hr x (by simp [hx])
      rcases own_map_monochrome owner (!s) hS' with H|⟨C,c,T,hT,_,hc⟩
      · exact Or.inl (.one s r (a::B) (b::S) hs (List.IsRotated.refl _)
          (mono_cons owner ha hB) (mono_cons owner hb H))
      · subst S
        have hc' : owner c=.one s := by simpa using hc
        have hsub : [r,a,b,c].Sublist (r::a::(B++b::(C++c::T))) :=
          sublist_cons_tail (sublist_cons_tail (single_before
          (List.singleton_sublist.mpr (by simp : c∈C++c::T)) B))
        exact Or.inr ⟨!s,r,a,b,c,⟨_,List.IsRotated.refl _,hsub⟩,
          Or.inl hs,Or.inr (by simpa using ha),Or.inr hb,Or.inr (by simpa using hc')⟩

private theorem mixed_or_mono {L : List A} (h : ∀ x∈L,owner x≠.shared) :
    (∃ s, Monochrome owner s L) ∨
    ∃ (s : Bool) (a b : A), [a,b].Sublist L ∧ owner a=.one s ∧ owner b=.one (!s) := by
  cases L with
  | nil => exact Or.inl ⟨true,mono_nil owner true⟩
  | cons a R =>
    obtain ⟨s,ha⟩ := one_owner owner (h a (by simp))
    rcases own_map_monochrome owner s (fun x hx => h x (List.mem_cons_of_mem _ hx)) with H|⟨B,b,S,hR,_,hb⟩
    · exact Or.inl ⟨s,mono_cons owner ha H⟩
    · exact Or.inr ⟨s,a,b,sublist_cons_tail (List.singleton_sublist.mpr (by simp [hR])),ha,hb⟩

private theorem alternate_from_mixed {p q : A} {L M : List A}
    (hp : owner p=.shared) (hq : owner q=.shared)
    (h : ∃ (s : Bool) (a b : A), [a,b].Sublist L ∧ owner a=.one s ∧ owner b=.one (!s)) :
    Alternates owner (p::(L++q::M)) := by
  obtain ⟨s,a,b,hsub,ha,hb⟩ := h
  have hq₀ : [q].Sublist (q::M) := List.singleton_sublist.mpr (by simp)
  exact ⟨!s,p,a,b,q,⟨_,List.IsRotated.refl _,sublist_cons_tail (hsub.append hq₀)⟩,
    Or.inl hp,Or.inr (by simpa using ha),Or.inr hb,Or.inl hq⟩

private theorem two_shared {p q : A} {L M : List A}
    (hp : owner p=.shared) (hq : owner q=.shared)
    (hL : ∀ x∈L,owner x≠.shared) (hM : ∀ x∈M,owner x≠.shared) :
    SplitOrder owner (p::(L++q::M)) ∨ Alternates owner (p::(L++q::M)) := by
  rcases mixed_or_mono owner hL with ⟨s,H⟩|hm
  · rcases mixed_or_mono owner hM with ⟨t,K⟩|hm
    · by_cases ht : t=(!s)
      · subst t
        exact Or.inl (.two s p q L M hp hq (List.IsRotated.refl _) H K)
      · have he : t=s := by cases t <;> cases s <;> simp_all
        subst t
        cases L with
        | nil =>
          exact Or.inl (.two (!s) p q [] M hp hq (List.IsRotated.refl _)
            (mono_nil owner (!s)) (by simpa using K))
        | cons a l =>
          cases M with
          | nil => exact Or.inl (.two s p q (a::l) [] hp hq (List.IsRotated.refl _) H (mono_nil owner (!s)))
          | cons b m =>
            have hsA : [a].Sublist (a::l) := List.singleton_sublist.mpr (by simp)
            have hsB : [q,b].Sublist (q::b::m) :=
              sublist_cons_tail (List.singleton_sublist.mpr (by simp))
            exact Or.inr ⟨!s,p,a,q,b,
              ⟨_,List.IsRotated.refl _,sublist_cons_tail (hsA.append hsB)⟩,
              Or.inl hp,Or.inr (by simpa using H a (by simp)),Or.inl hq,
              Or.inr (by simpa using K b (by simp))⟩
    · apply Or.inr
      have hrot : (p::(L++q::M)) ~r (q::(M++p::L)) := by
        simpa only [List.cons_append] using (List.isRotated_append (l := p::L) (l' := q::M))
      exact alternate_rotate owner hrot (alternate_from_mixed owner hq hp hm)
  · exact Or.inr (alternate_from_mixed owner hp hq hm)

/-- In an actual simple rim, three shared spokes or four alternating spokes
give the distinct native branch contacts of the two Kuratowski templates.
If neither appears, all ownership transitions are confined to two cuts. -/
theorem split_dichotomy (R : List A) :
    SplitOrder owner R ∨ ThreeShared owner R ∨ Alternates owner R := by
  rcases list_cut (fun x => owner x≠.shared) R with hN|⟨L,p,M,hR,hL,hp⟩
  · rcases zero_shared owner hN with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · have hp' : owner p=.shared := Classical.not_not.mp hp
    have hrot : R ~r (p::(M++L)) := by
      rw [hR]
      simpa only [List.cons_append] using (List.isRotated_append (l := L) (l' := p::M))
    let T := M++L
    rcases list_cut (fun x => owner x≠.shared) T with hN|⟨P,q,Q,hT,hP,hq⟩
    · rcases one_shared owner hp' hN with h|h
      · exact Or.inl (split_rotate owner hrot h)
      · exact Or.inr (Or.inr (alternate_rotate owner hrot h))
    · have hq' : owner q=.shared := Classical.not_not.mp hq
      have hrot' : R ~r (p::(P++q::Q)) := by
        change R ~r p::T at hrot
        rwa [hT] at hrot
      rcases list_cut (fun x => owner x≠.shared) Q with hQ|⟨F,z,G,hQ,_,hz⟩
      · rcases two_shared owner hp' hq' hP hQ with h|h
        · exact Or.inl (split_rotate owner hrot' h)
        · exact Or.inr (Or.inr (alternate_rotate owner hrot' h))
      · have hz' : owner z=.shared := Classical.not_not.mp hz
        have hs : [p,q,z].Sublist (p::(P++q::Q)) :=
          sublist_cons_tail (single_before (List.singleton_sublist.mpr (by simp [hQ])) P)
        exact Or.inr (Or.inl ⟨p,q,z,⟨_,hrot',hs⟩,hp',hq',hz'⟩)

theorem ordered_nodup {R W : List A} (hR : R.Nodup) (h : InCircularOrder R W) : W.Nodup := by
  obtain ⟨L,hrot,hs⟩ := h
  exact hs.nodup (hrot.nodup_iff.mp hR)

#print axioms split_dichotomy
#print axioms ordered_nodup

end Kuratowski.CircularOwnership

