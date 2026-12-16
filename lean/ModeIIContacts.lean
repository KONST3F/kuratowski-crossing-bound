import ModeIIFive

/-! Any active outside component joins its distinct actual labels by a
native path with no other core vertices. Mode II then has at most one
complementary-class branch label in any such component. -/
namespace Kuratowski.CoreBridges.ModeII

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v
variable {V₀ : Type u} {E₀ : Type v} {G₀ : Graph V₀ E₀} {k : Kind}
variable (X : Subdivision k.graph G₀) (F : Finset E₀)

def restrictGraph (S : Finset E₀) : Graph V₀ S := ⟨fun e => G₀.ends e.val⟩

theorem restrict_loopless (S : Finset E₀) (hG : G₀.Loopless) : (restrictGraph (G₀:=G₀) S).Loopless :=
  fun e => hG e.val

def lowerRestricted {x y : V₀} {S : Finset E₀} (P : (restrictGraph (G₀:=G₀) S).Path x y) :
    G₀.Path x y where
  length := P.length
  positive := P.positive
  vertex := P.vertex
  edge := P.edge.trans ⟨Subtype.val,Subtype.val_injective⟩
  first := P.first
  last := P.last
  adjacent := fun i => P.adjacent i

theorem lowerRestricted_edges {x y : V₀} {S : Finset E₀}
    (P : (restrictGraph (G₀:=G₀) S).Path x y) : (lowerRestricted P).edges⊆S := by
  intro e he
  obtain ⟨i,rfl⟩ := ((lowerRestricted P).mem_edges e).mp he
  exact (P.edge i).property

variable {X F}

theorem component_exact_path {z : Component X F} (f g : Foot X F z)
    (hne : f.label.val≠g.label.val) (hG : G₀.Loopless) (chord : E₀ → Prop) :
    ∃ P : G₀.Path f.label.val g.label.val, P.edges ⊆ pieceEdges X F chord (.outside z) ∧
      ∀ x, P.Interior x → ¬ OnCore X x := by
  let S := pieceEdges X F chord (.outside z)
  let R := restrictGraph (G₀:=G₀) S
  let good (x : V₀) := ¬ OnCore X x ∨ x=f.label.val ∨ x=g.label.val
  let step := Graph.StepGood R good
  let u := f.inner
  let v := g.inner
  have fg : Relation.EqvGen (OffAdjacent X F) u v :=
    component_sound X F (f.group.trans g.group.symm)
  have extend {a b : Off X} (h : Relation.EqvGen (OffAdjacent X F) a b) :
      component X F a=z → component X F b=z → Relation.EqvGen step a.val b.val := by
    induction h with
    | rel a b h =>
      intro ha _
      obtain ⟨e,he,hJ⟩ := h
      have hh := (exact_outside_piece X F chord z e).mpr ⟨he,a,hJ.incident_left,ha⟩
      exact .rel _ _ ⟨.inl a.property,.inl b.property,⟨e,hh⟩,hJ⟩
    | refl a =>
      intro _ _
      exact .refl _
    | symm _ _ _ IH =>
      intro ha hb
      exact .symm _ _ (IH hb ha)
    | trans a b c h h' IH IH' =>
      intro ha hc
      have hb : component X F b=z := (show component X F a=component X F b from Quotient.sound h).symm.trans ha
      exact .trans _ _ _ (IH ha hb) (IH' hb hc)
  have inside := extend fg f.group g.group
  have left : Relation.EqvGen step f.label.val u.val :=
    .rel _ _ ⟨.inr (.inl rfl),.inl u.property,⟨f.edge.val,Foot.in_piece X F f chord⟩,f.joins.symm⟩
  have right : Relation.EqvGen step v.val g.label.val :=
    .rel _ _ ⟨.inl v.property,.inr (.inr rfl),⟨g.edge.val,Foot.in_piece X F g chord⟩,g.joins⟩
  have all : Relation.EqvGen step f.label.val g.label.val := .trans _ _ _ left (.trans _ _ _ inside right)
  obtain ⟨P,hP⟩ := (Graph.path_of_eqvgen (restrict_loopless S hG) all).resolve_left hne
  refine ⟨lowerRestricted P,lowerRestricted_edges P,?_⟩
  rintro x ⟨i,hi,hj,he⟩
  change P.vertex i=x at he
  rcases hP i with ho|hf|hg
  · exact he ▸ ho
  · exact (hi (P.vertex.injective (hf.trans P.first.symm))).elim
  · exact (hj (P.vertex.injective (hg.trans P.last.symm))).elim

variable {Y : Subdivision Kind.K33.graph G₀} {opposite : Bool} {a d : Order}

theorem component_complementary_foot_unique (C : TwoChords Y F opposite a d)
    (hY : Y.edges⊆F) (h5 : NoNativeK5 G₀ F) (hG : G₀.Loopless) {z : Component Y F}
    (f g : Foot Y F z) {p q : Fin 3}
    (hf : f.label.val=Y.branch (otherNode opposite p))
    (hg : g.label.val=Y.branch (otherNode opposite q)) : p=q := by
  by_contra hn
  have hne : f.label.val≠g.label.val := by
    rw [hf,hg]
    exact fun h => hn (otherNode_inj _ (Y.branch.injective h))
  obtain ⟨P,hP,hV⟩ := component_exact_path f g hne hG (TrueChord Y)
  let Q := P.relabelEnds hf hg
  have hQ : Q.edges⊆F := fun e he => ((mem_piece Y F _ _ e).mp (hP he)).choose
  exact no_complementary_path C hY h5 hn Q hQ hV


def sameNode (opposite : Bool) (i : Fin 3) : U :=
  if opposite then Sum.inr i else Sum.inl i

@[simp] theorem nodeMap_same (i : Fin 3) :
    nodeMap opposite a d (.inl i) = sameNode opposite (a i) := by
  cases opposite <;> rfl

structure ActualChord (Y : Subdivision Kind.K33.graph G₀) (F : Finset E₀) (opposite : Bool) where
  edge : E₀
  p : Fin 3
  q : Fin 3
  distinct : p≠q
  active : edge∈F
  joins : G₀.Joins edge (Y.branch (sameNode opposite p)) (Y.branch (sameNode opposite q))

def pairMatches (p q r s : Fin 3) : Prop :=
  (p=r ∧ q=s) ∨ (p=s ∧ q=r)

private instance decPairMatches (p q r s : Fin 3) : Decidable (pairMatches p q r s) :=
  inferInstanceAs (Decidable ((p=r ∧ q=s) ∨ (p=s ∧ q=r)))

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def goodTriple (w : Triple) : Prop :=
  w.1≠w.2.1 ∧ w.1≠w.2.2 ∧ w.2.1≠w.2.2

private instance decTriple (w : Triple) : Decidable (goodTriple w) :=
  inferInstanceAs (Decidable (w.1≠w.2.1 ∧ w.1≠w.2.2 ∧ w.2.1≠w.2.2))

theorem distinct_pairs_order : ∀ (p q r s : Fin 3), p≠q → r≠s → ¬pairMatches p q r s →
    ∃ w : Triple, goodTriple w ∧ pairMatches w.1 w.2.1 p q ∧ pairMatches w.2.1 w.2.2 r s := by
  decide

def rawTriple (w : Triple) (i : Fin 3) : Fin 3 :=
  if i==0 then w.1 else if i==1 then w.2.1 else w.2.2

theorem rawTriple_inj : ∀ (w : Triple), goodTriple w → ∀ i j, rawTriple w i=rawTriple w j → i=j := by
  decide

def tripleOrder (w : Triple) (h : goodTriple w) : Order := ⟨rawTriple w,rawTriple_inj w h⟩

private theorem matching_joins {e : E₀} {p q r s : Fin 3} (h : pairMatches p q r s)
    (hJ : G₀.Joins e (Y.branch (sameNode opposite r)) (Y.branch (sameNode opposite s))) :
    G₀.Joins e (Y.branch (sameNode opposite p)) (Y.branch (sameNode opposite q)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hJ
  · exact hJ.symm

private theorem chord_ids_of_matches (hG : G₀.IsSimple)
    (c₀ c₁ : ActualChord Y F opposite) (h : pairMatches c₀.p c₀.q c₁.p c₁.q) :
    c₀.edge=c₁.edge := by
  have hJ := matching_joins h c₁.joins
  apply hG.2
  rcases hJ with hJ|hJ
  · rw [hJ]
    exact c₀.joins
  · rw [hJ]
    exact c₀.joins.symm

theorem ordered_chords (hG : G₀.IsSimple) (c₀ c₁ : ActualChord Y F opposite)
    (h : c₀.edge≠c₁.edge) :
    ∃ a : Order, ∃ d : Order, ∃ C : TwoChords Y F opposite a d,
      C.e₀=c₀.edge ∧ C.e₁=c₁.edge := by
  have hp := fun h' => h (chord_ids_of_matches hG c₀ c₁ h')
  obtain ⟨w,hw,h₀,h₁⟩ := distinct_pairs_order c₀.p c₀.q c₁.p c₁.q c₀.distinct c₁.distinct hp
  let a' := tripleOrder w hw
  let d' : Order := ⟨id,fun _ _ h => h⟩
  let C : TwoChords Y F opposite a' d' := {
    e₀:=c₀.edge
    e₁:=c₁.edge
    active₀:=c₀.active
    active₁:=c₁.active
    joins₀:=by
      change G₀.Joins c₀.edge (Y.branch (nodeMap opposite a' d' (.inl 0)))
        (Y.branch (nodeMap opposite a' d' (.inl 1)))
      rw [nodeMap_same,nodeMap_same]
      exact matching_joins h₀ c₀.joins
    joins₁:=by
      change G₀.Joins c₁.edge (Y.branch (nodeMap opposite a' d' (.inl 1)))
        (Y.branch (nodeMap opposite a' d' (.inl 2)))
      rw [nodeMap_same,nodeMap_same]
      exact matching_joins h₁ c₁.joins }
  exact ⟨a',d',C,rfl,rfl⟩


def classChords (Y : Subdivision Kind.K33.graph G₀) (F : Finset E₀) (o : Bool) : Finset E₀ := by
  classical
  exact F.filter fun e => ∃ c : ActualChord Y F o, c.edge=e

theorem mem_classChords {e : E₀} {o : Bool} :
    e∈classChords Y F o ↔ ∃ c : ActualChord Y F o, c.edge=e := by
  classical
  unfold classChords
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨c,rfl⟩
    exact ⟨c.active,c,rfl⟩

theorem other_eq_same (o : Bool) (x : Fin 3) : otherNode o x = sameNode (!o) x := by
  cases o <;> rfl

theorem opposite_no_chords {o : Bool} (C : TwoChords Y F o a d)
    (hY : Y.edges⊆F) (h5 : NoNativeK5 G₀ F) : classChords Y F (!o)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨c,rfl⟩ := mem_classChords.mp he
  have hJ := c.joins
  rw [← other_eq_same o c.p,← other_eq_same o c.q] at hJ
  exact no_opposite_chord C hY h5 c.distinct c.active hJ

theorem two_chords_of_classChords {o : Bool} (hG : G₀.IsSimple)
    (h : 2≤(classChords Y F o).card) : ∃ a d : Order, Nonempty (TwoChords Y F o a d) := by
  have hn : ¬ (classChords Y F o).card≤1 := by omega
  rw [Finset.card_le_one] at hn
  push Not at hn
  obtain ⟨e,he,f,hf,hef⟩ := hn
  obtain ⟨c₀,rfl⟩ := mem_classChords.mp he
  obtain ⟨c₁,rfl⟩ := mem_classChords.mp hf
  obtain ⟨a,d,C,_,_⟩ := ordered_chords hG c₀ c₁ hef
  exact ⟨a,d,⟨C⟩⟩


def pairType (p q : Fin 3) : Fin 3 :=
  if p==0 || q==0 then if p==1 || q==1 then 0 else 1 else 2

theorem pairType_matches :
    ∀ p q r s : Fin 3, p≠q → r≠s → pairType p q=pairType r s → pairMatches p q r s := by decide

theorem classChords_card_le_three (hG : G₀.IsSimple) (o : Bool) :
    (classChords Y F o).card≤3 := by
  let S := classChords Y F o
  let cx (e : S) : ActualChord Y F o := (mem_classChords.mp e.property).choose
  have hc (e : S) : (cx e).edge=e.val := (mem_classChords.mp e.property).choose_spec
  let m : S ↪ Fin 3 := ⟨fun e => pairType (cx e).p (cx e).q,fun e f h => by
    have hh := pairType_matches _ _ _ _ (cx e).distinct (cx f).distinct h
    exact Subtype.ext ((hc e).symm.trans ((chord_ids_of_matches hG _ _ hh).trans (hc f)))⟩
  calc
    S.card = (S.attach.map m).card := by simp
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := by decide


theorem exact_chord_regime (hG : G₀.IsSimple) (hY : Y.edges⊆F) (h5 : NoNativeK5 G₀ F) :
    ((classChords Y F false).card≤1 ∧ (classChords Y F true).card≤1) ∨
      ∃ (o : Bool) (a d : Order), Nonempty (TwoChords Y F o a d) ∧
        2≤(classChords Y F o).card ∧ classChords Y F (!o)=∅ := by
  by_cases h₀ : (classChords Y F false).card≤1 <;> by_cases h₁ : (classChords Y F true).card≤1
  · exact .inl ⟨h₀,h₁⟩
  · have h : 2≤(classChords Y F true).card := by omega
    obtain ⟨a,d,⟨C⟩⟩ := two_chords_of_classChords hG h
    exact .inr ⟨true,a,d,⟨C⟩,h,opposite_no_chords C hY h5⟩
  · have h : 2≤(classChords Y F false).card := by omega
    obtain ⟨a,d,⟨C⟩⟩ := two_chords_of_classChords hG h
    exact .inr ⟨false,a,d,⟨C⟩,h,opposite_no_chords C hY h5⟩
  · have h : 2≤(classChords Y F false).card := by omega
    obtain ⟨a,d,⟨C⟩⟩ := two_chords_of_classChords hG h
    exact .inr ⟨false,a,d,⟨C⟩,h,opposite_no_chords C hY h5⟩


section Counts
open Classical
variable [Fintype V₀]

def complementaryLabels (Y : Subdivision Kind.K33.graph G₀) (F : Finset E₀)
    (opposite : Bool) (z : Component Y F) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => Y.branch (otherNode opposite i)∈footLabels Y F z)

theorem complementaryLabels_atMostOne (C : TwoChords Y F opposite a d)
    (hY : Y.edges⊆F) (h5 : NoNativeK5 G₀ F) (hG : G₀.Loopless) (z : Component Y F) :
    (complementaryLabels Y F opposite z).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨f,hf⟩ := (mem_footLabels Y F z _).mp (Finset.mem_filter.mp hi).2
  obtain ⟨g,hg⟩ := (mem_footLabels Y F z _).mp (Finset.mem_filter.mp hj).2
  exact component_complementary_foot_unique C hY h5 hG f g hf hg

theorem complementaryLabels_anchored (C : TwoChords Y F opposite a d)
    (hY : Y.edges⊆F) (h5 : NoNativeK5 G₀ F) (hG : G₀.Loopless) (z : Component Y F)
    (h : (complementaryLabels Y F opposite z).Nonempty) :
    ∃ i, complementaryLabels Y F opposite z={i} := by
  have h₀ := Finset.card_pos.mpr h
  have h₁ := complementaryLabels_atMostOne C hY h5 hG z
  exact Finset.card_eq_one.mp (by omega)
end Counts





end
end Kuratowski.CoreBridges.ModeII

