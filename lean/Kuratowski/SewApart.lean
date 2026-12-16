import PLTranslate

/-! Native gluing of two PL drawings with disjoint edge sets. The
geometric separator may also have a common vertex. No events are
deleted, renumbered within a side or introduced by this operation. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {A B : Finset E}

def uses (G : Graph V E) (A : Finset E) (p : V) :=
  ∃ e ∈ A, G.Incident e p

/-- At most one common vertex suffices; what matters at sewing time
is literally sharing its coordinate, with the two sets of interiors apart. -/
structure Aligned (D : Drawing G A) (T : Drawing G B) : Prop where
  disjoint : Disjoint A B
  same : ∀ p, uses G A p → uses G B p → D.curves.place p = T.curves.place p
  separate : ∀ p q, D.curves.place p = T.curves.place q → p = q
  left_clear : ∀ (e : A) (q : V), ¬ (D.curves.arc e).interiorContains (T.curves.place q)
  right_clear : ∀ (f : B) (p : V), ¬ (T.curves.arc f).interiorContains (D.curves.place p)
  apart : ∀ (e : A) (f : B) (x : Plane), (D.curves.arc e).interiorContains x →
    ¬ (T.curves.arc f).interiorContains x

abbrev ileft (B : Finset E) (e : A) : ↥(A ∪ B) := ⟨e.val,Finset.subset_union_left e.property⟩
abbrev iright (A : Finset E) (f : B) : ↥(A ∪ B) := ⟨f.val,Finset.subset_union_right f.property⟩

theorem sides (e : ↥(A ∪ B)) : (∃ i : A, e=ileft B i) ∨ ∃ j : B, e=iright A j := by
  rcases Finset.mem_union.mp e.property with h|h
  · exact Or.inl ⟨⟨e.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨e.val,h⟩,rfl⟩

private theorem proper_implies {F : Finset E} {C : CurveSystem G F} {e f : F} {x : Plane}
    (h : C.Proper e f x) : (C.arc e).interiorContains x ∧ (C.arc f).interiorContains x := by
  obtain ⟨i,j,⟨t,a,b,ht⟩,⟨s,c,d,hs⟩,_⟩ := h
  exact ⟨⟨t,lt_of_le_of_lt ((C.arc e).knot i.castSucc).property.1 a,
    lt_of_lt_of_le b ((C.arc e).knot i.succ).property.2,ht⟩,
    ⟨s,lt_of_le_of_lt ((C.arc f).knot j.castSucc).property.1 c,
    lt_of_lt_of_le d ((C.arc f).knot j.succ).property.2,hs⟩⟩

private theorem proper_cast {F F' : Finset E} {C : CurveSystem G F} {C' : CurveSystem G F'}
    {e f : F} {e' f' : F'} (x : Plane) (he : C.arc e=C'.arc e') (hf : C.arc f=C'.arc f') :
    C.Proper e f x ↔ C'.Proper e' f' x := by
  unfold CurveSystem.Proper
  rw [he,hf]

variable {D : Drawing G A} {T : Drawing G B}

def Aligned.place (H : Aligned D T) : V ↪ Plane where
  toFun p := if uses G A p then D.curves.place p else T.curves.place p
  inj' := by
    intro p q eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact D.curves.place.injective eq
    · exact H.separate p q eq
    · exact (H.separate q p eq.symm).symm
    · exact T.curves.place.injective eq

theorem Aligned.place_left (H : Aligned D T) (p : V) (hp : uses G A p) :
    H.place p = D.curves.place p := ite_eq_left hp

theorem Aligned.place_right (H : Aligned D T) (p : V) (hp : uses G B p) :
    H.place p = T.curves.place p := by
  change (if uses G A p then _ else _) = _
  split
  · exact H.same _ ‹_› hp
  · rfl

def arc (D : Drawing G A) (T : Drawing G B) (e : ↥(A ∪ B)) : Arc :=
  if h : e.val ∈ A then D.curves.arc ⟨e.val,h⟩ else
    T.curves.arc ⟨e.val,(Finset.mem_union.mp e.property).resolve_left h⟩

theorem arc_left (e : A) : arc D T (ileft B e) = D.curves.arc e :=
  dite_eq_left e.property

theorem Aligned.arc_right (H : Aligned D T) (f : B) :
    arc D T (iright A f) = T.curves.arc f :=
  dite_eq_right (Finset.disjoint_left.mp H.disjoint.symm f.property)

def Aligned.curves (H : Aligned D T) : CurveSystem G (A ∪ B) where
  place := H.place
  arc := arc D T
  begin_at := by
    intro e
    rcases sides e with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [arc_left,D.curves.begin_at]
      exact (H.place_left _ ⟨_,i.property,.inl rfl⟩).symm
    · rw [H.arc_right,T.curves.begin_at]
      exact (H.place_right _ ⟨_,j.property,.inl rfl⟩).symm
  end_at := by
    intro e
    rcases sides e with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [arc_left,D.curves.end_at]
      exact (H.place_left _ ⟨_,i.property,.inr rfl⟩).symm
    · rw [H.arc_right,T.curves.end_at]
      exact (H.place_right _ ⟨_,j.property,.inr rfl⟩).symm
  avoid_vertices := by
    intro e p
    rcases sides e with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [arc_left]
      by_cases hp : uses G A p
      · rw [H.place_left p hp]; exact D.curves.avoid_vertices _ _
      · have al : H.place p = T.curves.place p := ite_eq_right hp
        rw [al]; exact H.left_clear _ _
    · rw [H.arc_right]
      by_cases hp : uses G A p
      · rw [H.place_left p hp]; exact H.right_clear _ _
      · have al : H.place p = T.curves.place p := ite_eq_right hp
        rw [al]; exact T.curves.avoid_vertices _ _

theorem Aligned.proper_left (H : Aligned D T) (e f : A) (x : Plane) :
    H.curves.Proper (ileft B e) (ileft B f) x ↔ D.curves.Proper e f x :=
  proper_cast x (arc_left e) (arc_left f)

theorem Aligned.proper_right (H : Aligned D T) (e f : B) (x : Plane) :
    H.curves.Proper (iright A e) (iright A f) x ↔ T.curves.Proper e f x :=
  proper_cast x (H.arc_right e) (H.arc_right f)

theorem Aligned.meetings (H : Aligned D T) (e f : ↥(A ∪ B)) (h : e ≠ f) (x : Plane)
    (he : (H.curves.arc e).interiorContains x) (hf : (H.curves.arc f).interiorContains x) :
    H.curves.Proper e f x := by
  change (arc D T e).interiorContains x at he
  change (arc D T f).interiorContains x at hf
  rcases sides e with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides f with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [arc_left,H.arc_right] at he hf
  · exact (H.proper_left _ _ _).mpr (D.all_meetings_proper _ _ (fun h' => h (congrArg (ileft B) h')) x he hf)
  · exact (H.apart i j x he hf).elim
  · exact (H.apart j i x hf he).elim
  · exact (H.proper_right _ _ _).mpr (T.all_meetings_proper _ _ (fun h' => h (congrArg (iright A) h')) x he hf)

theorem Aligned.triples (H : Aligned D T) (e f g : ↥(A ∪ B)) (hef : e ≠ f)
    (hfg : f ≠ g) (hge : g ≠ e) (x : Plane) (he : (H.curves.arc e).interiorContains x)
    (hf : (H.curves.arc f).interiorContains x) (hg : (H.curves.arc g).interiorContains x) : False := by
  change (arc D T e).interiorContains x at he
  change (arc D T f).interiorContains x at hf
  change (arc D T g).interiorContains x at hg
  rcases sides e with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides f with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    rcases sides g with ⟨l,rfl⟩|⟨l,rfl⟩ <;> simp only [arc_left,H.arc_right] at he hf hg
  · exact D.no_triple _ _ _ (fun h' => hef (congrArg (ileft B) h'))
      (fun h' => hfg (congrArg (ileft B) h')) (fun h' => hge (congrArg (ileft B) h')) x he hf hg
  · exact H.apart i l x he hg
  · exact H.apart i j x he hf
  · exact H.apart i j x he hf
  · exact H.apart j i x hf he
  · exact H.apart j i x hf he
  · exact H.apart l i x hg he
  · exact T.no_triple _ _ _ (fun h' => hef (congrArg (iright A) h'))
      (fun h' => hfg (congrArg (iright A) h')) (fun h' => hge (congrArg (iright A) h')) x he hf hg

def Aligned.leftEvent (H : Aligned D T) (i : Fin D.crossings) : H.curves.Crossing :=
  ⟨ileft B (D.event i).first,ileft B (D.event i).second,
    fun eq => (D.event i).distinct (Subtype.ext (congrArg (fun e : ↥(A ∪ B) => e.val) eq)),
    (D.event i).location,(H.proper_left _ _ _).mpr (D.event i).proper⟩

def Aligned.rightEvent (H : Aligned D T) (i : Fin T.crossings) : H.curves.Crossing :=
  ⟨iright A (T.event i).first,iright A (T.event i).second,
    fun eq => (T.event i).distinct (Subtype.ext (congrArg (fun e : ↥(A ∪ B) => e.val) eq)),
    (T.event i).location,(H.proper_right _ _ _).mpr (T.event i).proper⟩

def Aligned.event (H : Aligned D T) : Fin (D.crossings + T.crossings) → H.curves.Crossing :=
  Fin.addCases (motive := fun _ => H.curves.Crossing) H.leftEvent H.rightEvent

@[simp] theorem Aligned.event_left (H : Aligned D T) (i : Fin D.crossings) :
    H.event (Fin.castAdd T.crossings i) = H.leftEvent i := Fin.addCases_left _
@[simp] theorem Aligned.event_right (H : Aligned D T) (i : Fin T.crossings) :
    H.event (Fin.natAdd D.crossings i) = H.rightEvent i := Fin.addCases_right _

theorem Aligned.mixed (H : Aligned D T) (i : Fin D.crossings) (j : Fin T.crossings) :
    (H.leftEvent i).location ≠ (H.rightEvent j).location := by
  change (D.event i).location ≠ (T.event j).location
  intro h
  have ha := (proper_implies (D.event i).proper).1
  rw [h] at ha
  exact H.apart _ _ _ ha (proper_implies (T.event j).proper).1

theorem Aligned.unique (H : Aligned D T) :
    Function.Injective (fun i => (H.event i).location) := by
  intro i j
  change (H.event i).location = (H.event j).location → i = j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rw [H.event_left,H.event_left]
    exact fun h => congrArg (Fin.castAdd _) (D.no_duplicates h)
  · rw [H.event_left,H.event_right]
    exact fun h => (H.mixed _ _ h).elim
  · rw [H.event_right,H.event_left]
    exact fun h => (H.mixed _ _ h.symm).elim
  · rw [H.event_right,H.event_right]
    exact fun h => congrArg (Fin.natAdd _) (T.no_duplicates h)

theorem Aligned.recorded (H : Aligned D T) (e f : ↥(A ∪ B)) (h : e ≠ f)
    (x : Plane) (hp : H.curves.Proper e f x) :
    ∃ i, (H.event i).location = x ∧
      (((H.event i).first=e ∧ (H.event i).second=f) ∨
       ((H.event i).first=f ∧ (H.event i).second=e)) := by
  obtain ⟨he,hf⟩ := proper_implies hp
  change (arc D T e).interiorContains x at he
  change (arc D T f).interiorContains x at hf
  rcases sides e with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides f with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [arc_left,H.arc_right] at he hf
  · obtain ⟨k,hk,hk'⟩ := D.all_recorded _ _ (fun h' => h (congrArg (ileft B) h')) _ ((H.proper_left _ _ _).mp hp)
    refine ⟨Fin.castAdd T.crossings k,?_⟩
    rw [H.event_left]
    refine ⟨hk,?_⟩
    rcases hk' with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨congrArg (ileft B) a,congrArg (ileft B) b⟩
    · exact Or.inr ⟨congrArg (ileft B) a,congrArg (ileft B) b⟩
  · exact (H.apart i j x he hf).elim
  · exact (H.apart j i x hf he).elim
  · obtain ⟨k,hk,hk'⟩ := T.all_recorded _ _ (fun h' => h (congrArg (iright A) h')) _ ((H.proper_right _ _ _).mp hp)
    refine ⟨Fin.natAdd D.crossings k,?_⟩
    rw [H.event_right]
    refine ⟨hk,?_⟩
    rcases hk' with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨congrArg (iright A) a,congrArg (iright A) b⟩
    · exact Or.inr ⟨congrArg (iright A) a,congrArg (iright A) b⟩

def Aligned.join (H : Aligned D T) : Drawing G (A ∪ B) where
  curves := H.curves
  all_meetings_proper := H.meetings
  no_triple := H.triples
  crossings := D.crossings + T.crossings
  event := H.event
  no_duplicates := H.unique
  all_recorded := H.recorded

theorem Aligned.events (H : Aligned D T) :
    H.join.certificate.events = D.certificate.events ++ T.certificate.events := by
  change List.ofFn (fun k : Fin (D.crossings + T.crossings) =>
    ((H.event k).first.val,(H.event k).second.val)) = List.ofFn _ ++ List.ofFn _
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change ((H.event (Fin.castAdd T.crossings i)).first.val,
      (H.event (Fin.castAdd T.crossings i)).second.val)=_
    rw [H.event_left]
    rfl
  · apply congrArg List.ofFn
    funext i
    rw [H.event_right]
    rfl

theorem separated_union [Finite V] (D : Drawing G A) (T : Drawing G B)
    (hAB : Disjoint A B) (hint : ∀ p, uses G A p → ¬ uses G B p) :
    ∃ R : Drawing G (A ∪ B), R.certificate.events=D.certificate.events++T.certificate.events := by
  obtain ⟨a,h0,h1⟩ := D.move_left 0
  obtain ⟨b,h2,h3⟩ := T.move_right 0
  have H : Aligned (D.shiftX a) (T.shiftX b) := by
    refine ⟨hAB,fun p hp hq => (hint p hp hq).elim,?_,?_,?_,?_⟩
    · intro p q h
      have hh := h0 p
      rw [h] at hh
      exact (lt_asymm hh (h2 q)).elim
    · rintro e q ⟨t,_,_,ht⟩
      have hh := h1 e t
      rw [ht] at hh
      exact lt_asymm hh (h2 q)
    · rintro f p ⟨t,_,_,ht⟩
      have hh := h3 f t
      rw [ht] at hh
      exact lt_asymm hh (h0 p)
    · rintro e f _ ⟨t,_,_,rfl⟩ ⟨s,_,_,hs⟩
      have hh := h3 f s
      rw [hs] at hh
      exact lt_asymm hh (h1 e t)
  exact ⟨H.join,H.events.trans (congrArg₂ List.append (D.shiftX_events a) (T.shiftX_events b))⟩

theorem separated_cost [Finite V] (D : Drawing G A) (T : Drawing G B)
    (hAB : Disjoint A B) (hint : ∀ p, uses G A p → ¬ uses G B p) (w : E → ℕ) :
    HasAtMost G (A ∪ B) w (D.certificate.cost w + T.certificate.cost w) := by
  obtain ⟨R,hR⟩ := separated_union D T hAB hint
  exact ⟨R,by simp [WeightedCrossing.Certificate.cost,hR]⟩

#print axioms Aligned.join
#print axioms separated_union
#print axioms separated_cost
end
end Kuratowski.PL.Sew
