
import ConvexRoomPL
import GenericRoom
import Mathlib.Algebra.BigOperators.Fin

/-! A concrete single-room polygonal drawing, with one recorded event for
every alternating pair of active chords and no additional events.
No faces, corridors, or aims outside this room are asserted here. -/
namespace Kuratowski.PL
open ConvexRoom GenericRoom Classical
open scoped BigOperators
noncomputable section

def roomGraph (n : Nat) : Graph (Fin n) (Chord n) := ⟨Subtype.val⟩

def roomArc {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n) : Arc :=
  parabolaArc (p e.val.1) (p e.val.2) (ne_of_lt (hp e.property))

theorem roomArc_point_zero {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n) :
    (roomArc p hp e).point zeroT = parabola (p e.val.1) := affineArc_first _ _ (fun h=>ne_of_lt (hp e.property) (congrArg Prod.fst h))

theorem roomArc_point_one {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n) :
    (roomArc p hp e).point oneT = parabola (p e.val.2) := affineArc_last _ _ (fun h=>ne_of_lt (hp e.property) (congrArg Prod.fst h))

theorem roomArc_piece_unique {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n)
    (i : Fin (roomArc p hp e).pieces) : i=(roomArc p hp e).firstPiece := by
  apply Fin.ext
  have h := i.isLt
  change i.val<1 at h
  change i.val=0
  omega

theorem roomArc_open {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n)
    (i : Fin (roomArc p hp e).pieces) (X : Plane) :
    (roomArc p hp e).onOpenSegment i X ↔ OnChord p e X := by
  rw [roomArc_piece_unique p hp e i]
  exact affineArc_open _ _ (fun h=>ne_of_lt (hp e.property) (congrArg Prod.fst h)) _

theorem roomArc_interior {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n)
    (X : Plane) : (roomArc p hp e).interiorContains X ↔ OnChord p e X := by
  rw [← roomArc_open p hp e (roomArc p hp e).firstPiece X]
  rfl

theorem roomArc_direction {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (e : Chord n)
    (i : Fin (roomArc p hp e).pieces) :
    (roomArc p hp e).direction i = displacement (parabola (p e.val.1)) (parabola (p e.val.2)) := by
  rw [roomArc_piece_unique p hp e i]
  exact affineArc_dir _ _ (fun h=>ne_of_lt (hp e.property) (congrArg Prod.fst h))

variable {n : Nat} (p : Fin n→ℝ) (hp : StrictMono p) (F : Finset (Chord n))

def roomCurves : CurveSystem (roomGraph n) F where
  place := ⟨fun v => parabola (p v),fun _ _ h => hp.injective (congrArg Prod.fst h)⟩
  arc := fun e => roomArc p hp e.val
  begin_at := fun e => roomArc_point_zero p hp e.val
  end_at := fun e => roomArc_point_one p hp e.val
  avoid_vertices := fun e v h => by
    have hc := (roomArc_interior p hp e.val (parabola (p v))).mp h
    have hC := crossing_above (hp e.val.property) hc
    exact (lt_irrefl _) hC

theorem room_proper_iff (e f : F) (X : Plane) :
    (roomCurves p hp F).Proper e f X ↔
      ConvexRoom.ProperAt (parabola (p e.val.val.1)) (parabola (p e.val.val.2))
        (parabola (p f.val.val.1)) (parabola (p f.val.val.2)) X := by
  unfold CurveSystem.Proper
  constructor
  · rintro ⟨i,j,h₁,h₂,hT⟩
    change Fin (roomArc p hp e.val).pieces at i
    change Fin (roomArc p hp f.val).pieces at j
    exact ⟨(roomArc_open p hp e.val i X).mp h₁,(roomArc_open p hp f.val j X).mp h₂,by
      change det ((roomArc p hp e.val).direction i) ((roomArc p hp f.val).direction j)≠0 at hT
      rwa [roomArc_direction,roomArc_direction] at hT⟩
  · rintro ⟨h₁,h₂,hT⟩
    let i := (roomArc p hp e.val).firstPiece
    let j := (roomArc p hp f.val).firstPiece
    exact ⟨i,j,(roomArc_open p hp e.val i X).mpr h₁,(roomArc_open p hp f.val j X).mpr h₂,by
      change det ((roomArc p hp e.val).direction i) ((roomArc p hp f.val).direction j)≠0
      rwa [roomArc_direction,roomArc_direction]⟩

theorem room_all_proper {e f : F} (h : e≠f) {X : Plane}
    (he : ((roomCurves p hp F).arc e).interiorContains X)
    (hf : ((roomCurves p hp F).arc f).interiorContains X) :
    (roomCurves p hp F).Proper e f X :=
  (room_proper_iff p hp F e f X).mpr (ordered_pair_proper_at hp
    (fun h' => h (Subtype.ext h')) ((roomArc_interior p hp e.val X).mp he)
      ((roomArc_interior p hp f.val X).mp hf))

theorem room_curves_no_triple (hN : NoTriple p) {e f g : F}
    (hef : e≠f) (hfg : f≠g) (hge : g≠e) {X : Plane}
    (he : ((roomCurves p hp F).arc e).interiorContains X)
    (hf : ((roomCurves p hp F).arc f).interiorContains X)
    (hg : ((roomCurves p hp F).arc g).interiorContains X) : False :=
  hN e.val f.val g.val (fun h => hef (Subtype.ext h)) (fun h => hfg (Subtype.ext h))
    (fun h => hge (Subtype.ext h)) X ((roomArc_interior p hp e.val X).mp he)
    ((roomArc_interior p hp f.val X).mp hf) ((roomArc_interior p hp g.val X).mp hg)


def chordBefore {n : Nat} (e f : Chord n) : Prop :=
  e.val.1<f.val.1 ∨ e.val.1=f.val.1 ∧ e.val.2<f.val.2

theorem chordBefore_asymm {n : Nat} {e f : Chord n} (h : chordBefore e f) :
    ¬chordBefore f e := by
  intro h'
  rcases h with h | ⟨h₁,h₂⟩ <;> rcases h' with h' | ⟨h₁',h₂'⟩ <;> omega

theorem chordBefore_ne {n : Nat} {e f : Chord n} (h : chordBefore e f) : e≠f :=
  fun hx => chordBefore_asymm h (hx ▸ h)

theorem chordBefore_or {n : Nat} {e f : Chord n} (h : e≠f) :
    chordBefore e f ∨ chordBefore f e := by
  rcases lt_trichotomy e.val.1 f.val.1 with h₁|h₁|h₁
  · exact Or.inl (Or.inl h₁)
  · rcases lt_trichotomy e.val.2 f.val.2 with h₂|h₂|h₂
    · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
    · exact (h (Subtype.ext (Prod.ext h₁ h₂))).elim
    · exact Or.inr (Or.inr ⟨h₁.symm,h₂⟩)
  · exact Or.inr (Or.inl h₁)

def alternatePair {n : Nat} (p : Fin n→ℝ) (e f : Chord n) : Prop :=
  Alternate (p e.val.1) (p e.val.2) (p f.val.1) (p f.val.2)

theorem alternatePair_symm {n : Nat} {p : Fin n→ℝ} {e f : Chord n} :
    alternatePair p e f ↔ alternatePair p f e := Or.comm

def roomPairs (p : Fin n→ℝ) (F : Finset (Chord n)) : Finset (F×F) :=
  Finset.univ.filter (fun z => chordBefore z.1.val z.2.val ∧ alternatePair p z.1.val z.2.val)

theorem roomPairs_spec (z : F×F) :
    z∈roomPairs p F ↔ chordBefore z.1.val z.2.val ∧ alternatePair p z.1.val z.2.val := by
  simp [roomPairs]

def roomPairLocation {n : Nat} (p : Fin n→ℝ) (e f : Chord n) : Plane :=
  crossingPoint (p e.val.1) (p e.val.2) (p f.val.1) (p f.val.2)

include hp in
theorem roomPairLocation_on {e f : Chord n} (hef : e≠f) (h : alternatePair p e f) :
    OnChord p e (roomPairLocation p e f) ∧ OnChord p f (roomPairLocation p e f) := by
  obtain ⟨X,he,hf⟩ := (ordered_pair_meets_iff hp hef).mpr h
  have hne : (p e.val.1,p e.val.2) ≠ (p f.val.1,p f.val.2) := by
    intro h
    exact hef (Subtype.ext (Prod.ext (hp.injective (congrArg Prod.fst h))
       (hp.injective (congrArg Prod.snd h))))
  have hx : X=roomPairLocation p e f :=
    crossing_point_of_open (hp e.property) (hp f.property) hne he hf
  exact ⟨hx ▸ he,hx ▸ hf⟩

def roomCrossing (z : roomPairs p F) : (roomCurves p hp F).Crossing where
  first := z.val.1
  second := z.val.2
  distinct := fun h =>
    chordBefore_ne ((roomPairs_spec p F z.val).mp z.property).1 (congrArg Subtype.val h)
  location := roomPairLocation p z.val.1.val z.val.2.val
  proper := by
    obtain ⟨hB,hA⟩ := (roomPairs_spec p F z.val).mp z.property
    obtain ⟨h₁,h₂⟩ := roomPairLocation_on p hp (chordBefore_ne hB) hA
    exact (room_proper_iff p hp F _ _ _).mpr (ordered_pair_proper_at hp (chordBefore_ne hB) h₁ h₂)

theorem roomCrossing_on (z : roomPairs p F) :
    OnChord p z.val.1.val (roomCrossing p hp F z).location ∧
      OnChord p z.val.2.val (roomCrossing p hp F z).location := by
  have h := (roomPairs_spec p F z.val).mp z.property
  exact roomPairLocation_on p hp (chordBefore_ne h.1) h.2

theorem roomCrossing_location_inj (hN : NoTriple p) :
    Function.Injective (fun z : roomPairs p F => (roomCrossing p hp F z).location) := by
  intro u v h
  let X := (roomCrossing p hp F u).location
  obtain ⟨hu₁,hu₂⟩ := roomCrossing_on p hp F u
  obtain ⟨hv₁,hv₂⟩ := roomCrossing_on p hp F v
  have hb₁ := ((roomPairs_spec p F u.val).mp u.property).1
  have hb₂ := ((roomPairs_spec p F v.val).mp v.property).1
  have forced (k : F) (hk : OnChord p k.val X) :
      k=u.val.1 ∨ k=u.val.2 := by
    by_cases h₁ : k=u.val.1
    · exact Or.inl h₁
    · by_cases h₂ : k=u.val.2
      · exact Or.inr h₂
      · exact (hN u.val.1.val u.val.2.val k.val (chordBefore_ne hb₁)
          (fun h => h₂ (Subtype.ext h.symm)) (fun h => h₁ (Subtype.ext h))
          X hu₁ hu₂ hk).elim
  change X=(roomCrossing p hp F v).location at h
  have e₁ := forced v.val.1 (h.symm ▸ hv₁)
  have e₂ := forced v.val.2 (h.symm ▸ hv₂)
  rcases e₁ with e₁|e₁ <;> rcases e₂ with e₂|e₂
  · exact (chordBefore_ne hb₂ (congrArg Subtype.val (e₁.trans e₂.symm))).elim
  · exact Subtype.ext (Prod.ext e₁.symm e₂.symm)
  · rw [e₁,e₂] at hb₂
    exact (chordBefore_asymm hb₁ hb₂).elim
  · exact (chordBefore_ne hb₂ (congrArg Subtype.val (e₁.trans e₂.symm))).elim

def roomPairIndex (i : Fin (roomPairs p F).card) : ↥(roomPairs p F) :=
  (Finset.equivFin (roomPairs p F)).symm i

theorem roomRecord_for {e f : F} {X : Plane}
    (hb : chordBefore e.val f.val) (he : OnChord p e.val X) (hf : OnChord p f.val X) :
    ∃ i : Fin (roomPairs p F).card,
      let c := roomCrossing p hp F (roomPairIndex p F i)
      c.location=X ∧ c.first=e ∧ c.second=f := by
  have heq : e.val≠f.val := chordBefore_ne hb
  have hAlt := (ordered_pair_meets_iff hp heq).mp ⟨X,he,hf⟩
  let z : ↥(roomPairs p F) := ⟨(e,f),(roomPairs_spec p F _).mpr ⟨hb,hAlt⟩⟩
  let i := (Finset.equivFin (roomPairs p F)) z
  have hi : roomPairIndex p F i=z := Equiv.symm_apply_apply _ _
  refine ⟨i,?_⟩
  dsimp only
  rw [hi]
  obtain ⟨h₁,h₂⟩ := roomCrossing_on p hp F z
  exact ⟨ordered_pair_meeting_unique hp heq h₁ h₂ he hf,rfl,rfl⟩

/-- All of a room's chosen chords, their intersections and the event
ledger are actual PL objects, not a graph with assumed drawing. -/
def roomDrawing (hN : NoTriple p) : Drawing (roomGraph n) F where
  curves := roomCurves p hp F
  all_meetings_proper := fun e f h _ he hf => room_all_proper p hp F h he hf
  no_triple := fun e f g h₁ h₂ h₃ _ he hf hg =>
    room_curves_no_triple p hp F hN h₁ h₂ h₃ he hf hg
  crossings := (roomPairs p F).card
  event := fun i => roomCrossing p hp F (roomPairIndex p F i)
  no_duplicates := fun _ _ h => (Finset.equivFin (roomPairs p F)).symm.injective
    (roomCrossing_location_inj p hp F hN h)
  all_recorded := by
    intro e f hef X hX
    obtain ⟨he,hf,_⟩ := (room_proper_iff p hp F e f X).mp hX
    have H : e.val≠f.val := fun h=>hef (Subtype.ext h)
    rcases chordBefore_or H with h|h
    · obtain ⟨i,hi,hie,hif⟩ := roomRecord_for p hp F h he hf
      exact ⟨i,hi,Or.inl ⟨hie,hif⟩⟩
    · obtain ⟨i,hi,hif,hie⟩ := roomRecord_for p hp F h hf he
      exact ⟨i,hi,Or.inr ⟨hif,hie⟩⟩

theorem roomDrawing_count (hN : NoTriple p) :
    (roomDrawing p hp F hN).crossings=(roomPairs p F).card := rfl

theorem roomDrawing_cost (hN : NoTriple p) (w : Chord n→ℕ) :
    (roomDrawing p hp F hN).certificate.cost w =
      ∑ z ∈ roomPairs p F, w z.1.val * w z.2.val := by
  rw [WeightedCrossing.Certificate.cost,Drawing.certificate,List.map_ofFn,List.sum_ofFn]
  change (∑ i, w (roomPairIndex p F i).val.1.val * w (roomPairIndex p F i).val.2.val) = _
  calc
    _ = ∑ z : ↥(roomPairs p F), w z.val.1.val * w z.val.2.val :=
      Equiv.sum_comp (Finset.equivFin (roomPairs p F)).symm _
    _ = _ := (Finset.sum_subtype (roomPairs p F) (p:=fun z : F×F=>z∈roomPairs p F)
      (fun _=>Iff.rfl) (fun z : F×F => w z.1.val*w z.2.val)).symm

/-- For any finite family of active index-pairs and any prescribed slot
windows, choose an actual single-room drawing. Its crossing ledger
has exactly the alternating pairs. -/
def orderedRoomDrawing (lower upper : Fin n→ℝ)
    (hNonempty : ∀ i, lower i<upper i)
    (hOrder : ∀ i j, i<j → upper i≤lower j)
    (active : Finset (Chord n)) : Drawing (roomGraph n) active :=
  let p := placeRoom n lower upper
  let h := placeRoom_correct n lower upper hNonempty hOrder
  roomDrawing p h.2.1 active h.2.2

end
end Kuratowski.PL
