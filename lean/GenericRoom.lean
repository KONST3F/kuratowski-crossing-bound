
import ConvexRoom
import Mathlib.Order.Fin.Basic

/-! A constructive room-placement step over any linearly ordered field:
moving a parabola endpoint avoids all previously formed interior
crossings by excluding finitely many scalar values. -/
namespace Kuratowski.GenericRoom

open ConvexRoom
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def middle (a b : R) : R := (a+b)/2

def avoidList (a b : R) (bad : List R) : R :=
  match bad with
  | [] => middle a b
  | k::ks =>
      let m := middle a b
      if k≤m then avoidList m b ks else avoidList a m ks

theorem middle_inside {a b : R} (h : a<b) : a<middle a b ∧ middle a b<b := by
  unfold middle
  constructor <;> linarith

theorem avoidList_correct {a b : R} (h : a<b) (bad : List R) :
    a < avoidList a b bad ∧ avoidList a b bad < b ∧ avoidList a b bad ∉ bad := by
  induction bad generalizing a b with
  | nil =>
    exact ⟨(middle_inside h).1,(middle_inside h).2,List.not_mem_nil⟩
  | cons k ks ih =>
    rw [avoidList]
    by_cases hk : k≤middle a b
    · simp only [ite_eq_left hk]
      obtain ⟨h₁,h₂,hn⟩ := ih (middle_inside h).2
      refine ⟨(middle_inside h).1.trans h₁,h₂,?_⟩
      intro hx
      rcases List.mem_cons.mp hx with hx|hx
      · exact (not_lt_of_ge hk) (hx ▸ h₁)
      · exact hn hx
    · simp only [ite_eq_right hk]
      obtain ⟨h₁,h₂,hn⟩ := ih (middle_inside h).1
      refine ⟨h₁,h₂.trans (middle_inside h).2,?_⟩
      intro hx
      rcases List.mem_cons.mp hx with hx|hx
      · exact hk (hx ▸ h₂.le)
      · exact hn hx

def forbiddenParameter (X : Point R) (b : R) : R :=
  (X.2-b*X.1)/(X.1-b)

theorem chord_forces_forbidden {X : Point R} (hX : X.1*X.1<X.2)
    {t b : R} (ht : X.2=chordHeight b t X.1) :
    t=forbiddenParameter X b := by
  have hn : X.1-b≠0 := by
    intro hn
    have he := sub_eq_zero.mp hn
    rw [he] at hX ht
    unfold chordHeight at ht
    nlinarith only [hX,ht]
  unfold forbiddenParameter
  apply (eq_div_iff hn).mpr
  unfold chordHeight at ht
  nlinarith only [ht]

def forbiddenList (requirements : List (Point R × R)) : List R :=
  requirements.map (fun (X,b) => forbiddenParameter X b)

theorem fresh_parameter_not_concurrent {a b : R} (hab : a<b)
    (requirements : List (Point R × R))
    (h : ∀ k∈requirements, k.1.1*k.1.1<k.1.2) :
    let t := avoidList a b (forbiddenList requirements)
    a<t ∧ t<b ∧ ∀ k∈requirements, k.1.2≠chordHeight k.2 t k.1.1 := by
  dsimp only
  obtain ⟨h₁,h₂,hn⟩ := avoidList_correct hab (forbiddenList requirements)
  refine ⟨h₁,h₂,?_⟩
  intro k hk he
  exact hn ((chord_forces_forbidden (h k hk) he).symm ▸
    List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem crossing_above {a b : R} (hab : a<b) {X : Point R}
    (h : OpenSegment (parabola a) (parabola b) X) : X.1*X.1<X.2 := by
  obtain ⟨hx,hy,hz⟩ := (openSegment_parabola_iff hab X).mp h
  rw [hz]
  exact strictly_above_parabola hx hy

/-- Distinct endpoint pairs give distinct parabola secants. Two old
chords that meet therefore determine the indicated explicit point. -/
theorem crossing_point_of_open {a b c d : R} (hab : a<b) (hcd : c<d)
    (hneq : (a,b)≠(c,d)) {X : Point R}
    (h₁ : OpenSegment (parabola a) (parabola b) X)
    (h₂ : OpenSegment (parabola c) (parabola d) X) :
    X=crossingPoint a b c d := by
  have hL := (openSegment_parabola_iff hab X).mp h₁ |>.2.2
  have hR := (openSegment_parabola_iff hcd X).mp h₂ |>.2.2
  have hz : c+d-a-b≠0 := by
    intro h0
    have hs : c+d=a+b := by linarith only [h0]
    have hprod : c*d=a*b := by
      unfold chordHeight at hL hR
      rw [hs] at hR
      linarith only [hL,hR]
    have hm : (a-c)*(a-d)=0 := calc
      _ = a*a-(c+d)*a+c*d := by ring
      _ = a*a-(a+b)*a+a*b := by rw [hs,hprod]
      _ = 0 := by ring
    rcases mul_eq_zero.mp hm with hm|hm
    · have ha := sub_eq_zero.mp hm
      have hb : b=d := by linarith only [hs,ha]
      exact hneq (Prod.ext ha hb)
    · have ha := sub_eq_zero.mp hm
      have hb : b=c := by linarith only [hs,ha]
      exact (not_lt_of_ge (ha.symm ▸ hb.symm ▸ hcd.le)) hab
  have hx : X.1=crossingX a b c d := by
    unfold crossingX
    apply (eq_div_iff hz).mpr
    unfold chordHeight at hL hR
    nlinarith only [hL,hR]
  exact Prod.ext hx (hL.trans (congrArg (chordHeight a b) hx))

/-- Chords with a common upper slot and different lower slots cannot meet
at either open segment. This includes the case of two newly added chords. -/
theorem shared_right_disjoint {a b c : R} (hab : a<b) (hcb : c<b) (hne : a≠c)
    {X : Point R} (h₁ : OpenSegment (parabola a) (parabola b) X)
    (h₂ : OpenSegment (parabola c) (parabola b) X) : False := by
  obtain ⟨_,hb,hL⟩ := (openSegment_parabola_iff hab X).mp h₁
  have hR := (openSegment_parabola_iff hcb X).mp h₂ |>.2.2
  unfold chordHeight at hL hR
  have h0 : (a-c)*(X.1-b)=0 := by nlinarith only [hL,hR]
  exact (sub_ne_zero.mpr hne (mul_eq_zero.mp h0 |>.resolve_right (ne_of_lt (sub_neg.mpr hb))))


abbrev Chord (n : Nat) := {e : Fin n × Fin n // e.1<e.2}

def OnChord {n : Nat} (p : Fin n→R) (e : Chord n) (X : Point R) : Prop :=
  OpenSegment (parabola (p e.val.1)) (parabola (p e.val.2)) X

def NoTriple {n : Nat} (p : Fin n→R) : Prop :=
  ∀ e f g : Chord n, e≠f → f≠g → g≠e → ∀ X : Point R,
    OnChord p e X → OnChord p f X → OnChord p g X → False

def allChords (n : Nat) : List (Chord n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
    if h : i<j then some ⟨(i,j),h⟩ else none

theorem mem_allChords {n : Nat} (e : Chord n) : e∈allChords n := by
  refine List.mem_flatMap.mpr ⟨e.val.1,by simp,List.mem_filterMap.mpr ⟨e.val.2,by simp,?_⟩⟩
  simp only [dite_eq_left e.property]

def candidatePoints {n : Nat} (p : Fin n→R) : List (Point R) :=
  (allChords n).flatMap fun e => (allChords n).map fun f =>
      crossingPoint (p e.val.1) (p e.val.2) (p f.val.1) (p f.val.2)

def innerCandidates {n : Nat} (p : Fin n→R) : List (Point R) :=
  (candidatePoints p).filter (fun X => decide (X.1*X.1<X.2))

def requirements {n : Nat} (p : Fin n→R) : List (Point R×R) :=
  (innerCandidates p).flatMap fun X => (List.finRange n).map fun i => (X,p i)

omit [IsStrictOrderedRing R] in
theorem requirements_above {n : Nat} (p : Fin n→R) (k : Point R×R) (h : k∈requirements p) :
    k.1.1*k.1.1<k.1.2 := by
  obtain ⟨X,hX,hk⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  exact of_decide_eq_true (List.mem_filter.mp hX).2

theorem old_intersection_requirement {n : Nat} {p : Fin n→R} (hp : StrictMono p)
    {e f : Chord n} (hef : e≠f) {X : Point R} (he : OnChord p e X) (hf : OnChord p f X)
    (i : Fin n) : (X,p i)∈requirements p := by
  have hne : (p e.val.1,p e.val.2) ≠ (p f.val.1,p f.val.2) := by
    intro h
    exact hef (Subtype.ext (Prod.ext (hp.injective (congrArg Prod.fst h))
       (hp.injective (congrArg Prod.snd h))))
  have hx := crossing_point_of_open (hp e.property) (hp f.property) hne he hf
  have hXabove := crossing_above (hp e.property) he
  refine List.mem_flatMap.mpr ⟨X,List.mem_filter.mpr ⟨?_,decide_eq_true hXabove⟩,
    List.mem_map.mpr ⟨i,by simp,rfl⟩⟩
  rw [hx]
  exact List.mem_flatMap.mpr ⟨e,mem_allChords e,List.mem_map.mpr ⟨f,mem_allChords f,rfl⟩⟩

def extend {n : Nat} (p : Fin n→R) (t : R) : Fin (n+1)→R := Fin.lastCases t p

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem extend_oldSlot {n : Nat} (p : Fin n→R) (t : R) (i : Fin n) :
    extend p t i.castSucc=p i := by simp [extend]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem extend_newSlot {n : Nat} (p : Fin n→R) (t : R) :
    extend p t (Fin.last n)=t := by simp [extend]

def lowerIndex {n : Nat} (e : Chord (n+1)) : Fin n :=
  ⟨e.val.1.val,by have he:=e.property; have hr:=e.val.2.isLt; change e.val.1.val<e.val.2.val at he; omega⟩

def earlierChord {n : Nat} (e : Chord (n+1)) (h : e.val.2≠Fin.last n) : Chord n :=
  let j : Fin n := ⟨e.val.2.val,by
    have hr:= e.val.2.isLt
    have hn : e.val.2.val≠n := fun k=>h (Fin.ext k)
    omega⟩
  ⟨(lowerIndex e,j),e.property⟩

theorem earlierChord_ne {n : Nat} {e f : Chord (n+1)}
    (he : e.val.2≠Fin.last n) (hf : f.val.2≠Fin.last n) (h : e≠f) :
    earlierChord e he≠earlierChord f hf := by
  intro k
  apply h
  exact Subtype.ext (Prod.ext
    (Fin.ext (congrArg (fun z : Chord n => z.val.1.val) k))
    (Fin.ext (congrArg (fun z : Chord n => z.val.2.val) k)))

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem extend_left_parameter {n : Nat} (p : Fin n→R) (t : R) (e : Chord (n+1)) :
    extend p t e.val.1=p (lowerIndex e) := by
  calc
    _ = extend p t (lowerIndex e).castSucc := congrArg (extend p t) (Fin.ext rfl)
    _ = _ := extend_oldSlot p t (lowerIndex e)

omit [IsStrictOrderedRing R] in
theorem extend_old_chord {n : Nat} (p : Fin n→R) (t : R) (e : Chord (n+1))
    (h : e.val.2≠Fin.last n) (X : Point R) :
    OnChord (extend p t) e X ↔ OnChord p (earlierChord e h) X := by
  have hr : extend p t e.val.2=p (earlierChord e h).val.2 := by
    calc
      _ = extend p t (earlierChord e h).val.2.castSucc := congrArg (extend p t) (Fin.ext rfl)
      _ = _ := extend_oldSlot p t (earlierChord e h).val.2
  simp only [OnChord,extend_left_parameter,hr]
  rfl

omit [IsStrictOrderedRing R] in
theorem extend_new_chord {n : Nat} (p : Fin n→R) (t : R) (e : Chord (n+1))
    (h : e.val.2=Fin.last n) (X : Point R) :
    OnChord (extend p t) e X ↔ OpenSegment (parabola (p (lowerIndex e))) (parabola t) X := by
  simp only [OnChord,extend_left_parameter,h,extend_newSlot]

theorem exclude_two_new {n : Nat} {p : Fin n→R} (hp : StrictMono p) {t : R}
    (ht : ∀ i, p i<t) {e f : Chord (n+1)} (he : e.val.2=Fin.last n) (hf : f.val.2=Fin.last n)
    (hef : e≠f) {X : Point R} (hx : OnChord (extend p t) e X) (hy : OnChord (extend p t) f X) :
    False := by
  have hne : p (lowerIndex e)≠p (lowerIndex f) := by
    intro h
    exact hef (Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x : Fin n => x.val) (hp.injective h))) (he.trans hf.symm)))
  exact shared_right_disjoint (ht _) (ht _) hne
    ((extend_new_chord p t e he X).mp hx) ((extend_new_chord p t f hf X).mp hy)

theorem exclude_one_new {n : Nat} {p : Fin n→R} (hp : StrictMono p) {t : R}
    (ht : ∀ i, p i<t)
    (hs : ∀ k∈requirements p, k.1.2≠chordHeight k.2 t k.1.1)
    {e f g : Chord (n+1)} (he : e.val.2=Fin.last n) (hf : f.val.2≠Fin.last n)
    (hg : g.val.2≠Fin.last n) (hfg : f≠g) {X : Point R}
    (heX : OnChord (extend p t) e X) (hfX : OnChord (extend p t) f X)
    (hgX : OnChord (extend p t) g X) : False := by
  have hfOld := (extend_old_chord p t f hf X).mp hfX
  have hgOld := (extend_old_chord p t g hg X).mp hgX
  have hr := old_intersection_requirement hp (earlierChord_ne hf hg hfg) hfOld hgOld (lowerIndex e)
  have heNew := (extend_new_chord p t e he X).mp heX
  exact hs _ hr ((openSegment_parabola_iff (ht _) _).mp heNew).2.2

theorem extend_noTriple {n : Nat} {p : Fin n→R} (hp : StrictMono p) {t : R}
    (ht : ∀ i, p i<t)
    (hs : ∀ k∈requirements p, k.1.2≠chordHeight k.2 t k.1.1)
    (hOld : NoTriple p) : NoTriple (extend p t) := by
  intro e f g hef hfg hge X hx hy hz
  by_cases he : e.val.2=Fin.last n <;> by_cases hf : f.val.2=Fin.last n <;>
      by_cases hg : g.val.2=Fin.last n
  · exact exclude_two_new hp ht he hf hef hx hy
  · exact exclude_two_new hp ht he hf hef hx hy
  · exact exclude_two_new hp ht he hg hge.symm hx hz
  · exact exclude_one_new hp ht hs he hf hg hfg hx hy hz
  · exact exclude_two_new hp ht hf hg hfg hy hz
  · exact exclude_one_new hp ht hs hf he hg hge.symm hy hx hz
  · exact exclude_one_new hp ht hs hg he hf hef hz hx hy
  · exact hOld _ _ _ (earlierChord_ne he hf hef) (earlierChord_ne hf hg hfg)
      (earlierChord_ne hg he hge) X
      ((extend_old_chord p t e he X).mp hx)
      ((extend_old_chord p t f hf X).mp hy)
      ((extend_old_chord p t g hg X).mp hz)


/-- Select all ordered endpoints within their prescribed disjoint
nonempty open windows. The construction uses only field operations and
finite order comparisons. -/
def placeRoom : (n : Nat) → (Fin n→R) → (Fin n→R) → Fin n→R
  | 0, _, _ => Fin.elim0
  | n+1, lower, upper =>
      let p := placeRoom n (fun i => lower i.castSucc) (fun i => upper i.castSucc)
      let t := avoidList (lower (Fin.last n)) (upper (Fin.last n)) (forbiddenList (requirements p))
      extend p t

def Fits {n : Nat} (lower upper p : Fin n→R) : Prop :=
  ∀ i, lower i<p i ∧ p i<upper i

theorem placeRoom_correct (n : Nat) (lower upper : Fin n→R)
    (hNonempty : ∀ i, lower i<upper i)
    (hOrder : ∀ i j, i<j → upper i≤lower j) :
    Fits lower upper (placeRoom n lower upper) ∧ StrictMono (placeRoom n lower upper) ∧
      NoTriple (placeRoom n lower upper) := by
  induction n with
  | zero =>
    refine ⟨fun i=>Fin.elim0 i,fun {i}=>Fin.elim0 i,?_⟩
    exact fun e=>Fin.elim0 e.val.1
  | succ n ih =>
    let p := placeRoom n (fun i=>lower i.castSucc) (fun i=>upper i.castSucc)
    let t := avoidList (lower (Fin.last n)) (upper (Fin.last n)) (forbiddenList (requirements p))
    have hNonOld (i : Fin n) : lower i.castSucc<upper i.castSucc := hNonempty i.castSucc
    have hOrdOld (i j : Fin n) (h : i<j) : upper i.castSucc≤lower j.castSucc :=
      hOrder _ _ h
    obtain ⟨hl,hm,hn⟩ := ih (fun i=>lower i.castSucc) (fun i=>upper i.castSucc) hNonOld hOrdOld
    obtain ⟨htl,htu,hts⟩ := fresh_parameter_not_concurrent (hNonempty (Fin.last n))
      (requirements p) (requirements_above p)
    have ht (i : Fin n) : p i<t :=
      ((hl i).2.trans_le (hOrder i.castSucc (Fin.last n) (by exact i.isLt))).trans htl
    change Fits lower upper (extend p t) ∧ StrictMono (extend p t) ∧ NoTriple (extend p t)
    have hfit : Fits lower upper (extend p t) := by
      intro i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [extend_newSlot] using And.intro htl htu
      · simpa only [extend_oldSlot] using hl j
    refine ⟨hfit,?_,extend_noTriple hm ht hts hn⟩
    exact fun {i j} hij => (((hfit i).2).trans_le (hOrder i j hij)).trans (hfit j).1

/-- Standalone reuse: every finite ordered room has positions avoiding
triple *interior* intersections among all its straight parabola chords. -/
theorem exists_triple_free_room (n : Nat) (lower upper : Fin n→R)
    (hNonempty : ∀ i, lower i<upper i)
    (hOrder : ∀ i j, i<j → upper i≤lower j) :
    ∃ p, Fits lower upper p ∧ StrictMono p ∧ NoTriple p :=
  ⟨placeRoom n lower upper,placeRoom_correct n lower upper hNonempty hOrder⟩


theorem shared_left_disjoint {a b d : R} (hab : a<b) (had : a<d) (hne : b≠d)
    {X : Point R} (h₁ : OpenSegment (parabola a) (parabola b) X)
    (h₂ : OpenSegment (parabola a) (parabola d) X) : False := by
  obtain ⟨ha,_,hL⟩ := (openSegment_parabola_iff hab X).mp h₁
  have hR := (openSegment_parabola_iff had X).mp h₂ |>.2.2
  unfold chordHeight at hL hR
  have h0 : (b-d)*(X.1-a)=0 := by nlinarith only [hL,hR]
  exact (sub_ne_zero.mpr hne (mul_eq_zero.mp h0 |>.resolve_right (ne_of_gt (sub_pos.mpr ha))))

theorem meeting_slots_distinct {n : Nat} {p : Fin n→R} (hp : StrictMono p)
    {e f : Chord n} (hef : e≠f) {X : Point R} (he : OnChord p e X) (hf : OnChord p f X) :
    p e.val.1≠p f.val.1 ∧ p e.val.2≠p f.val.2 := by
  have hne (h₁ : p e.val.1=p f.val.1) (h₂ : p e.val.2=p f.val.2) : False :=
    hef (Subtype.ext (Prod.ext (hp.injective h₁) (hp.injective h₂)))
  change OpenSegment (parabola (p f.val.1)) (parabola (p f.val.2)) X at hf
  constructor
  · intro h₁
    have hh := hp f.property
    rw [← h₁] at hf hh
    exact shared_left_disjoint (hp e.property) hh (hne h₁) he hf
  · intro h₂
    have hh := hp f.property
    rw [← h₂] at hf hh
    exact shared_right_disjoint (hp e.property) hh (fun h₁ => hne h₁ h₂) he hf

theorem ordered_pair_proper_at {n : Nat} {p : Fin n→R} (hp : StrictMono p)
    {e f : Chord n} (hef : e≠f) {X : Point R} (he : OnChord p e X) (hf : OnChord p f X) :
    ProperAt (parabola (p e.val.1)) (parabola (p e.val.2))
      (parabola (p f.val.1)) (parabola (p f.val.2)) X := by
  obtain ⟨hl,hr⟩ := meeting_slots_distinct hp hef he hf
  have h := parabola_openSegments_only_alternate (hp e.property) (hp f.property) hl hr he hf
  refine ⟨he,hf,?_⟩
  rw [direction_det]
  have hs : p f.val.1 + p f.val.2 - p e.val.1 - p e.val.2 ≠ 0 := by
    rcases h with ⟨h₁,_,h₂⟩|⟨h₁,_,h₂⟩
    · exact ne_of_gt (by linarith only [h₁,h₂])
    · exact ne_of_lt (by linarith only [h₁,h₂])
  exact mul_ne_zero (mul_ne_zero (ne_of_gt (sub_pos.mpr (hp e.property)))
    (ne_of_gt (sub_pos.mpr (hp f.property)))) hs

theorem ordered_pair_meets_iff {n : Nat} {p : Fin n→R} (hp : StrictMono p)
    {e f : Chord n} (hef : e≠f) :
    (∃ X, OnChord p e X ∧ OnChord p f X) ↔
      Alternate (p e.val.1) (p e.val.2) (p f.val.1) (p f.val.2) := by
  constructor
  · rintro ⟨X,he,hf⟩
    obtain ⟨hl,hr⟩ := meeting_slots_distinct hp hef he hf
    exact parabola_openSegments_only_alternate (hp e.property) (hp f.property) hl hr he hf
  · intro h
    have hl : p e.val.1≠p f.val.1 := by
      rcases h with ⟨ha,_,_⟩|⟨ha,_,_⟩
      · exact ne_of_lt ha
      · exact ne_of_gt ha
    have hr : p e.val.2≠p f.val.2 := by
      rcases h with ⟨_,_,hb⟩|⟨_,_,hb⟩
      · exact ne_of_lt hb
      · exact ne_of_gt hb
    obtain ⟨X,hX⟩ := (parabola_proper_cross_iff (hp e.property) (hp f.property) hl hr).mpr h
    exact ⟨X,hX.1,hX.2.1⟩

theorem ordered_pair_meeting_unique {n : Nat} {p : Fin n→R} (hp : StrictMono p)
    {e f : Chord n} (hef : e≠f) {X Y : Point R}
    (hXe : OnChord p e X) (hXf : OnChord p f X) (hYe : OnChord p e Y) (hYf : OnChord p f Y) :
    X=Y := unique_parabola_crossing (hp e.property) (hp f.property)
  (ordered_pair_proper_at hp hef hXe hXf) (ordered_pair_proper_at hp hef hYe hYf)

end Kuratowski.GenericRoom
