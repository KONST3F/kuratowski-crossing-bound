import Kuratowski.ArcChain
import Kuratowski.ArcFlip

/-! Recover an actual drawing from finitely many oriented polygonal
fragments, with exact recorded pairwise transverse crossing points.
Route conditions are on symbolic endpoint and fragment labels. -/
namespace Kuratowski.PL.FragmentRecovery
open Classical
noncomputable section

variable {L A : Type*} {m : ℕ}

structure Pieces (L A : Type*) (m : ℕ) where
  label : L ↪ Plane
  arc : A→Arc
  begin : A→L
  finish : A→L
  geometry_begin : ∀ a, (arc a).point zeroT=label (begin a)
  geometry_finish : ∀ a, (arc a).point oneT=label (finish a)
  injective : ∀ a, Function.Injective (arc a).point
  avoids_labels : ∀ a l, ¬ (arc a).interiorContains (label l)
  left : Fin m→A
  right : Fin m→A
  point : Fin m→Plane
  points_inj : Function.Injective point
  event_proper : ∀ k, (arc (left k)).ProperBetween (arc (right k)) (point k)
  only_crossings : ∀ a b, a≠b → ∀ X, (arc a).interiorContains X → (arc b).interiorContains X →
    ∃ k, X=point k ∧ ((left k=a ∧ right k=b) ∨ (left k=b ∧ right k=a))

namespace Pieces
variable (P : Pieces L A m)

abbrev Atom := A×Bool

def start (p : Atom (A:=A)) : L := if p.2 then P.finish p.1 else P.begin p.1
def stop (p : Atom (A:=A)) : L := if p.2 then P.begin p.1 else P.finish p.1
def oriented (p : Atom (A:=A)) : Arc := if p.2 then (P.arc p.1).flipped else P.arc p.1

theorem oriented_start (p : Atom (A:=A)) : (P.oriented p).point zeroT=P.label (P.start p) := by
  rcases p with ⟨p,(_|_)⟩ <;> simp [oriented,start,P.geometry_begin,P.geometry_finish]
theorem oriented_stop (p : Atom (A:=A)) : (P.oriented p).point oneT=P.label (P.stop p) := by
  rcases p with ⟨p,(_|_)⟩ <;> simp [oriented,stop,P.geometry_begin,P.geometry_finish]

theorem oriented_injective (p : Atom (A:=A)) : Function.Injective (P.oriented p).point := by
  rcases p with ⟨p,(_|_)⟩
  · exact P.injective p
  · exact (P.injective p).comp Arc.flipTime_inj

theorem oriented_interior (p : Atom (A:=A)) (X : Plane) :
    (P.oriented p).interiorContains X ↔ (P.arc p.1).interiorContains X := by
  rcases p with ⟨p,(_|_)⟩
  · rfl
  · exact Arc.flipped_interior _ _

theorem oriented_avoids (p : Atom (A:=A)) (l : L) :
    ¬ (P.oriented p).interiorContains (P.label l) :=
  fun h => P.avoids_labels _ _ ((P.oriented_interior p _).mp h)

theorem oriented_proper (p q : Atom (A:=A)) (X : Plane) :
    (P.oriented p).ProperBetween (P.oriented q) X ↔ (P.arc p.1).ProperBetween (P.arc q.1) X := by
  have H (p : Atom (A:=A)) (B : Arc) :
      (P.oriented p).ProperBetween B X ↔ (P.arc p.1).ProperBetween B X := by
    rcases p with ⟨p,(_|_)⟩
    · rfl
    · exact Arc.flipped_proper _ _ _
  rw [H]
  exact (Arc.properBetween_swap _ _ _).trans ((H q _).trans (Arc.properBetween_swap _ _ _))

theorem sample_classify (p : Atom (A:=A)) (t : UnitInterval) :
    (t=zeroT ∧ (P.oriented p).point t=P.label (P.start p)) ∨
    (t=oneT ∧ (P.oriented p).point t=P.label (P.stop p)) ∨
    (P.oriented p).interiorContains ((P.oriented p).point t) := by
  by_cases h0 : t=zeroT
  · exact Or.inl ⟨h0,h0.symm ▸ P.oriented_start p⟩
  by_cases h1 : t=oneT
  · exact Or.inr (Or.inl ⟨h1,h1.symm ▸ P.oriented_stop p⟩)
  · exact Or.inr (Or.inr ⟨t,show (0:ℝ)<t.val from lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm)),
      show t.val<(1:ℝ) from lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h)),rfl⟩)

def Touch (p q : Atom (A:=A)) (s t : UnitInterval) : Prop :=
  (s=zeroT ∧ t=zeroT ∧ P.start p=P.start q) ∨
  (s=zeroT ∧ t=oneT ∧ P.start p=P.stop q) ∨
  (s=oneT ∧ t=zeroT ∧ P.stop p=P.start q) ∨
  (s=oneT ∧ t=oneT ∧ P.stop p=P.stop q)

theorem only_touch_same_owner {O : Type*} (owner : A→O) (owns_cross : ∀ k, owner (P.left k)≠owner (P.right k))
    {p q : Atom (A:=A)} (hneq : p.1≠q.1) (howner : owner p.1=owner q.1)
    {s t : UnitInterval} (h : (P.oriented p).point s=(P.oriented q).point t) : P.Touch p q s t := by
  rcases P.sample_classify p s with (⟨hs,hp⟩|⟨hs,hp⟩|hp) <;>
    rcases P.sample_classify q t with (⟨ht,hq⟩|⟨ht,hq⟩|hq)
  · exact Or.inl ⟨hs,ht,P.label.injective (hp.symm.trans (h.trans hq))⟩
  · exact Or.inr (Or.inl ⟨hs,ht,P.label.injective (hp.symm.trans (h.trans hq))⟩)
  · exact (P.oriented_avoids q _ ((h.symm.trans hp) ▸ hq)).elim
  · exact Or.inr (Or.inr (Or.inl ⟨hs,ht,P.label.injective (hp.symm.trans (h.trans hq))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs,ht,P.label.injective (hp.symm.trans (h.trans hq))⟩))
  · exact (P.oriented_avoids q _ ((h.symm.trans hp) ▸ hq)).elim
  · exact (P.oriented_avoids p _ ((h.trans hq) ▸ hp)).elim
  · exact (P.oriented_avoids p _ ((h.trans hq) ▸ hp)).elim
  · obtain ⟨k,_,⟨hE,hF⟩|⟨hE,hF⟩⟩ := P.only_crossings _ _ hneq _
      ((P.oriented_interior p _).mp hp) ((P.oriented_interior q _).mp (h.symm ▸ hq))
    · exact (owns_cross k ((congrArg owner hE).trans (howner.trans (congrArg owner hF).symm))).elim
    · exact (owns_cross k ((congrArg owner hE).trans (howner.symm.trans (congrArg owner hF).symm))).elim

def beginWord : List (Atom (A:=A)) → Option L
  | [] => none
  | p::_ => some (P.start p)

def finishWord : List (Atom (A:=A)) → Option L
  | [] => none
  | [p] => some (P.stop p)
  | _::q::xs => finishWord (q::xs)

def junctionLabels : List (Atom (A:=A)) → List L
  | [] => []
  | [_] => []
  | p::q::xs => P.stop p :: junctionLabels (q::xs)

theorem firstWord_geometry (xs : List (Atom (A:=A))) :
    Arc.firstPoint (xs.map P.oriented) = (P.beginWord xs).map P.label := by
  cases xs
  · rfl
  · simp [Arc.firstPoint,beginWord,P.oriented_start]

theorem lastWord_geometry (xs : List (Atom (A:=A))) :
    Arc.lastPoint (xs.map P.oriented) = (P.finishWord xs).map P.label := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => simp [Arc.lastPoint,finishWord,P.oriented_stop]
    | cons q r => exact ih

theorem junctions_geometry (xs : List (Atom (A:=A))) :
    Arc.junctions (xs.map P.oriented) = (P.junctionLabels xs).map P.label := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q r =>
      change (P.oriented p).point oneT::Arc.junctions ((q::r).map P.oriented) =
          P.label (P.stop p)::(P.junctionLabels (q::r)).map P.label
      rw [P.oriented_stop,ih]

/-- Word validity is entirely combinatorial: adjacent port labels are
equal exactly at the join; all other label/contact possibilities and
repeated fragment IDs are excluded. -/
inductive Word : List (Atom (A:=A))→Prop where
  | one (p : Atom (A:=A)) : Word [p]
  | cons (p q : Atom (A:=A)) {xs : List (Atom (A:=A))} (tail : Word (q::xs))
      (join : P.stop p=P.start q)
      (no_start_start : P.start p≠P.start q)
      (no_start_stop : P.start p≠P.stop q)
      (no_stop_stop : P.stop p≠P.stop q)
      (fresh : ∀ a∈q::xs, p.1≠a.1)
      (far : ∀ a∈xs, P.start p≠P.start a ∧ P.start p≠P.stop a ∧ P.stop p≠P.start a ∧ P.stop p≠P.stop a) :
      Word (p::q::xs)

theorem Word.linked {O : Type*} (owner : A→O) (owns_cross : ∀ k, owner (P.left k)≠owner (P.right k))
    {xs : List (Atom (A:=A))} (W : P.Word xs) (o : O) (ho : ∀ p∈xs, owner p.1=o) :
    Arc.Linked (xs.map P.oriented) := by
  induction W with
  | one p => exact Arc.Linked.one _ (P.oriented_injective p)
  | @cons p q xs tail hj hn1 hn2 hn3 hf hfar ih =>
    have hP := ho p List.mem_cons_self
    have H (a : Atom (A:=A)) (ha : a ∈ q::xs) : owner p.1=owner a.1 :=
      hP.trans (ho a (List.mem_cons_of_mem _ ha)).symm
    apply Arc.Linked.cons _ _ (ih (fun a ha => ho a (List.mem_cons_of_mem _ ha)))
    · rw [P.oriented_stop,P.oriented_start,hj]
    · intro s t h
      rcases P.only_touch_same_owner owner owns_cross (hf q List.mem_cons_self) (H q List.mem_cons_self) h with
        (⟨hs,ht,h⟩|⟨hs,ht,h⟩|⟨hs,ht,h⟩|⟨hs,ht,h⟩)
      · exact (hn1 h).elim
      · exact (hn2 h).elim
      · exact ⟨hs,ht⟩
      · exact (hn3 h).elim
    · intro A hA s t he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      obtain ⟨hn1,hn2,hn3,hn4⟩ := hfar a ha
      have ha' := List.mem_cons_of_mem q ha
      rcases P.only_touch_same_owner owner owns_cross (hf a ha') (H a ha') he with
        (⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩)
      · exact hn1 h
      · exact hn2 h
      · exact hn3 h
      · exact hn4 h

end Pieces

variable {V E : Type*}

structure Plan (P : Pieces L A m) (G : Graph V E) (F : Finset E) where
  vertex : V↪L
  owner : A→F
  cross_owners : ∀ k, owner (P.left k)≠owner (P.right k)
  route : F→List (Pieces.Atom (A:=A))
  valid : ∀ e, P.Word (route e)
  begins : ∀ e : F, P.beginWord (route e)=some (vertex (G.ends e.val).1)
  finishes : ∀ e : F, P.finishWord (route e)=some (vertex (G.ends e.val).2)
  piece_owner : ∀ e p, p∈route e → owner p.1=e
  uses_left : ∀ k, ∃ p∈route (owner (P.left k)), p.1=P.left k
  uses_right : ∀ k, ∃ p∈route (owner (P.right k)), p.1=P.right k
  junctions_not_vertices : ∀ e v, vertex v ∉ P.junctionLabels (route e)
  junctions_distinct : ∀ e f, e≠f → ∀ j, j∈P.junctionLabels (route e) → j∉P.junctionLabels (route f)

namespace Plan
variable {P : Pieces L A m} {G : Graph V E} {F : Finset E} (D : Plan P G F)

private theorem made (e : F) :
    ∃ B, Arc.Glue ((D.route e).map P.oriented) B ∧ Function.Injective B.point :=
  (Pieces.Word.linked P D.owner D.cross_owners (D.valid e) e (D.piece_owner e)).make

def arc (e : F) : Arc := Classical.choose (D.made e)

theorem glue (e : F) : Arc.Glue ((D.route e).map P.oriented) (D.arc e) :=
  (Classical.choose_spec (D.made e)).1

theorem interior_cases (e : F) (X : Plane) :
    (D.arc e).interiorContains X ↔
      (∃ p∈D.route e, (P.oriented p).interiorContains X) ∨
      ∃ l∈P.junctionLabels (D.route e), P.label l=X := by
  rw [(D.glue e).interior,P.junctions_geometry]
  constructor
  · rintro (⟨U,hU,h⟩|h)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hU
      exact Or.inl ⟨p,hp,h⟩
    · exact Or.inr (List.mem_map.mp h)
  · rintro (⟨p,hp,h⟩|h)
    · exact Or.inl ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,h⟩
    · exact Or.inr (List.mem_map.mpr h)

def curves : CurveSystem G F where
  place := D.vertex.trans P.label
  arc := D.arc
  begin_at e := by
    have H := (D.glue e).first
    rw [P.firstWord_geometry,D.begins] at H
    exact (Option.some.inj H).symm
  end_at e := by
    have H := (D.glue e).last
    rw [P.lastWord_geometry,D.finishes] at H
    exact (Option.some.inj H).symm
  avoid_vertices e v := by
    intro h
    rcases (D.interior_cases e _).mp h with (⟨p,_,h⟩|⟨l,hl,h⟩)
    · exact P.oriented_avoids _ _ h
    · exact D.junctions_not_vertices e v ((P.label.injective h) ▸ hl)

def Owners (k : Fin m) (e f : F) : Prop :=
  (D.owner (P.left k)=e ∧ D.owner (P.right k)=f) ∨
  (D.owner (P.left k)=f ∧ D.owner (P.right k)=e)

theorem meeting_index {e f : F} (h : e≠f) {X : Plane}
    (he : (D.arc e).interiorContains X) (hf : (D.arc f).interiorContains X) :
    ∃ k, X=P.point k ∧ D.Owners k e f := by
  rcases (D.interior_cases e X).mp he with (⟨p,hp,hE⟩|⟨l,hl,hE⟩) <;>
    rcases (D.interior_cases f X).mp hf with (⟨q,hq,hF⟩|⟨r,hr,hF⟩)
  · have H : p.1≠q.1 := fun hh => h ((D.piece_owner e p hp).symm.trans
      ((congrArg D.owner hh).trans (D.piece_owner f q hq)))
    obtain ⟨k,hX,(⟨hP,hQ⟩|⟨hP,hQ⟩)⟩ := P.only_crossings _ _ H X
      ((P.oriented_interior p X).mp hE) ((P.oriented_interior q X).mp hF)
    · exact ⟨k,hX,Or.inl ⟨(congrArg D.owner hP).trans (D.piece_owner e p hp),
        (congrArg D.owner hQ).trans (D.piece_owner f q hq)⟩⟩
    · exact ⟨k,hX,Or.inr ⟨(congrArg D.owner hP).trans (D.piece_owner f q hq),
        (congrArg D.owner hQ).trans (D.piece_owner e p hp)⟩⟩
  · exact (P.oriented_avoids p r (hF.symm ▸ hE)).elim
  · exact (P.oriented_avoids q l (hE.symm ▸ hF)).elim
  · exact (D.junctions_distinct _ _ h l hl ((P.label.injective (hE.trans hF.symm)).symm ▸ hr)).elim

theorem event_proper (k : Fin m) :
    (D.arc (D.owner (P.left k))).ProperBetween (D.arc (D.owner (P.right k))) (P.point k) := by
  obtain ⟨p,hp,he⟩ := D.uses_left k
  obtain ⟨q,hq,hf⟩ := D.uses_right k
  apply ((D.glue _).proper_both (D.glue _) _).mpr
  refine ⟨P.oriented p,List.mem_map.mpr ⟨p,hp,rfl⟩,P.oriented q,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
  apply (P.oriented_proper p q _).mpr
  rw [he,hf]
  exact P.event_proper k

theorem every_meeting_proper {e f : F} (h : e≠f) {X : Plane}
    (he : (D.arc e).interiorContains X) (hf : (D.arc f).interiorContains X) :
    (D.arc e).ProperBetween (D.arc f) X := by
  obtain ⟨k,rfl,(⟨he,hf⟩|⟨he,hf⟩)⟩ := D.meeting_index h he hf
  · exact hf ▸ he ▸ D.event_proper k
  · exact hf ▸ he ▸ (Arc.properBetween_swap _ _ _).mp (D.event_proper k)

theorem no_triple {e f g : F} (hef : e≠f) (hfg : f≠g) (hge : g≠e) {X : Plane}
    (he : (D.arc e).interiorContains X) (hf : (D.arc f).interiorContains X) :
    ¬ (D.arc g).interiorContains X := by
  intro hg
  obtain ⟨k,hk,h1⟩ := D.meeting_index hef he hf
  obtain ⟨k',hk',h2⟩ := D.meeting_index hge.symm he hg
  have H : k=k' := P.points_inj (hk.symm.trans hk')
  subst k'
  rcases h1 with (⟨hl,hr⟩|⟨hl,hr⟩) <;> rcases h2 with (⟨hl',hr'⟩|⟨hl',hr'⟩)
  · exact hfg (hr.symm.trans hr')
  · exact hge (hl'.symm.trans hl)
  · exact hef (hl'.symm.trans hl)
  · exact hfg (hl.symm.trans hl')

def drawing : Drawing G F where
  curves := D.curves
  all_meetings_proper _ _ h _ he hf := D.every_meeting_proper h he hf
  no_triple _ _ _ hef hfg hge _ he hf := D.no_triple hef hfg hge he hf
  crossings := m
  event k := ⟨D.owner (P.left k),D.owner (P.right k),D.cross_owners k,P.point k,D.event_proper k⟩
  no_duplicates := P.points_inj
  all_recorded e f h X := by
    intro H
    obtain ⟨i,j,hi,hj,_⟩ := H
    have H := D.meeting_index h (Arc.onOpenPiece_isInterior _ _ _ hi)
      (Arc.onOpenPiece_isInterior _ _ _ hj)
    obtain ⟨k,hk,hO⟩ := H
    exact ⟨k,hk.symm,hO⟩

@[simp] theorem drawing_count : D.drawing.crossings=m := rfl
@[simp] theorem drawing_event (k : Fin m) :
    (D.drawing.event k).location=P.point k ∧
      (D.drawing.event k).first=D.owner (P.left k) ∧
      (D.drawing.event k).second=D.owner (P.right k) :=
  ⟨rfl,rfl,rfl⟩

end Plan
end
end Kuratowski.PL.FragmentRecovery

#print axioms Kuratowski.PL.FragmentRecovery.Pieces.Word.linked
#print axioms Kuratowski.PL.FragmentRecovery.Plan.drawing
#print axioms Kuratowski.PL.FragmentRecovery.Plan.drawing_event

