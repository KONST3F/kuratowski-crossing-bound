import Kuratowski.FoldProper

/-! The exact old crossing index set, participating edges and weighted
cost survive the PL fold, when every old proper crossing is away from
its vertical breakpoints. No new crossing is inferred from bookkeeping. -/
namespace Kuratowski.PL
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

namespace Arc

theorem interior_of_open_piece {A : Arc} {i : Fin A.pieces} {x : Plane}
    (h : A.onOpenSegment i x) : A.interiorContains x := by
  obtain ⟨t,t0,t1,ht⟩ := h
  have h0 : zeroT ≤ A.knot i.castSucc := (A.knot i.castSucc).property.1
  have h1 : A.knot i.succ ≤ oneT := (A.knot i.succ).property.2
  exact ⟨t,h0.trans_lt t0,t1.trans_le h1,ht⟩

end Arc

namespace CurveSystem

def folded (D : CurveSystem G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.arc e)) : CurveSystem G F where
  place := ⟨fun v => Fold.reflect (Fold.chain n) (D.place v),
    (Fold.reflect_injective _).comp D.place.injective⟩
  arc := fun e => Fold.arc (D.arc e) n hn (hw e)
  begin_at := fun e => congrArg (Fold.reflect (Fold.chain n)) (D.begin_at e)
  end_at := fun e => congrArg (Fold.reflect (Fold.chain n)) (D.end_at e)
  avoid_vertices := fun e v => by
    rintro ⟨t,t0,t1,h⟩
    exact D.avoid_vertices e v ⟨t,t0,t1,Fold.reflect_injective _ h⟩

theorem folded_interior_iff (D : CurveSystem G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.arc e)) (e : F) (p : Plane) :
    ((D.folded n hn hw).arc e).interiorContains (Fold.reflect (Fold.chain n) p) ↔
      (D.arc e).interiorContains p := by
  constructor
  · rintro ⟨t,t0,t1,h⟩
    exact ⟨t,t0,t1,Fold.reflect_injective _ h⟩
  · rintro ⟨t,t0,t1,h⟩
    exact ⟨t,t0,t1,congrArg (Fold.reflect (Fold.chain n)) h⟩

theorem folded_proper (D : CurveSystem G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.arc e)) {e f : F} {p : Plane}
    (hB : Fold.OffBreak n p) (h : D.Proper e f p) :
    (D.folded n hn hw).Proper e f (Fold.reflect (Fold.chain n) p) :=
  Fold.proper_between_fold hn (hw e) (hw f) hB h

end CurveSystem

namespace Drawing

private theorem folded_interior_original (D : Drawing G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.curves.arc e)) {e : F} {x : Plane}
    (h : ((D.curves.folded n hn hw).arc e).interiorContains x) :
    (D.curves.arc e).interiorContains (Fold.reflect (Fold.chain n) x) := by
  apply (D.curves.folded_interior_iff n hn hw _ _).mp
  simpa only [Fold.reflect_twice] using h

/-- A true geometric fold of a complete drawing. The index type of
crossings is retained literally, rather than merely the crossing count. -/
def folded (D : Drawing G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.curves.arc e))
    (hBreak : ∀ i : Fin D.crossings, Fold.OffBreak n (D.event i).location) :
    Drawing G F where
  curves := D.curves.folded n hn hw
  all_meetings_proper := by
    intro e f hef x he hf
    let y := Fold.reflect (Fold.chain n) x
    have H := D.all_meetings_proper e f hef y
      (D.folded_interior_original n hn hw he) (D.folded_interior_original n hn hw hf)
    obtain ⟨i,hi,_⟩ := D.all_recorded e f hef y H
    have hBr : Fold.OffBreak n y := hi ▸ hBreak i
    have hNew := D.curves.folded_proper n hn hw hBr H
    simpa only [y,Fold.reflect_twice] using hNew
  no_triple := by
    intro e f h hef hfh hhe x he hf hh
    exact D.no_triple e f h hef hfh hhe (Fold.reflect (Fold.chain n) x)
      (D.folded_interior_original n hn hw he) (D.folded_interior_original n hn hw hf)
      (D.folded_interior_original n hn hw hh)
  crossings := D.crossings
  event := fun i =>
    { first := (D.event i).first
      second := (D.event i).second
      distinct := (D.event i).distinct
      location := Fold.reflect (Fold.chain n) (D.event i).location
      proper := D.curves.folded_proper n hn hw (hBreak i) (D.event i).proper }
  no_duplicates := fun _ _ he => D.no_duplicates (Fold.reflect_injective _ he)
  all_recorded := by
    intro e f hef x h
    obtain ⟨i,j,hi,hj,_⟩ := h
    let y := Fold.reflect (Fold.chain n) x
    have H := D.all_meetings_proper e f hef y
      (D.folded_interior_original n hn hw (Arc.interior_of_open_piece hi))
      (D.folded_interior_original n hn hw (Arc.interior_of_open_piece hj))
    obtain ⟨k,hk,hEF⟩ := D.all_recorded e f hef y H
    exact ⟨k,by change Fold.reflect (Fold.chain n) (D.event k).location=x; rw [hk]; exact Fold.reflect_twice _ _,hEF⟩

@[simp] theorem folded_point_count (D : Drawing G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.curves.arc e))
    (hBreak : ∀ i : Fin D.crossings, Fold.OffBreak n (D.event i).location) :
    (D.folded n hn hw hBreak).crossings=D.crossings := rfl

theorem folded_event_location (D : Drawing G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.curves.arc e))
    (hBreak : ∀ i : Fin D.crossings, Fold.OffBreak n (D.event i).location) (i : Fin D.crossings) :
    ((D.folded n hn hw hBreak).event i).location=Fold.reflect (Fold.chain n) (D.event i).location := rfl

theorem folded_cost (D : Drawing G F) (n : ℕ) (hn : 0<n)
    (hw : ∀ e : F, Fold.WithinWindow n (D.curves.arc e))
    (hBreak : ∀ i : Fin D.crossings, Fold.OffBreak n (D.event i).location) (w : E→ℕ) :
    (D.folded n hn hw hBreak).certificate.cost w=D.certificate.cost w := rfl

end Drawing
end
end Kuratowski.PL

#print axioms Kuratowski.PL.Drawing.folded
#print axioms Kuratowski.PL.Drawing.folded_event_location
#print axioms Kuratowski.PL.Drawing.folded_cost

