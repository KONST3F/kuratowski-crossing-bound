import Kuratowski.SewSpline
import Kuratowski.SewTransverse

/-! Mapping an entire drawing through a PL injection defined only on its
trace. Old event coordinates are explicitly protected against subdivision.
The transfer works for the prescribed edge labels, including parallel edges. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

def carrier (D : Drawing G F) : Set Plane :=
  {p | (∃ v, D.curves.place v = p) ∨ ∃ e t, (D.curves.arc e).point t = p}

def guarded (D : Drawing G F) (e : F) (t : UnitInterval) : Prop :=
  (∃ i : Fin (D.curves.arc e).pieces, (D.curves.arc e).knot i.castSucc < t ∧
    t < (D.curves.arc e).knot i.succ) ∧
  (∃ k, (D.event k).location = (D.curves.arc e).point t)

theorem no_guard_knot (D : Drawing G F) (e : F) (i : Fin ((D.curves.arc e).pieces+1)) :
    ¬ guarded D e ((D.curves.arc e).knot i) := by
  rintro ⟨⟨j,h₁,h₂⟩,_⟩
  have ha := (D.curves.arc e).ordered.lt_iff_lt.mp h₁
  have hb := (D.curves.arc e).ordered.lt_iff_lt.mp h₂
  change j.val < i.val at ha
  change i.val < j.val+1 at hb
  omega

theorem no_guard_zero (D : Drawing G F) (e : F) : ¬ guarded D e zeroT := by
  simpa only [Arc.first] using no_guard_knot D e 0

theorem no_guard_one (D : Drawing G F) (e : F) : ¬ guarded D e oneT := by
  simpa only [Arc.last] using no_guard_knot D e (Fin.last _)

theorem guarded_spline (D : Drawing G F) (e : F) :
    Spline (guarded D e) (fun t => ((D.curves.arc e).point t).1) ∧
    Spline (guarded D e) (fun t => ((D.curves.arc e).point t).2) := by
  let A := D.curves.arc e
  let S := Finset.univ.image A.knot
  have hK (i : Fin (A.pieces+1)) : A.knot i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h0 : zeroT ∈ S := A.first ▸ hK 0
  have h1 : oneT ∈ S := A.last ▸ hK _
  have hn : ∀ t∈S, ¬ guarded D e t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact no_guard_knot D e i
  have hl (u v : UnitInterval) (hu : u<v) (hc : clean S u v) (t : UnitInterval) (h : u ≤ t)
      (h' : t ≤ v) : A.point t = affine (rate u t v) (A.point u) (A.point v) := by
    obtain ⟨m,hm,hm'⟩ := exists_between hu
    obtain ⟨i,hlo,hhi⟩ := A.knot_cover m
    have hu' : A.knot i.castSucc ≤ u := le_of_not_gt fun h =>
      hc _ (hK _) ⟨h,hlo.trans_lt hm'⟩
    have hv' : v ≤ A.knot i.succ := le_of_not_gt fun h =>
      hc _ (hK _) ⟨hm.trans_le hhi,h⟩
    exact A.affine_on_subinterval i hu' hv' hu h h'
  exact ⟨⟨A.continuous.fst,S,h0,h1,hn,fun u v h hc t a b => congrArg Prod.fst (hl u v h hc t a b)⟩,
    ⟨A.continuous.snd,S,h0,h1,hn,fun u v h hc t a b => congrArg Prod.snd (hl u v h hc t a b)⟩⟩

theorem event_carrier (D : Drawing G F) (k : Fin D.crossings) :
    (D.event k).location ∈ carrier D := by
  obtain ⟨_,_,⟨t,_,_,ht⟩,_⟩ := (D.event k).proper
  exact Or.inr ⟨_,t,ht⟩

theorem event_not_vertex (D : Drawing G F) (k : Fin D.crossings) (v : V) :
    (D.event k).location ≠ D.curves.place v := by
  intro h
  obtain ⟨i,_,⟨t,ha,hb,ht⟩,_⟩ := (D.event k).proper
  let A := D.curves.arc (D.event k).first
  exact D.curves.avoid_vertices _ v ⟨t,
    lt_of_le_of_lt (show zeroT ≤ A.knot i.castSucc from (A.knot i.castSucc).property.1) ha,
    lt_of_lt_of_le hb (show A.knot i.succ ≤ oneT from (A.knot i.succ).property.2),ht.trans h⟩

structure ImageMap (D : Drawing G F) where
  map : Plane → Plane
  inj : Set.InjOn map (carrier D)
  valid : ∀ e : F, Spline (guarded D e) (fun t => (map ((D.curves.arc e).point t)).1) ∧
    Spline (guarded D e) (fun t => (map ((D.curves.arc e).point t)).2)

namespace ImageMap
variable {D : Drawing G F} (M : ImageMap D)

private theorem exist_arc (e : F) :
    ∃ B : Arc, (∀ t, B.point t = M.map ((D.curves.arc e).point t)) ∧
      ∀ t, guarded D e t → ∃ j : Fin B.pieces, B.knot j.castSucc < t ∧ t < B.knot j.succ := by
  obtain ⟨⟨hc,S,h0,h1,hS,hL⟩,⟨hc',T,_,_,hT,hL'⟩⟩ := M.valid e
  let U := S∪T
  let R := SortedKnots.make U (Finset.subset_union_left h0) (Finset.subset_union_left h1)
  let A := D.curves.arc e
  have hp : ∀ i : Fin R.pieces, clean U (R.knot i.castSucc) (R.knot i.succ) :=
    fun i _ ht => R.no_between i ht
  let B : Arc :=
    { pieces := R.pieces
      positive := R.positive
      knot := R.knot
      ordered := R.ordered
      first := R.first
      last := R.last
      point := fun t => M.map (A.point t)
      continuous := hc.prodMk hc'
      segment_affine := by
        intro i t h h'
        have hu := R.ordered (Fin.castSucc_lt_succ (i:=i))
        exact Prod.ext (hL _ _ hu (fun t ht => hp i t (Finset.subset_union_left ht)) t h h')
          (hL' _ _ hu (fun t ht => hp i t (Finset.subset_union_right ht)) t h h')
      simple := fun a b eq => A.simple _ _ (M.inj (.inr ⟨e,a,rfl⟩) (.inr ⟨e,b,rfl⟩) eq) }
  refine ⟨B,fun _ => rfl,?_⟩
  intro t ht
  obtain ⟨j,h,h'⟩ := B.knot_cover t
  have hn : ∀ i, B.knot i ≠ t := by
    intro i hi
    have hu := R.listed i
    have hZ := (Finset.mem_union.mp hu).elim (hS _) (hT _)
    change R.knot i=t at hi
    exact hZ (hi.symm ▸ ht)
  exact ⟨j,lt_of_le_of_ne h (hn _),lt_of_le_of_ne h' (hn _).symm⟩

def arc (e : F) : Arc := Classical.choose (M.exist_arc e)

@[simp] theorem arc_point (e : F) (t : UnitInterval) :
    (M.arc e).point t = M.map ((D.curves.arc e).point t) :=
  (Classical.choose_spec (M.exist_arc e)).1 t

def curves : CurveSystem G F where
  place := ⟨M.map ∘ D.curves.place, fun p q h =>
    D.curves.place.injective (M.inj (.inl ⟨p,rfl⟩) (.inl ⟨q,rfl⟩) h)⟩
  arc := M.arc
  begin_at := fun e => (M.arc_point e zeroT).trans (congrArg M.map (D.curves.begin_at e))
  end_at := fun e => (M.arc_point e oneT).trans (congrArg M.map (D.curves.end_at e))
  avoid_vertices := by
    rintro e v ⟨t,ht,ht',he⟩
    rw [M.arc_point] at he
    exact D.curves.avoid_vertices e v ⟨t,ht,ht',M.inj (.inr ⟨e,t,rfl⟩) (.inl ⟨v,rfl⟩) he⟩

private theorem meet {e f : F} (hne : e ≠ f) {Y : Plane}
    (he : (M.curves.arc e).interiorContains Y) (hf : (M.curves.arc f).interiorContains Y) :
    ∃ X, M.map X=Y ∧ D.curves.Proper e f X := by
  obtain ⟨t,ht,ht',he⟩ := he
  obtain ⟨s,hs,hs',hf⟩ := hf
  let X := (D.curves.arc e).point t
  have h : M.map X=Y := (M.arc_point e t).symm.trans he
  have h' := (M.arc_point f s).symm.trans hf
  have hX : (D.curves.arc f).point s=X := M.inj (.inr ⟨f,s,rfl⟩) (.inr ⟨e,t,rfl⟩) (h'.trans h.symm)
  exact ⟨X,h,D.all_meetings_proper _ _ hne _ ⟨t,ht,ht',rfl⟩ ⟨s,hs,hs',hX⟩⟩

private theorem open_image {e : F} {X : Plane} {i : Fin (D.curves.arc e).pieces}
    (he : (D.curves.arc e).onOpenSegment i X) (k : Fin D.crossings) (hk : (D.event k).location=X) :
    ∃ j, (M.curves.arc e).onOpenSegment j (M.map X) := by
  obtain ⟨t,ha,hb,ht⟩ := he
  obtain ⟨j,h₁,h₂⟩ := (Classical.choose_spec (M.exist_arc e)).2 t
    ⟨⟨i,ha,hb⟩,k,hk.trans ht.symm⟩
  exact ⟨j,t,h₁,h₂,(M.arc_point e t).trans (congrArg M.map ht)⟩

theorem proper {e f : F} (hne : e ≠ f) {X : Plane} (h : D.curves.Proper e f X) :
    M.curves.Proper e f (M.map X) := by
  obtain ⟨k,hk,_⟩ := D.all_recorded _ _ hne _ h
  obtain ⟨_,_,he,hf,_⟩ := h
  obtain ⟨i,hi⟩ := M.open_image he k hk
  obtain ⟨j,hj⟩ := M.open_image hf k hk
  refine ⟨i,j,hi,hj,transverse hi hj (Finset.univ.image (fun l => M.map (D.event l).location)) ?_⟩
  intro Y he' hf'
  obtain ⟨Z,hZ,hp⟩ := M.meet hne he' hf'
  obtain ⟨l,hl,_⟩ := D.all_recorded _ _ hne _ hp
  exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,(congrArg M.map hl).trans hZ⟩

def drawing : Drawing G F where
  curves := M.curves
  all_meetings_proper := by
    intro e f hef Y he hf
    obtain ⟨X,rfl,hp⟩ := M.meet hef he hf
    exact M.proper hef hp
  no_triple := by
    rintro e f g hef hfg hge _ ⟨t,ht,ht',rfl⟩ ⟨s,hs,hs',hs₀⟩ ⟨u,hu,hu',hu₀⟩
    have ht₀ := M.arc_point e t
    have h₁ := M.inj (show (D.curves.arc f).point s∈carrier D from .inr ⟨f,s,rfl⟩)
      (.inr ⟨e,t,rfl⟩) ((M.arc_point f s).symm.trans (hs₀.trans ht₀))
    have h₂ := M.inj (show (D.curves.arc g).point u∈carrier D from .inr ⟨g,u,rfl⟩)
      (.inr ⟨e,t,rfl⟩) ((M.arc_point g u).symm.trans (hu₀.trans ht₀))
    exact D.no_triple _ _ _ hef hfg hge _ ⟨t,ht,ht',rfl⟩ ⟨s,hs,hs',h₁⟩ ⟨u,hu,hu',h₂⟩
  crossings := D.crossings
  event := fun i =>
    { first := (D.event i).first
      second := (D.event i).second
      distinct := (D.event i).distinct
      location := M.map (D.event i).location
      proper := M.proper (D.event i).distinct (D.event i).proper }
  no_duplicates := fun i j h => D.no_duplicates (M.inj (event_carrier D i) (event_carrier D j) h)
  all_recorded := by
    rintro e f hef Y ⟨i,j,⟨t,ht,ht',he⟩,⟨s,hs,hs',hf⟩,_⟩
    obtain ⟨X,hX,hp⟩ := M.meet hef
      ⟨t,lt_of_le_of_lt (show zeroT ≤ _ from ((M.curves.arc e).knot i.castSucc).property.1) ht,
       lt_of_lt_of_le ht' (show _ ≤ oneT from ((M.curves.arc e).knot i.succ).property.2),he⟩
      ⟨s,lt_of_le_of_lt (show zeroT ≤ _ from ((M.curves.arc f).knot j.castSucc).property.1) hs,
       lt_of_lt_of_le hs' (show _ ≤ oneT from ((M.curves.arc f).knot j.succ).property.2),hf⟩
    obtain ⟨k,hk,hk'⟩ := D.all_recorded _ _ hef _ hp
    exact ⟨k,(congrArg M.map hk).trans hX,hk'⟩

theorem events : M.drawing.certificate.events = D.certificate.events := rfl
#print axioms drawing
#print axioms events
end ImageMap
end
end Kuratowski.PL.Sew

