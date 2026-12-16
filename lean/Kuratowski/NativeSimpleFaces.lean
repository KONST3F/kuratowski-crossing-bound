import Kuratowski.ConnectedFaceBound
import Kuratowski.ContractibleEdge

/-! A connected spherical rotation of a graph without a cut vertex has
simple facial vertex words. The proof does not invoke Jordan separation:
a repeated corner permits one vertex split and one face split, contradicting
the universal Euler bound for a connected rotation book. -/
namespace Kuratowski.Rotation.FaceSimplicity
open scoped Classical
open UnitRouting UnitRouting.Stage UnitRouting.Split
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

abbrev allEdges : Finset E := Finset.univ
abbrev DType (E : Type) [Fintype E] := Dart (allEdges (E:=E))

def flip {F : Finset E} (d : Dart F) : Dart F := (d.1,!d.2)

omit [Fintype E] in
@[simp] theorem flip_twice {F : Finset E} (d : Dart F) : flip (flip d)=d := by
  obtain ⟨i,b⟩ := d
  cases b <;> rfl

omit [Fintype E] in
theorem flip_injective {F : Finset E} : Function.Injective (flip (F:=F)) := by
  intro a b h
  simpa only [flip_twice] using congrArg flip h

omit [Fintype V] [Fintype E] in
theorem flip_owner_ne {F : Finset E} (hG : G.Loopless) (d : Dart F) :
    dartVertex G (flip d)≠dartVertex G d := by
  obtain ⟨i,b⟩ := d
  cases b
  · exact (hG i.val).symm
  · exact hG i.val

variable [DecidableEq (DType E)]
variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)

include hEs hAll in
private theorem native_treeMate (d : DType E) : treeMate (ribbons es) d=flip d := by
  have hm := DartRotation.dartPair_mem d.1 es (hAll d.1)
  have he := DartRotation.ribbons_nodup_darts es hEs
  obtain ⟨e,b⟩ := d
  cases b
  · exact treeMate_of_chord he (Or.inl hm)
  · exact treeMate_of_chord he (Or.inr hm)

private theorem flip_swap (a b x : DType E) :
    flip (swapDart (flip a) (flip b) x) = swapDart a b (flip x) := by
  by_cases ha : x=flip a
  · simp only [ha,swapDart_left,flip_twice]
  · by_cases hb : x=flip b
    · simp only [hb,swapDart_right,flip_twice]
    · have hA : flip x≠a := fun h => ha (by simpa only [flip_twice] using congrArg flip h)
      have hB : flip x≠b := fun h => hb (by simpa only [flip_twice] using congrArg flip h)
      rw [swapDart_of_ne _ _ _ ha hb,swapDart_of_ne _ _ _ hA hB]

include hEs hAll in
private theorem weave_swapped (a b : DType E) (arcs : List (DType E × DType E)) :
    weave (ribbons es) (arcs.map (mapSource (swapDart (flip a) (flip b)))) =
      (weave (ribbons es) arcs).map (mapSource (swapDart a b)) := by
  simp only [weave_is_treeMate,List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply,mapSource]
  rw [native_treeMate es hEs hAll,native_treeMate es hEs hAll,flip_swap]

include hAll in
omit [DecidableEq (DType E)] in
private theorem dart_ribbon (W : FaceBook (DType E)) (d : DType E) :
    ForestReach W (ribbons es) d (flip d) := by
  obtain ⟨e,b⟩ := d
  have h := ForestReach.edge (initial:=W) (DartRotation.dartPair_mem e es (hAll e))
  cases b
  · exact h
  · exact h.symm

omit [DecidableEq (DType E)] in
private theorem kept_calibrates (W : FaceBook (DType E)) (v : V)
    (cut : DType E) (hc : dartVertex G cut=v)
    (hKeep : ∀ w∈D.initial, cut∉w → w∈W)
    {a b : DType E} (h : dartVertex G a=dartVertex G b) (ha : dartVertex G a≠v) :
    SameWord W a b := by
  let z := dartVertex G a
  have hn : cut∉D.word z := fun hm => ha (((D.contents z cut).mp hm).symm.trans hc)
  exact ⟨D.word z,hKeep _ (D.mem_initial_word z) hn,
    (D.contents z a).mpr rfl,(D.contents z b).mpr h.symm⟩

include hAll in
omit [DecidableEq (DType E)] in
private theorem outside_route_of_walk (W : FaceBook (DType E)) (v : V)
    (cut : DType E) (hc : dartVertex G cut=v)
    (hKeep : ∀ w∈D.initial, cut∉w → w∈W)
    {x y : V} (P : UWalk G x y) (hP : ∀ z∈P.vertices,z≠v) :
    ∀ a b : DType E, dartVertex G a=x → dartVertex G b=y →
      ForestReach W (ribbons es) a b := by
  induction P with
  | nil x =>
    intro d e hd he
    exact .vertex (kept_calibrates D W v cut hc hKeep (hd.trans he.symm)
      (hd ▸ hP x (by simp [Walk.vertices])))
  | cons j w ih =>
    intro d e hd he
    let a : DType E := (⟨j.1,Finset.mem_univ _⟩,j.2)
    have hda : dartVertex G a=(oriented G).tail j := rfl
    have hea : dartVertex G (flip a)=(oriented G).head j := by
      obtain ⟨x,b⟩ := j
      cases b <;> rfl
    have hneD : dartVertex G d≠v := hd ▸ hP _ (List.mem_cons_self ..)
    have hS (z : V) (hz : z∈w.vertices) : z≠v := hP z (List.mem_cons_of_mem _ hz)
    exact (ForestReach.vertex (kept_calibrates D W v cut hc hKeep (hd.trans hda.symm) hneD)).trans
      ((dart_ribbon es hAll W a).trans (ih hS _ _ hea he))

def NoCutVertex (G : Graph V E) : Prop :=
  ∀ v x y, x≠v → y≠v → ConnectsWithout G {v} x y

include hAll in
omit [DecidableEq (DType E)] in
private theorem split_connected (W : FaceBook (DType E)) (hG : G.Loopless) (hNC : NoCutVertex G)
    (cut : DType E) (hKeep : ∀ w∈D.initial, cut∉w → w∈W) :
    SpanningExtraction.Connected W (ribbons es) := by
  let v := dartVertex G cut
  have escape (x : DType E) :
      ∃ y : DType E, dartVertex G y≠v ∧ ForestReach W (ribbons es) x y := by
    by_cases h : dartVertex G x=v
    · exact ⟨flip x,h ▸ flip_owner_ne hG x,dart_ribbon es hAll W x⟩
    · exact ⟨x,h,.refl _⟩
  intro a _ b _
  obtain ⟨c,hc,hac⟩ := escape a
  obtain ⟨d,hd,hbd⟩ := escape b
  obtain ⟨w,hw⟩ := avoiding_walk G (hNC v (dartVertex G c) (dartVertex G d)
    hc hd)
  exact hac.trans ((outside_route_of_walk D es hAll W v cut rfl hKeep w
    (fun z hz h => hw z hz (Finset.mem_singleton.mpr h)) c d rfl rfl).trans hbd.symm)

include hEs hAll in
private theorem repeated_head_impossible (F : FaceBook (DType E))
    (hFN : F.flatten.Nodup) (hFNE : ∀ f∈F,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons es).length+2)
    (hG : G.Loopless) (hNC : NoCutVertex G)
    {a b : DType E} (hSame : SameWord F a b)
    (hHead : dartVertex G (flip a)=dartVertex G (flip b)) (hn : a≠b) : False := by
  have hInitial : SameWord D.initial (flip a) (flip b) :=
    ⟨_,D.mem_initial_word _,(D.contents _ _).mpr rfl,(D.contents _ _).mpr hHead.symm⟩
  obtain ⟨W,hDW,hWN,hWNE,hWL,hWA,hKeep⟩ := split_same_word D.initial (flip a) (flip b)
    D.initial_nodup D.initial_nonempty_words (fun h => hn (flip_injective h)) hInitial
  obtain ⟨F',_,hF'N,hF'NE,hF'L,hF'A,_⟩ := split_same_word F a b hFN hFNE hn hSame
  have hA : (weave (ribbons es) (faceArcs W)).Perm (faceArcs F') := by
    have hFirst := (weave_preserves_perm (ribbons es) hWA).symm
    rw [weave_swapped es hEs hAll a b (faceArcs D.initial)] at hFirst
    exact hFirst.trans ((hBook.map _).trans hF'A)
  have hW : W≠[] := by
    intro h
    rw [h] at hWL
    simp at hWL
  have H := connected_euler_bound W F' (ribbons es) hWN hWNE hW
    (DartRotation.ribbons_nodup_darts es hEs)
    (admissiblePairs_transfer hDW (D.admissible_ribbons es))
    (split_connected D es hAll W hG hNC (flip a) hKeep) hF'N hF'NE hA
  omega

private theorem nodup_map_on {A B : Type} (f : A → B) (L : List A) (hn : L.Nodup)
    (hi : ∀ a∈L,∀ b∈L,f a=f b→a=b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hL (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    exact ha ((hi x (List.mem_cons_of_mem _ hx) a List.mem_cons_self he) ▸ hx)

include hEs hAll in
/-- Each physical vertex appears at most once around a face of a spherical
rotation without a cut vertex. Direction uses the head of each boundary dart. -/
theorem facial_heads_nodup (F : FaceBook (DType E))
    (hFN : F.flatten.Nodup) (hFNE : ∀ f∈F,f≠[])
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    (hEuler : F.length+D.initial.length=(ribbons es).length+2)
    (hG : G.Loopless) (hNC : NoCutVertex G) {f : List (DType E)} (hf : f∈F) :
    (f.map (dartVertex G ∘ flip)).Nodup := by
  apply nodup_map_on _ _ (List.Nodup.sublist (List.sublist_flatten_of_mem hf) hFN)
  intro a ha b hb he
  by_contra hn
  exact repeated_head_impossible D es hEs hAll F hFN hFNE hBook hEuler hG hNC
    ⟨f,hf,ha,hb⟩ he hn

#print axioms facial_heads_nodup

end
end Kuratowski.Rotation.FaceSimplicity

