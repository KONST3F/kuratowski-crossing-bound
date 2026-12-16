import Kuratowski.PlanarizationBridge

/-! Canonical graph-incidence data for the rotation certificate: darts
are actual active edge IDs with one endpoint bit. The owner words carry
the given cyclic order, but their contents and partition are certified
against graph incidence. -/
namespace Kuratowski.Rotation

open Classical
noncomputable section

variable {V E : Type} [Fintype V] {G : Graph V E} {F : Finset E}

abbrev Dart (F : Finset E) := F×Bool

def dartVertex (G : Graph V E) (d : Dart F) : V :=
  if d.2 then (G.ends d.1.val).2 else (G.ends d.1.val).1

def dartPair (e : F) : Dart F×Dart F := ((e,false),(e,true))

def ribbons (edges : List F) : List (Dart F×Dart F) := edges.map dartPair

structure DartRotation (G : Graph V E) (F : Finset E) where
  word : V→List (Dart F)
  nodup : ∀ v, (word v).Nodup
  nonempty : ∀ v, word v≠[]
  contents : ∀ v d, d∈word v ↔ dartVertex G d=v

namespace DartRotation
variable (D : DartRotation G F)

def initial : FaceBook (Dart F) := (Finset.univ.toList : List V).map D.word

omit [Fintype V] in
theorem word_injective : Function.Injective D.word := by
  intro v w h
  have H := D.nonempty v
  cases hW : D.word v with
  | nil => exact (H hW).elim
  | cons d r =>
    have hv : d∈D.word v := hW.symm ▸ List.mem_cons_self
    exact ((D.contents v d).mp hv).symm.trans ((D.contents w d).mp (h ▸ hv))

theorem mem_initial_word (v : V) : D.word v ∈ D.initial :=
  List.mem_map.mpr ⟨v,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩

theorem initial_nonempty_words : ∀ t∈D.initial, t≠[] := by
  intro t ht
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
  exact D.nonempty v

omit [Fintype V] in
private theorem flatten_words_nodup (vs : List V) (hn : vs.Nodup) :
    (vs.map D.word).flatten.Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv,hr⟩ := List.nodup_cons.mp hn
    apply List.nodup_append.mpr
    refine ⟨D.nodup v,ih hr,?_⟩
    rintro a ha a' ha' h
    subst a'
    obtain ⟨u,hu,ha'⟩ := List.mem_flatten.mp ha'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    exact hv (((D.contents v a).mp ha).symm.trans ((D.contents w a).mp ha') ▸ hw)

theorem initial_nodup : D.initial.flatten.Nodup :=
  D.flatten_words_nodup _ (Finset.nodup_toList _)

theorem dart_mem_initial (d : Dart F) : d∈D.initial.flatten :=
  List.mem_flatten.mpr ⟨D.word (dartVertex G d),D.mem_initial_word _,(D.contents _ _).mpr rfl⟩

theorem dartPair_mem (e : F) (eList : List F) (h : e∈eList) : dartPair e ∈ ribbons eList :=
  List.mem_map.mpr ⟨e,h,rfl⟩

theorem ribbons_nodup_darts (es : List F) (h : es.Nodup) :
    (pairedDarts (ribbons es)).Nodup := by
  induction es with
  | nil => simp [ribbons,pairedDarts]
  | cons e es ih =>
    obtain ⟨he,hN⟩ := List.nodup_cons.mp h
    change ((e,false)::(e,true)::pairedDarts (ribbons es)).Nodup
    have H (b : Bool) : (e,b) ∉ pairedDarts (ribbons es) := by
      intro hh
      obtain ⟨p,hp,hB⟩ := List.mem_flatMap.mp hh
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
      change (e,b) ∈ [(f,false),(f,true)] at hB
      rcases List.mem_cons.mp hB with (hB|hB)
      · have HH : f=e := (congrArg Prod.fst hB).symm
        exact he (HH ▸ hf)
      · have HH : f=e := (congrArg Prod.fst (List.mem_singleton.mp hB)).symm
        exact he (HH ▸ hf)
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨H true,ih hN⟩⟩
    simp [H false]

theorem admissible_ribbons (es : List F) : admissiblePairs D.initial.flatten (ribbons es) := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact ⟨D.dart_mem_initial _,D.dart_mem_initial _,by simp [dartPair]⟩

theorem ribbons_append (es fs : List F) : ribbons (es++fs)=ribbons es++ribbons fs :=
  List.map_append

/-- All edge-label and incidence assumptions of GraphDarts are filled
from actual endpoint IDs. Only the spanning-tree and face equations
remain as independent rotation certificate inputs. -/
def graphDarts (ts cs : List F) (hc : ∀ e : F, e∈ts++cs) :
    GraphDarts G F D.initial (ribbons ts) (ribbons cs) where
  word := D.word
  word_mem := D.mem_initial_word
  word_inj := D.word_injective
  darts := dartPair
  left_mem e := (D.contents _ _).mpr rfl
  right_mem e := (D.contents _ _).mpr rfl
  ribbon e := by
    apply Or.inl
    rw [← ribbons_append]
    exact dartPair_mem e _ (hc e)
  unique e f h d he hf := by
    have hE : d.1=e := by rcases he with (he|he) <;> exact congrArg Prod.fst he
    have hF : d.1=f := by rcases hf with (hf|hf) <;> exact congrArg Prod.fst hf
    exact h (hE.symm.trans hF)

def eulerBook (ts cs : List F) (hD : (ts++cs).Nodup)
    (hForest : AcyclicBook D.initial (ribbons ts))
    (hSpan : D.initial.length=(ribbons ts).length+1)
    (faces : FaceBook (Dart F)) (hN : faces.flatten.Nodup)
    (hNE : ∀ u∈faces,u≠[])
    (hFace : (weave (ribbons ts ++ ribbons cs) (faceArcs D.initial)).Perm (faceArcs faces))
    (hEuler : faces.length + D.initial.length = (ribbons ts ++ ribbons cs).length+2) :
    EulerBook D.initial (ribbons ts) (ribbons cs) where
  wordNodup := D.initial_nodup
  words_nonempty := D.initial_nonempty_words
  ribbons_nodup := by rw [← ribbons_append]; exact ribbons_nodup_darts _ hD
  ends_admissible := by rw [← ribbons_append]; exact D.admissible_ribbons _
  cycle_free_tree := hForest
  spanning_count := hSpan
  faces := faces
  faces_nodup := hN
  faces_nonempty := hNE
  successor_rel := hFace
  euler_two := hEuler

end DartRotation
end
end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.DartRotation.graphDarts
#print axioms Kuratowski.Rotation.DartRotation.eulerBook

