import Kuratowski.FrameFreeCoordinates
import RotationSpacers

/-! The retained-dart book of a real rooted tree, with independent
stub half-edges and an anchor port. -/
namespace Kuratowski.RootedNotch

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Rotation
open LabelContraction

variable {V E S : Type} {G : Graph V E} (T : TreeData G)
variable (atStub : S → V) (root : V)

abbrev Token := V ⊕ ((T.edges × Bool) ⊕ (S ⊕ Unit))

def marker (v : V) : Token T (S:=S) := .inl v
def dart (e : T.edges) (i : Bool) : Token T (S:=S) := .inr (.inl (e,i))
def stub (i : S) : Token T (S:=S) := .inr (.inr (.inl i))
def rootPort : Token T (S:=S) := .inr (.inr (.inr ()))

def owner : Token T (S:=S) → V
  | .inl v => v
  | .inr (.inl (e,i)) => if i then (G.ends e.val).2 else (G.ends e.val).1
  | .inr (.inr (.inl s)) => atStub s
  | .inr (.inr (.inr _)) => root

def bond (e : T.edges) : Token T (S:=S) × Token T (S:=S) := (dart T e false,dart T e true)

theorem dart_injective {e f : T.edges} {i j : Bool}
    (h : dart T (S:=S) e i = dart T (S:=S) f j) : e=f ∧ i=j :=
  Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))

theorem bond_inj : Function.Injective (bond T (S:=S)) :=
  fun _ _ h => (dart_injective T (congrArg Prod.fst h)).1

variable [Fintype V] [Fintype S]

def word (v : V) : List (Token T (S:=S)) :=
  (Finset.univ.filter (fun t => owner T atStub root t=v)).toList

theorem mem_word (v : V) (t : Token T (S:=S)) :
    t∈word T atStub root v ↔ owner T atStub root t=v := by simp [word]

theorem word_nonempty (v : V) : word T atStub root v ≠ [] := by
  have H := (mem_word T atStub root v (marker T v)).mpr rfl
  intro h
  rw [h] at H
  exact List.not_mem_nil H

theorem word_injective : Function.Injective (word T atStub root) := by
  intro v w h
  have H := (mem_word T atStub root v (marker T v)).mpr rfl
  rw [h] at H
  exact (mem_word T atStub root w (marker T v)).mp H

def initial : FaceBook (Token T (S:=S)) :=
  (Finset.univ : Finset V).toList.map (word T atStub root)

def bands : List (Token T (S:=S) × Token T (S:=S)) :=
  (Finset.univ : Finset T.edges).toList.map (bond T)

theorem all_token (t : Token T (S:=S)) : t∈(initial T atStub root).flatten := by
  let v := owner T atStub root t
  exact List.mem_flatten.mpr ⟨word T atStub root v,List.mem_map.mpr ⟨v,by simp,rfl⟩,
    (mem_word T atStub root v t).mpr rfl⟩

omit [Fintype V] [Fintype S] in
theorem band_mem (e : T.edges) : bond T (S:=S) e ∈ bands T (S:=S) := by
  exact List.mem_map.mpr ⟨e,by simp,rfl⟩

theorem book_nonempty : ∀ w∈initial T atStub root, w≠[] := by
  intro w hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact word_nonempty T atStub root v

private theorem flatten_nodup (vs : List V) (hN : vs.Nodup) :
    (vs.map (word T atStub root)).flatten.Nodup := by
  induction vs with
  | nil => simp
  | cons v vs IH =>
    obtain ⟨hv,hr⟩ := List.nodup_cons.mp hN
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _,IH hr,?_⟩
    rintro a ha a' ha' h
    subst a'
    obtain ⟨w,hw,ha'⟩ := List.mem_flatten.mp ha'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact hv (((mem_word T atStub root v a).mp ha).symm.trans
      ((mem_word T atStub root u a).mp ha') ▸ hu)

theorem book_nodup : (initial T atStub root).flatten.Nodup :=
  flatten_nodup T atStub root _ (Finset.nodup_toList _)

theorem tags_of_same_word {a b : Token T (S:=S)} (h : SameWord (initial T atStub root) a b) :
    owner T atStub root a=owner T atStub root b := by
  obtain ⟨w,hw,ha,hb⟩ := h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact ((mem_word T atStub root v a).mp ha).trans ((mem_word T atStub root v b).mp hb).symm

theorem owner_in_same_word (a : Token T (S:=S)) :
    SameWord (initial T atStub root) a (marker T (owner T atStub root a)) := by
  let v := owner T atStub root a
  exact ⟨word T atStub root v,List.mem_map.mpr ⟨v,by simp,rfl⟩,(mem_word T atStub root v a).mpr rfl,
    (mem_word T atStub root v (marker T v)).mpr rfl⟩

omit [Fintype V] [Fintype S] in
private theorem paired_nodup_aux (es : List T.edges) (hN : es.Nodup) :
    (pairedDarts (es.map (bond T (S:=S)))).Nodup := by
  induction es with
  | nil => simp [pairedDarts]
  | cons e es IH =>
    obtain ⟨he,hN⟩ := List.nodup_cons.mp hN
    change (dart T e false :: dart T e true :: pairedDarts (es.map (bond T (S:=S)))).Nodup
    have H (b : Bool) : dart T (S:=S) e b ∉ pairedDarts (es.map (bond T (S:=S))) := by
      intro h
      obtain ⟨p,hp,hB⟩ := List.mem_flatMap.mp h
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
      change dart T e b ∈ [dart T f false,dart T f true] at hB
      rcases List.mem_cons.mp hB with (hB|hB)
      · exact he ((dart_injective T hB).1.symm ▸ hf)
      · exact he ((dart_injective T (List.mem_singleton.mp hB)).1.symm ▸ hf)
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨H true,IH hN⟩⟩
    intro h
    rcases List.mem_cons.mp h with hh|hh
    · exact Bool.noConfusion (dart_injective T hh).2
    · exact H false hh

omit [Fintype V] [Fintype S] in
theorem bands_nodup : (pairedDarts (bands T (S:=S))).Nodup :=
  paired_nodup_aux T _ (Finset.nodup_toList _)

theorem bands_admissible : admissiblePairs (initial T atStub root).flatten (bands T (S:=S)) := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨all_token T atStub root _,all_token T atStub root _,by simp [bond,dart]⟩

def removable (p : Token T (S:=S) × Token T (S:=S)) : Set E :=
  {e | ∃ h : e∈T.edges, bond T (S:=S) ⟨e,h⟩ ≠ p}

def avoidsBond (p : Token T (S:=S) × Token T (S:=S)) (x y : V) : Prop :=
  (G.restrictEdges (removable T p)).Reached x y

theorem initial_acyclic (hG : G.Loopless) : AcyclicBook (initial T atStub root) (bands T (S:=S)) := by
  apply acyclicBook_of_vertex_connectivity _ _ (owner T atStub root) (avoidsBond T)
  · exact fun _ _ h => tags_of_same_word T atStub root h
  · intro p v
    exact Graph.reached_refl _ _
  · intro p u v h
    by_cases hn : u=v
    · subst v
      exact Graph.reached_refl _ _
    · obtain ⟨P⟩ := Graph.reached_path _ h hn
      exact Graph.reached_of_path _ P.reverse
  · exact fun _ _ _ _ h h' => Graph.reached_trans _ h h'
  · intro p q hq hne
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    let j : removable T p := ⟨e.val,e.property,hne⟩
    exact Graph.reached_step _ (e:=j) (.inl rfl)
  · intro p hp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨P⟩ := Graph.reached_path _ h (hG e.val)
    have hP : P.forgetEdges.edges⊆T.edges :=
      fun x hx => (P.forgetEdges_support x hx).choose
    have hh := P.forgetEdges_support e.val (T.noAlternate e.val e.property P.forgetEdges hP)
    exact hh.choose_spec rfl


section Join
variable {A : Type}

private theorem unique_word {fs : FaceBook A} (hN : fs.flatten.Nodup)
    {w z : List A} {a : A} (hw : w∈fs) (hz : z∈fs) (ha : a∈w) (hb : a∈z) : w=z := by
  induction fs with
  | nil => cases hw
  | cons f fs IH =>
    have H : (f ++ fs.flatten).Nodup := hN
    obtain ⟨_,hn,hd⟩ := List.nodup_append.mp H
    rcases List.mem_cons.mp hw with he|hw' <;> rcases List.mem_cons.mp hz with hf|hz'
    · exact he.trans hf.symm
    · exact (hd a (he ▸ ha) a (List.mem_flatten.mpr ⟨z,hz',hb⟩) rfl).elim
    · exact (hd a (hf ▸ hb) a (List.mem_flatten.mpr ⟨w,hw',ha⟩) rfl).elim
    · exact IH hn hw' hz'

private theorem same_trans {fs : FaceBook A} (hN : fs.flatten.Nodup)
    {a b c : A} (h : SameWord fs a b) (h' : SameWord fs b c) : SameWord fs a c := by
  obtain ⟨w,hw,ha,hb⟩ := h
  obtain ⟨z,hz,hb',hc⟩ := h'
  have hj := unique_word hN hw hz hb hb'
  exact ⟨w,hw,ha,hj.symm ▸ hc⟩

private theorem same_symm {fs : FaceBook A} {a b : A} (h : SameWord fs a b) :
    SameWord fs b a := by
  obtain ⟨w,hw,ha,hb⟩ := h
  exact ⟨w,hw,hb,ha⟩

private theorem same_refl {fs : FaceBook A} {a : A} (h : a∈fs.flatten) :
    SameWord fs a a := by
  obtain ⟨w,hw,ha⟩ := List.mem_flatten.mp h
  exact ⟨w,hw,ha,ha⟩

private theorem join_pair_same {fs gs : FaceBook A} {a b : A} (J : VertexJoin a b fs gs) :
    SameWord gs a b := by
  rw [J.merged]
  exact ⟨_,List.mem_cons_self,List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩

private theorem join_preserve_word {fs gs : FaceBook A} {a b : A} (J : VertexJoin a b fs gs)
    {w : List A} (hw : w∈fs) : ∃ v∈gs, ∀ t∈w, t∈v := by
  rw [J.merged]
  rcases List.mem_cons.mp (J.first.extracted.mem_iff.mp hw) with h|h
  · have hh : w=J.first.original := h
    subst w
    refine ⟨_,List.mem_cons_self,?_⟩
    intro t ht
    rcases List.mem_cons.mp (J.first.rotated_perm.mem_iff.mp ht) with rfl|ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  · rcases List.mem_cons.mp (J.second.extracted.mem_iff.mp h) with h|h
    · have hh : w=J.second.original := h
      subst w
      refine ⟨_,List.mem_cons_self,?_⟩
      intro t ht
      rcases List.mem_cons.mp (J.second.rotated_perm.mem_iff.mp ht) with rfl|ht
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ ht)
    · exact ⟨w,List.mem_cons_of_mem _ h,fun _ h => h⟩

private theorem join_preserve_same {fs gs : FaceBook A} {a b x y : A}
    (J : VertexJoin a b fs gs) (h : SameWord fs x y) : SameWord gs x y := by
  obtain ⟨w,hw,hx,hy⟩ := h
  obtain ⟨v,hv,ht⟩ := join_preserve_word J hw
  exact ⟨v,hv,ht _ hx,ht _ hy⟩

private theorem log_preserve_same {fs gs : FaceBook A} {ps : List (A × A)}
    (J : JoinLog fs ps gs) {x y : A} (h : SameWord fs x y) : SameWord gs x y := by
  induction J with
  | nil => exact h
  | cons j _ IH => exact IH (join_preserve_same j h)

private theorem log_pair_same {fs gs : FaceBook A} {ps : List (A × A)}
    (J : JoinLog fs ps gs) {x y : A} (h : (x,y)∈ps) : SameWord gs x y := by
  induction J with
  | nil => cases h
  | @cons fs mid gs a b rest j j' IH =>
    rcases List.mem_cons.mp h with hh|hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact log_preserve_same j' (join_pair_same j)
    · exact IH hh
end Join

private theorem same_marker_along
    {fs : FaceBook (Token T (S:=S))} (J : JoinLog (initial T atStub root) (bands T (S:=S)) fs)
    (hN : fs.flatten.Nodup) {e : T.edges} {x y : V}
    (h : G.Joins e.val x y) : SameWord fs (marker T x) (marker T y) := by
  have B := log_pair_same J (band_mem T (S:=S) e)
  have L := log_preserve_same J (owner_in_same_word T atStub root (dart T e false))
  have R := log_preserve_same J (owner_in_same_word T atStub root (dart T e true))
  have H := same_trans hN (same_symm L) (same_trans hN B R)
  change SameWord fs (marker T (G.ends e.val).1) (marker T (G.ends e.val).2) at H
  rcases h with g|g
  · rw [g] at H
    exact H
  · rw [g] at H
    exact same_symm H

private theorem all_markers_same
    {fs : FaceBook (Token T (S:=S))} (J : JoinLog (initial T atStub root) (bands T (S:=S)) fs)
    (hN : fs.flatten.Nodup) (hA : (initial T atStub root).flatten.Perm fs.flatten)
    (x y : V) : SameWord fs (marker T x) (marker T y) := by
  have hr := same_refl (hA.mem_iff.mp (all_token T atStub root (marker T x)))
  by_cases hn : x=y
  · exact hn ▸ hr
  let P := T.route hn
  have hI (i : Fin (P.length+1)) : SameWord fs (marker T x) (marker T (P.vertex i)) := by
    induction i using Fin.induction with
    | zero => rw [P.first]; exact hr
    | succ i IH =>
      have he := T.route_edges hn ((P.mem_edges _).mpr ⟨i,rfl⟩)
      exact same_trans hN IH (same_marker_along T atStub root J hN (e:=⟨P.edge i,he⟩) (P.adjacent i))
  have H := hI (Fin.last P.length)
  rwa [P.last] at H

theorem all_tokens_same
    {fs : FaceBook (Token T (S:=S))} (J : JoinLog (initial T atStub root) (bands T (S:=S)) fs)
    (hN : fs.flatten.Nodup) (hA : (initial T atStub root).flatten.Perm fs.flatten)
    (a b : Token T (S:=S)) : SameWord fs a b := by
  exact same_trans hN (log_preserve_same J (owner_in_same_word T atStub root a))
    (same_trans hN (all_markers_same T atStub root J hN hA _ _)
      (same_symm (log_preserve_same J (owner_in_same_word T atStub root b))))

theorem native_boundary (hG : G.Loopless) :
    ∃ w : List (Token T (S:=S)), JoinLog (initial T atStub root) (bands T (S:=S)) [w] ∧
      (weave (bands T (S:=S)) (faceArcs (initial T atStub root))).Perm (cycleArcs w) ∧
      (initial T atStub root).flatten.Perm w ∧ w.Nodup ∧ w≠[] ∧
      (initial T atStub root).length=(bands T (S:=S)).length+1 := by
  let fs0 := initial T atStub root
  let ps := bands T (S:=S)
  obtain ⟨fs,J,hArc,hF,hN,hNE,hL⟩ := spool_fresh_forest fs0 fs0 [] ps
    (book_nodup T atStub root) (book_nonempty T atStub root) (bands_admissible T atStub root)
    (fun _ _ h => .vertex h)
    (acyclicBook_fresh fs0 ps (pairedDarts_nodup_pairs ps (bands_nodup T))
      (initial_acyclic T atStub root hG))
  have hw : fs≠[] := by
    intro hh
    have H := hF.mem_iff.mp (all_token T atStub root (rootPort T (S:=S)))
    rw [hh] at H
    exact List.not_mem_nil H
  cases fs with
  | nil => contradiction
  | cons w rest =>
    have hWnonempty : w≠[] := hNE w List.mem_cons_self
    have hr : rest=[] := by
      by_contra hn
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil rest hn
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil w hWnonempty
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil v (hNE v (List.mem_cons_of_mem _ hv))
      obtain ⟨u,hu,ha',hb'⟩ := all_tokens_same T atStub root J hN hF a b
      have hwu := unique_word hN List.mem_cons_self hu ha ha'
      have hvu := unique_word hN (List.mem_cons_of_mem _ hv) hu hb hb'
      have hEq : w=v := hwu.trans hvu.symm
      have hD : (w ++ rest.flatten).Nodup := hN
      exact (List.nodup_append.mp hD).2.2 a ha a
        (List.mem_flatten.mpr ⟨v,hv,hEq ▸ ha⟩) rfl
    subst rest
    refine ⟨w,J,by simpa [faceArcs] using hArc,by simpa using hF,by simpa using hN,hWnonempty,?_⟩
    change fs0.length = 1+ps.length at hL
    change fs0.length=ps.length+1
    omega


def readStub : Token T (S:=S) → Option S
  | .inr (.inr (.inl s)) => some s
  | _ => none

def exposed (w : List (Token T (S:=S))) : List S := w.filterMap (readStub T)

omit [Fintype V] [Fintype S] in
theorem readStub_eq {a : Token T (S:=S)} {s : S} :
    readStub T a=some s ↔ a=stub T s := by
  rcases a with a|(a|(a|a)) <;> simp [readStub,stub]

omit [Fintype V] [Fintype S] in
theorem mem_exposed (w : List (Token T (S:=S))) (s : S) :
    s∈exposed T w ↔ stub T s∈w := by
  unfold exposed
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,h⟩
    exact (readStub_eq T |>.mp h) ▸ ha
  · intro hm
    exact ⟨stub T s,hm,rfl⟩

omit [Fintype V] [Fintype S] in
theorem exposed_nodup (w : List (Token T (S:=S))) (h : w.Nodup) : (exposed T w).Nodup := by
  induction w with
  | nil => simp [exposed]
  | cons a w IH =>
    obtain ⟨hA,hW⟩ := List.nodup_cons.mp h
    cases hh : readStub T a with
    | none => simpa [exposed,List.filterMap_cons,hh] using IH hW
    | some s =>
      change (List.filterMap (readStub T) (a::w)).Nodup
      rw [List.filterMap_cons,hh]
      exact List.nodup_cons.mpr ⟨fun hm => hA ((readStub_eq T |>.mp hh).symm ▸
        (mem_exposed T w s).mp hm),IH hW⟩

/-- Cut the unique tree contour at the actual anchor token. The live
stub exits then give one complete, unshuffled ordered interval. -/
theorem rooted_boundary (hG : G.Loopless) :
    ∃ tail : List (Token T (S:=S)),
      let w := rootPort T (S:=S) :: tail
      (weave (bands T (S:=S)) (faceArcs (initial T atStub root))).Perm (cycleArcs w) ∧
      (initial T atStub root).flatten.Perm w ∧
      w.Nodup ∧ (initial T atStub root).length=(bands T (S:=S)).length+1 ∧
      (exposed T w).Nodup ∧ ∀ s, s∈exposed T w := by
  obtain ⟨w,_,hA,hP,_,_,hSpan⟩ := native_boundary T atStub root hG
  have hm := hP.mem_iff.mp (all_token T atStub root (rootPort T (S:=S)))
  obtain ⟨pre,post,hW⟩ := List.mem_iff_append.mp hm
  let w' := rootPort T (S:=S) :: (post ++ pre)
  have hP' : w.Perm w' := by
    rw [hW]
    exact List.perm_append_comm
  have hArc : (cycleArcs w).Perm (cycleArcs w') := by
    rw [hW]
    exact rotate_prefix_arcs _ _ _
  have hn := (hP.trans hP').nodup_iff.mp (book_nodup T atStub root)
  refine ⟨post ++ pre,hA.trans hArc,hP.trans hP',hn,hSpan,exposed_nodup T w' hn,?_⟩
  intro s
  exact (mem_exposed T w' s).mpr ((hP.trans hP').mem_iff.mp (all_token T atStub root _))



end
end Kuratowski.RootedNotch

