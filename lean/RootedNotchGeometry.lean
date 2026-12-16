import RootedNotchBook
import Kuratowski.RotationDrawing
import Kuratowski.EndpointSlots

/-! A private notch is a zero-crossing rooted tree with real stubs
ending at distinct, ordered ports of a common free boundary. -/
namespace Kuratowski.RootedNotch
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Rotation PL LabelContraction BoundaryCodes.Matching PL.Fold PL.FoldCells

variable {V E S : Type} {G : Graph V E} (T : TreeData G)
variable (atStub : S → V) (root : V)
variable [Fintype V] [Fintype S]

structure RootedBook where
  tail : List (Token T (S:=S))
  arc_perm : (weave (bands T (S:=S)) (faceArcs (initial T atStub root))).Perm
    (cycleArcs (rootPort T :: tail))
  flat_perm : (initial T atStub root).flatten.Perm (rootPort T :: tail)
  span : (initial T atStub root).length=(bands T (S:=S)).length+1

def fromTree (hG : G.Loopless) : RootedBook T atStub root :=
  ⟨(rooted_boundary T atStub root hG).choose,
   (rooted_boundary T atStub root hG).choose_spec.1,
   (rooted_boundary T atStub root hG).choose_spec.2.1,
   (rooted_boundary T atStub root hG).choose_spec.2.2.2.1⟩

namespace RootedBook
variable {T atStub root} (B : RootedBook T atStub root)

def boundary : List (Token T (S:=S)) := rootPort T :: B.tail

theorem nodup : B.boundary.Nodup := B.flat_perm.nodup_iff.mp (book_nodup T atStub root)
theorem all_mem (a : Token T (S:=S)) : a∈B.boundary := B.flat_perm.mem_iff.mp (all_token T atStub root a)

def cellData : RetainedCells (initial T atStub root) B.boundary (bands T (S:=S)) := by
  let ps := bands T (S:=S)
  let fs := initial T atStub root
  have hN := book_nodup T atStub root
  have hD : (pairedDarts ps).Nodup := bands_nodup T
  have hp := bands_admissible T atStub root
  have hI := existing_boundary_tree_separators fs ps B.boundary hN (book_nonempty T atStub root) hD hp
    B.span B.arc_perm B.flat_perm
  have hm := admissiblePairs_transfer B.flat_perm hp
  have hL : 0<B.boundary.length := by simp [boundary]
  have hR := (weave_preserves_perm ps B.arc_perm).symm
  rw [weave_disjoint_inverse ps (faceArcs fs) hD,weave_is_treeMate] at hR
  exact ⟨hN,B.flat_perm,matching B.boundary ps hL B.nodup hD hm hI,
    matching_mate_read hL B.nodup hD hm hI,hR⟩

def slot (a : Token T (S:=S)) : Fin B.boundary.length :=
  ⟨B.boundary.idxOf a,List.idxOf_lt_length_iff.mpr (B.all_mem a)⟩

@[simp] theorem read_slot (a : Token T (S:=S)) : B.boundary[B.slot a]=a :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (B.all_mem a))

theorem slot_inj : Function.Injective B.slot := by
  intro a b h
  have H := congrArg (fun i : Fin B.boundary.length => B.boundary[i]) h
  simpa only [B.read_slot] using H

@[simp] theorem slot_root : (B.slot (rootPort T (S:=S))).val=0 := by
  simp [slot,boundary]

def graphData : GraphDarts G T.edges (initial T atStub root) (bands T (S:=S)) [] where
  word := word T atStub root
  word_mem := fun v => List.mem_map.mpr ⟨v,by simp,rfl⟩
  word_inj := word_injective T atStub root
  darts := bond T
  left_mem := fun e => (mem_word T atStub root _ _).mpr rfl
  right_mem := fun e => (mem_word T atStub root _ _).mpr rfl
  ribbon := fun e => Or.inl (List.mem_append_left _ (band_mem T (S:=S) e))
  unique := by
    intro e f hef a he hf
    rcases he with he|he <;> rcases hf with hf|hf <;> exact hef (dart_injective T (he.symm.trans hf)).1

theorem full_admissible :
    admissiblePairs (initial T atStub root).flatten (bands T (S:=S) ++ []) := by
  simpa using bands_admissible T atStub root

omit [Fintype V] [Fintype S] in
theorem full_bands_nodup : (pairedDarts (bands T (S:=S) ++ [])).Nodup := by
  simpa using bands_nodup T

theorem no_chords : ¬ interleaves B.boundary [] := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
  rcases h with h|h <;> exact List.not_mem_nil h

def treeDrawing (hG : G.Loopless) : Drawing G T.edges :=
  ((graphData (T:=T) (atStub:=atStub) (root:=root))).concreteDrawing B.cellData (book_nonempty T atStub root)
    (full_admissible (T:=T) (atStub:=atStub) (root:=root)) (full_bands_nodup (T:=T) (S:=S)) hG B.no_chords

theorem treeDrawing_zero (hG : G.Loopless) : (B.treeDrawing hG).crossings=0 := rfl

abbrev Live := S ⊕ Unit

def liveToken (T : TreeData G) : Live (S:=S) → Token T (S:=S)
  | .inl s => stub T s
  | .inr _ => rootPort T

def liveOwner (atStub : S → V) (root : V) : Live (S:=S) → V
  | .inl s => atStub s
  | .inr _ => root

omit [Fintype V] [Fintype S] in
theorem liveToken_inj (T : TreeData G) : Function.Injective (liveToken (S:=S) T) := by
  rintro (a|⟨⟩) (b|⟨⟩) h <;> simp [liveToken,stub,rootPort] at h ⊢
  exact h

omit [Fintype V] [Fintype S] in
theorem liveToken_not_band (T : TreeData G) (p : Live (S:=S)) :
    liveToken T p ∉ pairedDarts (bands T (S:=S)) := by
  intro h
  obtain ⟨q,hq,hl⟩ := List.mem_flatMap.mp h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
  rcases p with p|p <;> simp [bond,dart,stub,rootPort,liveToken] at hl

def liveSlot (p : Live (S:=S)) : Fin B.boundary.length := B.slot (liveToken T p)

theorem liveSlot_inj : Function.Injective B.liveSlot :=
  fun _ _ h => liveToken_inj T (B.slot_inj h)

theorem fixed_mate (p : Live (S:=S)) : B.cellData.mateData.mate (B.liveSlot p)=B.liveSlot p := by
  apply slotInjective B.nodup
  exact (B.cellData.readMate _).trans (treeMate_fixed (by rw [liveSlot,B.read_slot];exact liveToken_not_band T p))

def livePoint (p : Live (S:=S)) : Plane := port (B.liveSlot p)
def liveArc (p : Live (S:=S)) : Arc := B.cellData.mateData.placed.outwardFolded (B.liveSlot p)

theorem livePoint_inj : Function.Injective B.livePoint :=
  fun _ _ h => B.liveSlot_inj (port_inj h)

theorem livePoint_boundary (p : Live (S:=S)) :
    (B.livePoint p).2=chain (hullSize B.boundary.length) (B.livePoint p).1 :=
  live_on_chain (B.liveSlot p)

theorem live_end (p : Live (S:=S)) : (B.liveArc p).point oneT=B.livePoint p := by
  rw [liveArc,Placed.outwardFolded_end,Placed.live_port_fixed _ (B.fixed_mate p)]
  rfl

theorem live_start (hG : G.Loopless) (p : Live (S:=S)) :
    (B.liveArc p).point zeroT=(B.treeDrawing hG).curves.place (liveOwner atStub root p) := by
  rw [liveArc,Placed.outwardFolded_start]
  change B.cellData.mateData.placed.vertex (B.liveSlot p) =
    B.cellData.mateData.placed.vertex ((graphData (T:=T) (atStub:=atStub) (root:=root)).vertexSlot B.cellData
      (book_nonempty T atStub root) (liveOwner atStub root p))
  apply (Placed.vertex_eq_iff _ _ _).mpr
  apply (B.cellData.sign_eq_iff_owner (bands_nodup T) _ _).mpr
  rw [(graphData (T:=T) (atStub:=atStub) (root:=root)).vertexSlot_owner B.cellData (book_nonempty T atStub root)]
  apply B.cellData.owner_eq_of_mem _ ((graphData (T:=T) (atStub:=atStub) (root:=root)).word_mem _)
  rw [liveSlot,B.read_slot]
  apply (mem_word T atStub root _ _).mpr
  cases p <;> rfl

theorem live_interior_below (p : Live (S:=S)) {t : UnitInterval} (ht : t≠oneT) :
    let x := (B.liveArc p).point t
    x.2<chain (hullSize B.boundary.length) x.1 :=
  Placed.outwardFolded_strict B.cellData.mateData.placed _ ht

theorem live_disjoint (p q : Live (S:=S)) (h : p≠q) {x : Plane}
    (hp : (B.liveArc p).interiorContains x) (hq : (B.liveArc q).interiorContains x) : False := by
  obtain ⟨s,hs,hs',hP⟩ := hp
  obtain ⟨t,ht,ht',hQ⟩ := hq
  have hn := fun k => h (B.liveSlot_inj k)
  rw [liveArc,Placed.outwardFolded_point] at hP hQ
  rcases Placed.folded_spokes_meet B.cellData.mateData.placed hn s.property.1 s.property.2
    t.property.1 t.property.2 (hP.trans hQ.symm) with h0|h1
  · exact (ne_of_gt hs) (Subtype.ext h0.2.1)
  · exact (ne_of_lt hs') (Subtype.ext h1.2.1)

theorem live_avoids_vertices (hG : G.Loopless) (p : Live (S:=S)) (v : V) :
    ¬ (B.liveArc p).interiorContains ((B.treeDrawing hG).curves.place v) := by
  rintro ⟨t,ht,_,he⟩
  rw [liveArc,Placed.outwardFolded_point] at he
  exact (Placed.folded_spoke_no_vertex B.cellData.mateData.placed _ _ ht t.property.2) he


theorem live_tree_disjoint (hG : G.Loopless) (p : Live (S:=S)) (e : T.edges) {x : Plane}
    (hP : (B.liveArc p).interiorContains x) (hE : ((B.treeDrawing hG).curves.arc e).interiorContains x) : False := by
  let d := graphData (T:=T) (atStub:=atStub) (root:=root)
  let hp := full_admissible (T:=T) (atStub:=atStub) (root:=root)
  let hD := full_bands_nodup (T:=T) (S:=S)
  let r := d.recipe B.cellData hp hD hG e
  have hh : (r.arc B.cellData.mateData.placed).interiorContains x :=
    (d.actualArc_interior B.cellData hp hD hG e x).mp hE
  rcases r.interior_split B.cellData.mateData.placed hh with h|h
  · obtain ⟨j,t,hj,ht,ht',hJ⟩ := h
    obtain ⟨s,hs,hs',hS⟩ := hP
    have hn : B.liveSlot p≠j := by
      intro H
      have h := d.recipe_hasSlot B.cellData hp hD hG e hj
      rw [←H,liveSlot,B.read_slot] at h
      rcases h with h|h
      · exact liveToken_not_band T p (List.mem_flatMap.mpr ⟨bond T e,band_mem T e,List.mem_cons.mpr (.inl h)⟩)
      · exact liveToken_not_band T p (List.mem_flatMap.mpr ⟨bond T e,band_mem T e,List.mem_cons_of_mem _ (List.mem_singleton.mpr h)⟩)
    rw [liveArc,Placed.outwardFolded_point] at hS
    rcases Placed.folded_spokes_meet B.cellData.mateData.placed hn s.property.1 s.property.2
      ht.le ht' (hS.trans hJ.symm) with h0|h1
    · exact (ne_of_gt hs) (Subtype.ext h0.2.1)
    · exact (ne_of_lt hs') (Subtype.ext h1.2.1)
  · obtain ⟨a,ha⟩ := r.cap_has_slots h
    have h := d.recipe_caps B.cellData hp hD hG e ha
    rcases h with h|h <;> exact List.not_mem_nil h

theorem tree_strict_below (hG : G.Loopless) (e : T.edges) (t : UnitInterval) :
    let x := ((B.treeDrawing hG).curves.arc e).point t
    x.2<chain (hullSize B.boundary.length) x.1 := by
  let d := graphData (T:=T) (atStub:=atStub) (root:=root)
  let hp := full_admissible (T:=T) (atStub:=atStub) (root:=root)
  let hD := full_bands_nodup (T:=T) (S:=S)
  have he : ∃ p : B.cellData.mateData.Chord,
      d.recipe B.cellData hp hD hG e = BoundaryCodes.Matching.WireRecipe.tree p := by
    cases hh : d.recipe B.cellData hp hD hG e with
    | tree p => exact ⟨p,rfl⟩
    | residual i j hlt hi hj hdiff =>
      have H : (d.recipe B.cellData hp hD hG e).capSlots=some ⟨(i,j),hlt⟩ := by rw [hh];rfl
      rcases d.recipe_caps B.cellData hp hD hG e H with h|h <;> exact (List.not_mem_nil h).elim
  obtain ⟨p,hp'⟩ := he
  change let x := (d.actualArc B.cellData hp hD hG e).point t
         x.2 < chain (hullSize B.boundary.length) x.1
  unfold GraphDarts.actualArc
  dsimp only
  rw [hp']
  split
  · exact Placed.treeArc_whole_below B.cellData.mateData.placed p t
  · exact Placed.treeArc_whole_below B.cellData.mateData.placed p _

theorem live_port_first_order (p q : Live (S:=S)) (h : B.liveSlot p < B.liveSlot q) :
    (B.livePoint p).1<(B.livePoint q).1 :=
  WireRecipe.portX_ordered h

theorem root_before_stubs (s : S) :
    (B.livePoint (.inr ())).1 < (B.livePoint (.inl s)).1 := by
  apply B.live_port_first_order
  have hn := fun h => (by simp : (.inr () : Live (S:=S)) ≠ .inl s) (B.liveSlot_inj h)
  have hl : (B.liveSlot (.inr ())).val=0 := B.slot_root
  change (B.liveSlot (.inr ())).val < (B.liveSlot (.inl s)).val
  have hnv : (B.liveSlot (.inl s)).val ≠ 0 := fun h => hn (Fin.ext (hl.trans h.symm))
  exact hl.symm ▸ Nat.pos_of_ne_zero hnv


omit [Fintype V] [Fintype S] in
theorem exposed_rank_order (w : List (Token T (S:=S))) {s t : S} (hne : s≠t) :
    EndpointSlots.rank (exposed T w) s < EndpointSlots.rank (exposed T w) t ↔
      EndpointSlots.rank w (stub T s) < EndpointSlots.rank w (stub T t) := by
  induction w with
  | nil => simp [EndpointSlots.rank,exposed]
  | cons a w IH =>
    cases h : readStub T a with
    | none =>
      have hs : a≠stub T s := by intro hh; subst a; contradiction
      have ht : a≠stub T t := by intro hh; subst a; contradiction
      simpa [EndpointSlots.rank,exposed,List.idxOf_cons,List.filterMap_cons,h,hs,ht,hs.symm,ht.symm] using IH
    | some q =>
      have hA := (readStub_eq T).mp h
      rw [hA] at h ⊢
      by_cases hs : q=s
      · subst q
        simp [EndpointSlots.rank,exposed,readStub,stub,hne]
      · by_cases ht : q=t
        · subst q
          simp [EndpointSlots.rank,exposed,readStub,stub,hne.symm]
        · simpa [EndpointSlots.rank,exposed,readStub,stub,hs,ht] using IH

def listContour : List S → EndpointSlots.Contour S
  | [] => .empty
  | s::r => .join (.leaf s) (listContour r)

omit [Fintype S] in
theorem listContour_leaves (xs : List S) : (listContour xs).leaves = xs := by
  induction xs with
  | nil => rfl
  | cons a b IH => simp [listContour,EndpointSlots.Contour.leaves,IH]

def endpointContour : EndpointSlots.Contour S :=
  listContour (exposed T B.boundary)

theorem endpointContour_exact :
    (B.endpointContour.leaves).Nodup ∧ ∀ s, s∈B.endpointContour.leaves := by
  rw [endpointContour,listContour_leaves]
  exact ⟨exposed_nodup T _ B.nodup,fun s => (mem_exposed T _ s).mpr (B.all_mem _)⟩

theorem endpointContour_geometry (s t : S) (h : s≠t) :
    EndpointSlots.rank B.endpointContour.leaves s < EndpointSlots.rank B.endpointContour.leaves t ↔
      (B.livePoint (.inl s)).1<(B.livePoint (.inl t)).1 := by
  rw [endpointContour,listContour_leaves,exposed_rank_order _ h]
  change B.liveSlot (.inl s) < B.liveSlot (.inl t) ↔
    WireRecipe.portX (B.liveSlot (.inl s)) < WireRecipe.portX (B.liveSlot (.inl t))
  exact WireRecipe.portX_ordered.lt_iff_lt.symm





end RootedBook

end
end Kuratowski.RootedNotch

