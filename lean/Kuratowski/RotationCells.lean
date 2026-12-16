import RotationRoom
import Kuratowski.BoundaryGeometry

/-! Exact reconstruction of vertex words from the noninterleaving
tree-marker matching of one retained cyclic boundary. -/
namespace Kuratowski.Rotation

variable {α : Type} [DecidableEq α]

def treeMate : List (α × α) → α → α
  | [], x => x
  | (a,b) :: ps, x => treeMate ps (swapDart a b x)

theorem weave_is_treeMate (ps arcs : List (α × α)) :
    weave ps arcs = arcs.map (mapSource (treeMate ps)) := by
  induction ps generalizing arcs with
  | nil => change arcs = arcs.map (mapSource id); rw [mapSource_id,List.map_id]
  | cons p ps ih =>
    rw [weave_cons_pair,ih,List.map_map]
    cases p
    rfl

theorem treeMate_fixed {ps : List (α × α)} {x : α} (h : x ∉ pairedDarts ps) :
    treeMate ps x = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    change x ∉ a :: b :: pairedDarts ps at h
    change treeMate ps (swapDart a b x) = x
    simp only [List.mem_cons,not_or] at h
    rw [swapDart_of_ne _ _ _ h.1 h.2.1, ih h.2.2]

theorem treeMate_left_of_mem {ps : List (α × α)} {a b : α}
    (hD : (pairedDarts ps).Nodup) (h : (a,b) ∈ ps) :
    treeMate ps a = b := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨c,d⟩
    change (c :: d :: pairedDarts ps).Nodup at hD
    have hc := (List.nodup_cons.mp hD).1
    obtain ⟨hd,hR⟩ := List.nodup_cons.mp (List.nodup_cons.mp hD).2
    rcases List.mem_cons.mp h with (he|h)
    · cases he
      simp [treeMate,treeMate_fixed hd]
    · have ha : a ∈ pairedDarts ps := List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩
      change treeMate ps (swapDart c d a) = b
      rw [swapDart_of_ne _ _ _ (fun e : a=c => hc (List.mem_cons_of_mem _ (by simpa only [e] using ha)))
          (fun e : a=d => hd (by simpa only [e] using ha)),ih hR h]

theorem treeMate_right_of_mem {ps : List (α × α)} {a b : α}
    (hD : (pairedDarts ps).Nodup) (h : (a,b) ∈ ps) :
    treeMate ps b = a := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨c,d⟩
    change (c :: d :: pairedDarts ps).Nodup at hD
    have hc := (List.nodup_cons.mp hD).1
    obtain ⟨hd,hR⟩ := List.nodup_cons.mp (List.nodup_cons.mp hD).2
    rcases List.mem_cons.mp h with (he|h)
    · cases he
      have hh : a ∉ pairedDarts ps := fun h => hc (List.mem_cons_of_mem _ h)
      simp [treeMate,treeMate_fixed hh]
    · have hb : b ∈ pairedDarts ps := List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩
      change treeMate ps (swapDart c d b) = a
      rw [swapDart_of_ne _ _ _ (fun e : b=c => hc (List.mem_cons_of_mem _ (by simpa only [e] using hb)))
          (fun e : b=d => hd (by simpa only [e] using hb)),ih hR h]

theorem treeMate_of_chord {ps : List (α × α)} (hD : (pairedDarts ps).Nodup)
    {a b : α} (h : hasChord ps a b) : treeMate ps a = b :=
  h.elim (treeMate_left_of_mem hD) (treeMate_right_of_mem hD)

theorem treeMate_spec {ps : List (α × α)} (hD : (pairedDarts ps).Nodup) (x : α) :
    treeMate ps x = x ∨ hasChord ps x (treeMate ps x) := by
  by_cases hx : x ∈ pairedDarts ps
  · obtain ⟨⟨a,b⟩,hp,hx⟩ := List.mem_flatMap.mp hx
    change x ∈ [a,b] at hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with (rfl|rfl)
    · exact Or.inr (Or.inl (treeMate_left_of_mem hD hp ▸ hp))
    · exact Or.inr (Or.inr (treeMate_right_of_mem hD hp ▸ hp))
  · exact Or.inl (treeMate_fixed hx)

theorem treeMate_involutive {ps : List (α × α)} (hD : (pairedDarts ps).Nodup) :
    Function.Involutive (treeMate ps) := by
  intro x
  rcases treeMate_spec hD x with (hx|hx)
  · calc
      treeMate ps (treeMate ps x) = treeMate ps x := congrArg (treeMate ps) hx
      _ = x := hx
  · exact treeMate_of_chord hD (hx.elim Or.inr Or.inl)

theorem treeMate_mem {ps : List (α × α)} {w : List α}
    (hD : (pairedDarts ps).Nodup) (hp : admissiblePairs w ps) {x : α} (hx : x ∈ w) :
    treeMate ps x ∈ w := by
  rcases treeMate_spec hD x with (h|h)
  · exact h.symm ▸ hx
  · exact h.elim (fun h => (hp _ h).2.1) (fun h => (hp _ h).1)

theorem JoinLog.reverse_arcs {fs gs : FaceBook α} {ps : List (α × α)}
    (J : JoinLog fs ps gs) (hN : fs.flatten.Nodup) :
    (weave ps.reverse (faceArcs gs)).Perm (faceArcs fs) := by
  induction J with
  | nil => exact List.Perm.refl _
  | @cons fs mid gs a b ps j rest ih =>
    have H := j.arc_perm hN
    have hMid := (same_darts_of_src_perm fs mid _ H).nodup_iff.mp hN
    have Hr := (H.symm.map (mapSource (swapDart a b)))
    rw [edge_source_swap_inverse] at Hr
    rw [List.reverse_cons,weave_append]
    exact (weave_preserves_perm [(a,b)] (ih hMid)).trans Hr

theorem JoinLog.reverse_tree {fs gs : FaceBook α} {ps : List (α × α)}
    (J : JoinLog fs ps gs) (hN : fs.flatten.Nodup) (hD : (pairedDarts ps).Nodup) :
    (weave ps (faceArcs gs)).Perm (faceArcs fs) := by
  rw [weave_disjoint_perm (List.reverse_perm ps).symm hD]
  exact J.reverse_arcs hN

omit [DecidableEq α] in
theorem JoinLog.length_sum {fs gs : FaceBook α} {ps : List (α × α)}
    (J : JoinLog fs ps gs) : fs.length = gs.length + ps.length := by
  induction J with
  | nil => simp
  | cons j rest ih => rw [j.length_delta,ih,List.length_cons,Nat.add_assoc]

/-- Every retained tree pair is noninterleaving on the actual joined
boundary: applying the same swaps restores all original vertex words. -/
theorem JoinLog.tree_noninterleaving {fs : FaceBook α} {w : List α}
    {ps : List (α × α)} (J : JoinLog fs ps [w]) (hN : fs.flatten.Nodup)
    (hNE : ∀ s ∈ fs, s ≠ []) (hW : w.Nodup)
    (hD : (pairedDarts ps).Nodup) (hp : admissiblePairs w ps) :
    ¬ interleaves w ps := by
  have H := J.reverse_tree hN hD
  have hc : fs.length = ps.length+1 := by simpa [Nat.add_comm] using J.length_sum
  exact euler₂_noInterleaving w ps fs hW hD hp hN hNE (by simpa [faceArcs] using H) hc

omit [DecidableEq α] in
theorem slotInjective {w : List α} (hw : w.Nodup) :
    Function.Injective (fun i : Fin w.length => w[i]) :=
  fun _ _ h => Fin.ext (hw.getElem_inj_iff.mp h)

omit [DecidableEq α] in
theorem last_or_next_arc (a b : α) (xs : List α) (i : Fin ((a :: xs).length)) :
    ((a :: xs)[i], if h : i.val + 1 < (a :: xs).length then (a :: xs)[i.val+1] else b)
      ∈ pathArcs a xs b := by
  induction xs generalizing a with
  | nil =>
    simp [pathArcs]
  | cons c xs ih =>
    rcases Nat.eq_zero_or_pos i.val with (h|h)
    · have h' : i.val+1 < (a :: c :: xs).length := by simp [h]
      have hA : (a :: c :: xs)[i] = a := by
        change (a :: c :: xs)[i.val] = a
        simp [h]
      rw [dite_eq_left h',hA]
      have hB : (a :: c :: xs)[i.val+1]=c := by simp [h]
      rw [hB]
      exact List.mem_cons_self
    · let j : Fin ((c :: xs).length) := ⟨i.val-1,by
        have := i.isLt
        simp only [List.length_cons] at *
        omega⟩
      have hJ : j.val+1=i.val := by dsimp [j]; omega
      have hA : (a :: c :: xs)[i] = (c :: xs)[j] := by
        change (a :: c :: xs)[i.val] = (c :: xs)[j.val]
        rw [List.getElem_cons,dite_eq_right (by omega : i.val≠0)]
      have hB : i.val+1 < (a :: c :: xs).length ↔ j.val+1 < (c :: xs).length := by
        rw [hJ]
        simp only [List.length_cons]
        omega
      rw [hA]
      by_cases hI : i.val+1 < (a :: c :: xs).length
      · have hk := hB.mp hI
        rw [dite_eq_left hI]
        have he : (a :: c :: xs)[i.val+1]=(c :: xs)[j.val+1] := by
          rw [List.getElem_cons_succ]
          exact congrArg (fun t : Fin (c::xs).length => (c::xs)[t])
            (Fin.ext hJ.symm :
              (⟨i.val,by omega⟩ : Fin (c::xs).length) = ⟨j.val+1,hk⟩)
        rw [he]
        have H := ih c j
        rw [dite_eq_left hk] at H
        exact List.mem_cons_of_mem _ H
      · rw [dite_eq_right hI]
        have H := ih c j
        rw [dite_eq_right (fun h => hI (hB.mpr h))] at H
        exact List.mem_cons_of_mem _ H

omit [DecidableEq α] in
theorem advance_cycle_arc (w : List α) (M : BoundaryCodes.Matching w.length)
    (i : Fin w.length) : (w[i],w[M.advance i]) ∈ cycleArcs w := by
  cases w with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a xs =>
    have H := last_or_next_arc a a xs i
    change (_,_) ∈ pathArcs a xs a
    unfold BoundaryCodes.Matching.advance
    split
    next h => rw [dite_eq_left h] at H; exact H
    next h => rw [dite_eq_right h] at H; exact H

private noncomputable def slot (w : List α) (x : α) (h : x ∈ w) : Fin w.length := by
  classical
  exact ⟨List.idxOf x w,List.idxOf_lt_length_iff.mpr h⟩

private theorem slot_read (w : List α) (x : α) (h : x ∈ w) : w[slot w x h]=x := by
  classical
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)

noncomputable def matching (w : List α) (ps : List (α × α))
    (hW : 0<w.length) (hN : w.Nodup) (hD : (pairedDarts ps).Nodup)
    (hp : admissiblePairs w ps) (hInt : ¬ interleaves w ps) : BoundaryCodes.Matching w.length where
  positive := hW
  mate i := slot w (treeMate ps w[i]) (treeMate_mem hD hp (List.getElem_mem i.isLt))
  twice i := by
    apply slotInjective hN
    simp only [slot_read]
    exact treeMate_involutive hD _
  noninterleaving a c ha hc _ hCross := by
    have H₁ : hasChord ps w[a] w[slot w (treeMate ps w[a])
          (treeMate_mem hD hp (List.getElem_mem a.isLt))] := by
      rw [slot_read]
      rcases treeMate_spec hD w[a] with (hf|hf)
      · have hEq : a=slot w (treeMate ps w[a]) (treeMate_mem hD hp (List.getElem_mem a.isLt)) :=
          slotInjective hN (by simp only [slot_read,hf])
        exact (lt_irrefl a (by simpa only [← hEq] using ha)).elim
      · exact hf
    have H₂ : hasChord ps w[c] w[slot w (treeMate ps w[c])
          (treeMate_mem hD hp (List.getElem_mem c.isLt))] := by
      rw [slot_read]
      rcases treeMate_spec hD w[c] with (hf|hf)
      · have hEq : c=slot w (treeMate ps w[c]) (treeMate_mem hD hp (List.getElem_mem c.isLt)) :=
          slotInjective hN (by simp only [slot_read,hf])
        exact (lt_irrefl c (by simpa only [← hEq] using hc)).elim
      · exact hf
    rcases hCross with (⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩)
    · exact hInt (interleaves_of_four_indices w ps _ _ _ _ h₁ h₂ h₃ H₁ H₂)
    · exact hInt (interleaves_of_four_indices w ps _ _ _ _ h₁ h₂ h₃ H₂ H₁)

theorem matching_mate_read {w : List α} {ps : List (α × α)}
    (hW : 0<w.length) (hN : w.Nodup) (hD : (pairedDarts ps).Nodup)
    (hp : admissiblePairs w ps) (hInt : ¬ interleaves w ps) (i : Fin w.length) :
    w[(matching w ps hW hN hD hp hInt).mate i]=treeMate ps w[i] :=
  slot_read w _ (treeMate_mem hD hp (List.getElem_mem i.isLt))

theorem matching_mate_chord {w : List α} {ps : List (α × α)}
    (hW : 0<w.length) (hN : w.Nodup) (hD : (pairedDarts ps).Nodup)
    (hp : admissiblePairs w ps) (hInt : ¬ interleaves w ps) {i j : Fin w.length}
    (h : hasChord ps w[i] w[j]) : (matching w ps hW hN hD hp hInt).mate i=j :=
  slotInjective hN ((matching_mate_read hW hN hD hp hInt i).trans (treeMate_of_chord hD h))

omit [DecidableEq α] in
theorem JoinLog.words_nonempty {fs gs : FaceBook α} {ps : List (α × α)}
    (J : JoinLog fs ps gs) (hNE : ∀ s ∈ fs, s ≠ []) : ∀ s ∈ gs, s ≠ [] := by
  induction J with
  | nil => exact hNE
  | cons j rest ih => exact ih (j.nonempty_words hNE)

structure RetainedCells (fs : FaceBook α) (w : List α) (ps : List (α × α)) where
  wordNodup : fs.flatten.Nodup
  darts : fs.flatten.Perm w
  mateData : BoundaryCodes.Matching w.length
  readMate : ∀ i : Fin w.length, w[mateData.mate i] = treeMate ps w[i]
  restored : ((cycleArcs w).map (mapSource (treeMate ps))).Perm (faceArcs fs)

noncomputable def RetainedCells.ofJoin {fs : FaceBook α} {w : List α}
    {ps : List (α × α)} (J : JoinLog fs ps [w]) (hN : fs.flatten.Nodup)
    (hNE : ∀ s ∈ fs, s ≠ []) (hD : (pairedDarts ps).Nodup)
    (hp : admissiblePairs fs.flatten ps) : RetainedCells fs w ps := by
  have H := J.reverse_tree hN hD
  rw [weave_is_treeMate] at H
  have R : ((cycleArcs w).map (mapSource (treeMate ps))).Perm (faceArcs fs) := by
    simpa [faceArcs] using H
  have hDarts : fs.flatten.Perm w := by
    have H := (same_darts_of_src_perm [w] fs (treeMate ps) (by simpa [faceArcs] using R)).symm
    simpa using H
  have hw : w.Nodup := hDarts.nodup_iff.mp hN
  have hpos : 0<w.length := List.length_pos_iff.mpr (J.words_nonempty hNE _ (by simp))
  have hap := admissiblePairs_transfer hDarts hp
  have hInt := J.tree_noninterleaving hN hNE hw hD hap
  exact ⟨hN,hDarts,matching w ps hpos hw hD hap hInt,
    matching_mate_read hpos hw hD hap hInt,R⟩

namespace RetainedCells
variable {fs : FaceBook α} {w : List α} {ps : List (α × α)} (T : RetainedCells fs w ps)

include T in
theorem boundaryNodup : w.Nodup := T.darts.nodup_iff.mp T.wordNodup

theorem mate_chord (hD : (pairedDarts ps).Nodup) {i j : Fin w.length}
    (h : hasChord ps w[i] w[j]) : T.mateData.mate i=j :=
  slotInjective T.boundaryNodup ((T.readMate i).trans (treeMate_of_chord hD h))

theorem chord_mate (hD : (pairedDarts ps).Nodup) {i : Fin w.length}
    (h : T.mateData.mate i ≠ i) : hasChord ps w[i] w[T.mateData.mate i] := by
  rw [T.readMate]
  rcases treeMate_spec hD w[i] with (hf|hf)
  · exact (h (slotInjective T.boundaryNodup ((T.readMate i).trans hf))).elim
  · exact hf

theorem step_arc (i : Fin w.length) :
    (w[i],w[T.mateData.step i]) ∈ faceArcs fs := by
  let M := T.mateData
  have H := advance_cycle_arc w M (M.mate i)
  apply T.restored.mem_iff.mp
  apply List.mem_map.mpr
  refine ⟨(w[M.mate i],w[M.advance (M.mate i)]),H,?_⟩
  have Hb : treeMate ps w[M.mate i] = w[i] := by
    rw [← T.readMate (M.mate i)]
    change w[M.mate (M.mate i)]=w[i]
    exact congrArg (fun j : Fin w.length => w[j]) (M.twice i)
  change ((treeMate ps w[M.mate i]),w[M.advance (M.mate i)])=(w[i],w[M.step i])
  rw [Hb]
  rfl

omit [DecidableEq α] in
private theorem source_unique (l : List (α × α)) (h : (l.map Prod.fst).Nodup)
    {a b c : α} (hb : (a,b) ∈ l) (hc : (a,c) ∈ l) : b=c := by
  induction l with
  | nil => cases hb
  | cons p l ih =>
    obtain ⟨hd,hrest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hb with (hb|hb) <;> rcases List.mem_cons.mp hc with (hc|hc)
    · exact congrArg Prod.snd (hb.trans hc.symm)
    · exact (hd (List.mem_map.mpr ⟨(a,c),hc,by change a=p.1; exact congrArg Prod.fst hb⟩)).elim
    · exact (hd (List.mem_map.mpr ⟨(a,b),hb,by change a=p.1; exact congrArg Prod.fst hc⟩)).elim
    · exact ih hrest hb hc

include T in
theorem source_nodup (hD : (pairedDarts ps).Nodup) : ((faceArcs fs).map Prod.fst).Nodup := by
  have H := (T.restored.map Prod.fst).nodup_iff
  apply H.mp
  have he : Prod.fst ∘ mapSource (treeMate ps) =
      treeMate ps ∘ (Prod.fst : α × α → α) := rfl
  rw [List.map_map,he,← List.map_map,map_src_cycleArcs]
  exact T.boundaryNodup.map (treeMate_involutive hD).injective

/-- This is the cyclic order at the reconstructed vertex, not merely
equality of the unordered set of its ports. -/
theorem step_unique (hD : (pairedDarts ps).Nodup) (i : Fin w.length) {a : α}
    (h : (w[i],a) ∈ faceArcs fs) : a=w[T.mateData.step i] :=
  source_unique _ (T.source_nodup hD) h (T.step_arc i)

theorem step_same_word (i : Fin w.length) :
    SameWord fs w[i] w[T.mateData.step i] := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp (T.step_arc i)
  exact ⟨u,hu,(mem_cycleArcs h).1,(mem_cycleArcs h).2⟩

theorem same_cell_iff_same_word (hD : (pairedDarts ps).Nodup) (i j : Fin w.length) :
    T.mateData.Same i j ↔ SameWord fs w[i] w[j] := by
  let M := T.mateData
  constructor
  · intro hm
    obtain ⟨k,hk⟩ := (M.same_iff_reach i j).mp hm
    have hi : w[i] ∈ fs.flatten := T.darts.mem_iff.mpr (List.getElem_mem i.isLt)
    obtain ⟨u,hu,hui⟩ := List.mem_flatten.mp hi
    have H (k : ℕ) : w[M.step^[k] i] ∈ u := by
      induction k with
      | zero => exact hui
      | succ k ih =>
        have he := congrArg (fun j : Fin w.length => w[j]) (Function.iterate_succ_apply' M.step k i)
        exact he.symm ▸ face_mem_closed fs u hu T.wordNodup _ _ (T.step_arc (M.step^[k] i)) ih
    exact ⟨u,hu,hui,(congrArg (fun j : Fin w.length => w[j]) hk) ▸ H k⟩
  · rintro ⟨u,hu,hui,huj⟩
    let P (a : α) : Prop := ∃ k : Fin w.length, w[k]=a ∧ M.Same i k
    have hi : P w[i] := ⟨i,rfl,BoundaryCodes.Matching.Same.refl M i⟩
    have hstep : ∀ a b, (a,b) ∈ cycleArcs u → P a → P b := by
      rintro a b hab ⟨k,hk,hik⟩
      subst a
      have hb := T.step_unique hD k (List.mem_flatMap.mpr ⟨u,hu,hab⟩)
      exact ⟨M.step k,hb.symm,BoundaryCodes.Matching.Same.trans M hik (M.step_same k)⟩
    obtain ⟨k,hk,hik⟩ := close_cycle u w[i] hui hi hstep w[j] huj
    exact slotInjective T.boundaryNodup hk ▸ hik

include T in
theorem owner_exists (i : Fin w.length) : ∃ u ∈ fs, w[i] ∈ u :=
  List.mem_flatten.mp (T.darts.mem_iff.mpr (List.getElem_mem i.isLt))

noncomputable def owner (i : Fin w.length) : List α := Classical.choose (T.owner_exists i)

theorem owner_spec (i : Fin w.length) : T.owner i ∈ fs ∧ w[i] ∈ T.owner i :=
  Classical.choose_spec (T.owner_exists i)

theorem owner_eq_of_mem (i : Fin w.length) {u : List α} (hu : u ∈ fs) (hi : w[i] ∈ u) :
    T.owner i=u :=
  shared_dart_same_face fs (T.owner i) u w[i] T.wordNodup (T.owner_spec i).1 hu (T.owner_spec i).2 hi

theorem owner_surj (hNE : ∀ s ∈ fs, s ≠ []) (u : List α) (hu : u ∈ fs) :
    ∃ i : Fin w.length, T.owner i=u := by
  cases u with
  | nil => exact (hNE _ hu rfl).elim
  | cons a r =>
    have hA := T.darts.mem_iff.mp (List.mem_flatten.mpr ⟨a::r,hu,List.mem_cons_self⟩)
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hA
    exact ⟨⟨i,hi⟩,T.owner_eq_of_mem _ hu (he.symm ▸ List.mem_cons_self)⟩

theorem same_cell_iff_owner (hD : (pairedDarts ps).Nodup) (i j : Fin w.length) :
    T.mateData.Same i j ↔ T.owner i=T.owner j := by
  rw [T.same_cell_iff_same_word hD]
  constructor
  · rintro ⟨u,hu,hi,hj⟩
    exact (T.owner_eq_of_mem _ hu hi).trans (T.owner_eq_of_mem _ hu hj).symm
  · intro he
    exact ⟨T.owner j,(T.owner_spec j).1,he ▸ (T.owner_spec i).2,(T.owner_spec j).2⟩

open Kuratowski.PL Kuratowski.PL.FoldCells
open BoundaryCodes.Matching

theorem sign_eq_iff_same (i j : Fin w.length) :
    T.mateData.sign i=T.mateData.sign j ↔ T.mateData.Same i j := by
  constructor
  · intro h p
    have H := congrFun h p
    unfold sign at H
    by_cases hI : T.mateData.Inside i p <;> by_cases hJ : T.mateData.Inside j p <;> simp_all
  · intro h
    funext p
    by_cases hi : T.mateData.Inside i p
    · simp [sign,hi,(h p).mp hi]
    · have hj : ¬T.mateData.Inside j p := fun hj => hi ((h p).mpr hj)
      simp [sign,hi,hj]

theorem sign_eq_iff_owner (hD : (pairedDarts ps).Nodup) (i j : Fin w.length) :
    T.mateData.sign i=T.mateData.sign j ↔ T.owner i=T.owner j :=
  (T.sign_eq_iff_same i j).trans (T.same_cell_iff_owner hD i j)

theorem live_port (h : w[i] ∉ pairedDarts ps) :
    OpenCell T.mateData.cut (T.mateData.sign i) (port i) := by
  exact T.mateData.live_port_satisfies_code
    (slotInjective T.boundaryNodup ((T.readMate i).trans (treeMate_fixed h)))

/-- The two darts of a tree edge inherit the two endpoint vertex cells.
Their separator midpoint meets both closed cells, and no third cell.
For each dart the adjacent gap after skipping its marker remains in the
same vertex cell (the successor relation in the original cyclic word). -/
theorem marker_placement (hD : (pairedDarts ps).Nodup) (p : T.mateData.Chord) :
    T.owner p.val ≠ T.owner (T.mateData.mate p.val) ∧
    T.owner p.val = T.owner (T.mateData.step p.val) ∧
    T.owner (T.mateData.mate p.val) = T.owner (T.mateData.step (T.mateData.mate p.val)) ∧
    ∀ i : Fin w.length,
      ClosedCell T.mateData.cut (T.mateData.sign i) (T.mateData.joinPort p) ↔
      T.owner i=T.owner p.val ∨ T.owner i=T.owner (T.mateData.mate p.val) := by
  let M := T.mateData
  have H := M.marker_own_codes p
  have hApart : T.owner p.val ≠ T.owner (M.mate p.val) := by
    intro he
    have hf := congrFun ((T.sign_eq_iff_owner hD _ _).mpr he) p
    rw [H.1,H.2] at hf
    exact Bool.noConfusion hf
  refine ⟨hApart,(T.same_cell_iff_owner hD _ _).mp (M.step_same p.val),
    (T.same_cell_iff_owner hD _ _).mp (M.step_same (M.mate p.val)), ?_⟩
  intro i
  constructor
  · intro h
    have Hq (q : M.Chord) (hq : p≠q) : M.sign i q=M.sign p.val q := by
      have hR := h q
      have hS := M.joinPort_strict_other_cuts p q hq
      by_contra hn
      generalize hI : M.sign i q = u at *
      generalize hP : M.sign p.val q = v at *
      cases u <;> cases v <;> simp [Cut.side] at hn hR hS
      all_goals linarith
    rcases Bool.eq_false_or_eq_true (M.sign i p) with (hf|hf)
    · apply Or.inl
      apply (T.sign_eq_iff_owner hD _ _).mp
      funext q
      by_cases hq : p=q
      · subst q
        exact hf.trans H.1.symm
      · exact Hq q hq
    · apply Or.inr
      apply (T.sign_eq_iff_owner hD _ _).mp
      funext q
      by_cases hq : p=q
      · subst q
        exact hf.trans H.2.symm
      · exact (Hq q hq).trans (M.signs_equal_other_marker p q hq)
  · rintro (he|he)
    · rw [(T.sign_eq_iff_owner hD _ _).mpr he]
      exact (M.joinPort_both_cells p).1
    · rw [(T.sign_eq_iff_owner hD _ _).mpr he]
      exact (M.joinPort_both_cells p).2

end RetainedCells
end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.RetainedCells.ofJoin
#print axioms Kuratowski.Rotation.RetainedCells.step_unique
#print axioms Kuratowski.Rotation.RetainedCells.same_cell_iff_owner
#print axioms Kuratowski.Rotation.RetainedCells.owner_surj
#print axioms Kuratowski.Rotation.RetainedCells.live_port
#print axioms Kuratowski.Rotation.RetainedCells.marker_placement

