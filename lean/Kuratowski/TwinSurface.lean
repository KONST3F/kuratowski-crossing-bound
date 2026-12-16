import Kuratowski.TwinOrientation

/-! A connected spherical rotation without a distinguished tree.
Row order and the cyclic starting point at each vertex are immaterial.
This interface retains dummy ribbons and unpaired auxiliary slots. -/
namespace Kuratowski.Twin
open Rotation SpanningExtraction
open scoped Classical
noncomputable section

variable {α β : Type}

theorem paired_iff {R : List (α×α)} {x : α} : x∈pairedDarts R ↔ ∃ y,hasChord R x y := by
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hp,h⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨b,Or.inl hp⟩
    · exact ⟨a,Or.inr hp⟩
  · rintro ⟨y,h|h⟩
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem reach_map {W : FaceBook α} {R : List (α×α)} {U : FaceBook β} {P : List (β×β)}
    (f : α→β) (v : ∀ a b,SameWord W a b → ForestReach U P (f a) (f b))
    (e : ∀ a b,(a,b)∈R → ForestReach U P (f a) (f b))
    {x y : α} (h : ForestReach W R x y) : ForestReach U P (f x) (f y) := by
  induction h with
  | refl _ => exact .refl _
  | vertex hs => exact v _ _ hs
  | edge he => exact e _ _ he
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

private theorem logged {W U S : FaceBook α} {T A : List (α×α)}
    (h : JoinLog W T U) (same : ∀ x y,SameWord W x y → ForestReach S A x y)
    (incl : T⊆A) : ∀ x y,SameWord U x y → ForestReach S A x y := by
  induction h with
  | nil => exact same
  | @cons _ _ _ a b _ j _ ih =>
    refine ih ?_ (fun _ hx => incl (List.mem_cons_of_mem _ hx))
    intro x y he
    apply ForestReach.mono _ (j.sameWord_reaches A same x y he)
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h'
    · exact incl List.mem_cons_self
    · exact h'

private theorem cyc_perm {w z : List α} (h : w ~r z) : (cycleArcs w).Perm (cycleArcs z) := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  conv_lhs => rw [← List.take_append_drop n w]
  cases w.drop n with
  | nil => simp
  | cons a r => exact rotate_prefix_arcs _ _ _

private theorem rot_data {U W : FaceBook α} (hr : List.Forall₂ List.IsRotated U W) :
    U.flatten.Perm W.flatten ∧ (faceArcs U).Perm (faceArcs W) ∧
    (∀ x y, SameWord U x y → SameWord W x y) ∧
    ((∀ w∈U,w≠[]) → ∀ w∈W,w≠[]) := by
  induction hr with
  | nil => simp [SameWord]
  | @cons u w us ws h _ ih =>
    refine ⟨h.perm.append ih.1,(cyc_perm h).append ih.2.1,?_,?_⟩
    · rintro x y ⟨r,hr,hx,hy⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨_,List.mem_cons_self,h.mem_iff.mp hx,h.mem_iff.mp hy⟩
      obtain ⟨r',hr',hx',hy'⟩ := ih.2.2.1 x y ⟨r,hr,hx,hy⟩
      exact ⟨_,List.mem_cons_of_mem _ hr',hx',hy'⟩
    · intro hh r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact fun he => hh _ List.mem_cons_self (List.isRotated_nil_iff.mp (he ▸ h))
      exact ih.2.2.2 (fun _ hu => hh _ (List.mem_cons_of_mem _ hu)) _ hr

def Align (W U : FaceBook α) :=
  ∃ L : FaceBook α,W.Perm L ∧ List.Forall₂ List.IsRotated L U

theorem Align.data {W U : FaceBook α} (a : Align W U) :
    W.flatten.Perm U.flatten ∧ (faceArcs W).Perm (faceArcs U) ∧ W.length=U.length ∧
    (∀ x y, SameWord W x y → SameWord U x y) ∧
    ((∀ w∈W,w≠[]) → ∀ w∈U,w≠[]) := by
  obtain ⟨L,hp,hr⟩ := a
  obtain ⟨hf,ha,hs,hn⟩ := rot_data hr
  refine ⟨hp.flatten.trans hf,(hp.flatMap_right _).trans ha,
    hp.length_eq.trans hr.length_eq,?_,fun h => hn (fun w hw => h w (hp.mem_iff.mpr hw))⟩
  rintro x y ⟨w,hw,hx,hy⟩
  exact hs x y ⟨_,hp.mem_iff.mp hw,hx,hy⟩

theorem Align.symm_same {W U : FaceBook α} (a : Align W U) {x y : α}
    (h : SameWord U x y) : SameWord W x y := by
  obtain ⟨L,hp,hr⟩ := a
  have hh : List.Forall₂ List.IsRotated U L := by
    clear hp h
    induction hr with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.symm ih
  obtain ⟨w,hw,hx,hy⟩ := (rot_data hh).2.2.1 x y h
  exact ⟨w,hp.mem_iff.mpr hw,hx,hy⟩

variable [DecidableEq α] {W U : FaceBook α} {R T C : List (α×α)}

structure Surface (W : FaceBook α) (R : List (α×α)) : Prop where
  nd : W.flatten.Nodup
  nonempty : W≠[]
  words : ∀ w∈W,w≠[]
  unique : (pairedDarts R).Nodup
  valid : admissiblePairs W.flatten R
  conn : Connected W R
  sphere : ∃ F : FaceBook α, (∀ f∈F,f≠[]) ∧
    ((faceArcs W).map (mapSource (treeMate R))).Perm (faceArcs F) ∧
    F.length+W.length=R.length+2

theorem ofBook (Q : EulerBook W T C) : Surface W (T++C) := by
  have hD : (pairedDarts T).Nodup := (List.nodup_append.mp
    (by simpa only [pairedDarts,List.flatMap_append] using Q.ribbons_nodup :
      (pairedDarts T++pairedDarts C).Nodup)).1
  obtain ⟨L,hJ,_,hp,_,_⟩ := spanning_tree_boundary W T Q.wordNodup Q.words_nonempty hD
    (fun p h => Q.ends_admissible p (List.mem_append_left _ h)) Q.cycle_free_tree Q.spanning_count
  have hs := Q.spanning_count
  refine ⟨Q.wordNodup,fun h => by rw [h,List.length_nil] at hs; omega,Q.words_nonempty,
    Q.ribbons_nodup,Q.ends_admissible,?_,Q.faces,Q.faces_nonempty,?_,Q.euler_two⟩
  · intro a ha b hb
    exact logged hJ (fun _ _ h => .vertex h) (List.subset_append_left _ _) a b
      ⟨_,List.mem_cons_self,hp.mem_iff.mp ha,hp.mem_iff.mp hb⟩
  · rw [← weave_is_treeMate]; exact Q.successor_rel

theorem Surface.align (P : Surface W R) (a : Align W U) : Surface U R := by
  obtain ⟨hf,ha,hl,hs,hw⟩ := a.data
  obtain ⟨F,hn,he,hc⟩ := P.sphere
  refine ⟨hf.nodup_iff.mp P.nd,fun h => P.nonempty (List.eq_nil_of_length_eq_zero (by rw [hl,h];rfl)),
    hw P.words,P.unique,admissiblePairs_transfer hf P.valid,?_,F,hn,
    (ha.symm.map _).trans he,by rwa [←hl]⟩
  intro x hx y hy
  exact reach_map id (fun _ _ h => .vertex (hs _ _ h)) (fun _ _ h => .edge h)
    (P.conn x (hf.mem_iff.mpr hx) y (hf.mem_iff.mpr hy))

theorem Surface.spanning (P : Surface W R) :
    ∃ T C,(T++C).Perm R ∧ Nonempty (EulerBook W T C) := by
  obtain ⟨T,C,hp,hA,hL⟩ := spanning_ribbons W R P.nonempty P.nd P.words P.unique P.valid P.conn
  have hD := (hp.flatMap_right (fun p : α×α => [p.1,p.2])).nodup_iff.mpr P.unique
  obtain ⟨F,hn,he,hc⟩ := P.sphere
  exact ⟨T,C,hp,⟨{
    wordNodup := P.nd
    words_nonempty := P.words
    ribbons_nodup := hD
    ends_admissible := fun p h => P.valid p (hp.mem_iff.mp h)
    cycle_free_tree := hA
    spanning_count := hL
    faces := F
    faces_nodup := (same_darts_of_src_perm _ _ _ he).nodup_iff.mp P.nd
    faces_nonempty := hn
    successor_rel := by rw [weave_disjoint_perm hp hD,weave_is_treeMate]; exact he
    euler_two := by rw [hp.length_eq,hc]
  }⟩⟩

#print axioms Surface.spanning
end
end Kuratowski.Twin
