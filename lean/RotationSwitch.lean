import Std

/-! Cyclic successor words and purely finite ribbon surgery. No claim about
surfaces or geometric realizations is used. Darts of inactive ribbons may stay
in the cyclic words; their opposite involution fixes them. -/
namespace Kuratowski.Rotation

variable {α : Type}

/-- Directed arcs from `a` through the intermediate list to `b`. -/
def pathArcs (a : α) : List α → α → List (α × α)
  | [], b => [(a,b)]
  | x :: xs, b => (a,x) :: pathArcs x xs b

def cycleArcs : List α → List (α × α)
  | [] => []
  | a :: xs => pathArcs a xs a

def faceArcs (fs : List (List α)) : List (α × α) := fs.flatMap cycleArcs

def mapSource (s : α → α) (e : α × α) : α × α := (s e.1, e.2)

theorem pathArcs_break (a b c : α) (l r : List α) :
    pathArcs a (l ++ b :: r) c = pathArcs a l b ++ pathArcs b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, pathArcs, List.cons_append, ih]

theorem rotate_words_arcs (a b : α) (l r : List α) :
    (cycleArcs (a :: (l ++ b :: r))).Perm (cycleArcs (b :: (r ++ a :: l))) := by
  simp only [cycleArcs, pathArcs_break]
  exact List.perm_append_comm

theorem rotate_prefix_arcs (a : α) (l r : List α) :
    (cycleArcs (l ++ a :: r)).Perm (cycleArcs (a :: (r ++ l))) := by
  cases l with
  | nil => simp
  | cons b l => exact rotate_words_arcs b a l r

theorem mapSource_pathArcs (s : α → α) (a b : α) (xs : List α)
    (hf : ∀ x ∈ xs, s x = x) :
    (pathArcs a xs b).map (mapSource s) = pathArcs (s a) xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have hx : s x = x := hf x List.mem_cons_self
    have H := ih x (fun y hy => hf y (List.mem_cons_of_mem x hy))
    simp only [pathArcs, List.map_cons, mapSource, H, hx]

variable [DecidableEq α]

def swapDart (a b x : α) : α := if x = a then b else if x = b then a else x

@[simp] theorem swapDart_left (a b : α) : swapDart a b a = b := by
  simp [swapDart]

@[simp] theorem swapDart_right (a b : α) : swapDart a b b = a := by
  by_cases h : a = b
  · subst b
    simp
  · simp [swapDart, Ne.symm h]

@[simp] theorem swapDart_of_ne (a b x : α) (ha : x ≠ a) (hb : x ≠ b) :
    swapDart a b x = x := by
  simp [swapDart, ha, hb]

@[simp] theorem swapDart_involutive (a b x : α) :
    swapDart a b (swapDart a b x) = x := by
  by_cases h : x = a
  · subst x
    simp
  · by_cases h' : x = b
    · subst x
      simp
    · simp [swapDart, h, h']

def avoids (a b : α) (xs : List α) : Prop := ∀ x ∈ xs, x ≠ a ∧ x ≠ b

theorem swap_pathArcs (a b u v : α) (xs : List α) (hs : avoids a b xs) :
    (pathArcs u xs v).map (mapSource (swapDart a b)) =
      pathArcs (swapDart a b u) xs v :=
  mapSource_pathArcs _ _ _ _ fun x hx => swapDart_of_ne a b x (hs x hx).1 (hs x hx).2

/-- Transposing the two outgoing successors in one face splits the face. -/
theorem split_face (a b : α) (l r : List α)
    (hl : avoids a b l) (hr : avoids a b r) :
    ((cycleArcs (a :: (l ++ b :: r))).map (mapSource (swapDart a b))).Perm
      (faceArcs [a :: r,b :: l]) := by
  simp only [cycleArcs, pathArcs_break, List.map_append, swap_pathArcs _ _ _ _ _ hl,
    swap_pathArcs _ _ _ _ _ hr, swapDart_left, swapDart_right, faceArcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.perm_append_comm

/-- Transposing the outgoing successors in two distinct faces joins them. -/
theorem join_faces (a b : α) (l r : List α)
    (hl : avoids a b l) (hr : avoids a b r) :
    ((faceArcs [a :: l,b :: r]).map (mapSource (swapDart a b))).Perm
      (cycleArcs (a :: (r ++ b :: l))) := by
  simp only [faceArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, cycleArcs,
    pathArcs_break, List.map_append, swap_pathArcs _ _ _ _ _ hl,
    swap_pathArcs _ _ _ _ _ hr, swapDart_left, swapDart_right]
  exact List.perm_append_comm

theorem swap_faceArcs_unchanged (a b : α) (fs : List (List α))
    (hf : ∀ s ∈ fs, avoids a b s) :
    (faceArcs fs).map (mapSource (swapDart a b)) = faceArcs fs := by
  induction fs with
  | nil => rfl
  | cons s fs ih =>
    have hs := hf s List.mem_cons_self
    have hrest := ih (fun w hw => hf w (List.mem_cons_of_mem s hw))
    cases s with
    | nil => simpa [faceArcs, cycleArcs] using hrest
    | cons x xs =>
      have hxf := hs x List.mem_cons_self
      have hxs : avoids a b xs := fun y hy => hs y (List.mem_cons_of_mem x hy)
      simp only [faceArcs, List.flatMap_cons, List.map_append, cycleArcs] at hrest ⊢
      rw [swap_pathArcs _ _ _ _ _ hxs, swapDart_of_ne _ _ _ hxf.1 hxf.2, hrest]

/-- Cyclically consecutive four active darts, with arbitrary inactive
intermediate strings, retain exactly one face after the two interleaving
ribbons (ac,bd) are installed. This is a face-word identity, not an
assumption about embeddings. -/
theorem interleaving_two_chord_minor (a b c d : α) (A B C D : List α)
    (haB : a ≠ b) (haD : a ≠ d) (hcB : c ≠ b) (hcD : c ≠ d)
    (hbA : b ≠ a) (hbC : b ≠ c) (hdA : d ≠ a) (hdC : d ≠ c)
    (hAC : ∀ xs ∈ [A,B,C,D], avoids a c xs)
    (hBD : ∀ xs ∈ [A,B,C,D], avoids b d xs) :
    (List.map (mapSource (swapDart b d))
      (List.map (mapSource (swapDart a c))
        (cycleArcs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D))))))).Perm
      (cycleArcs (a :: (C ++ d :: (B ++ c :: (A ++ b :: D))))) := by
  have ha := hAC A (by simp)
  have hb := hAC B (by simp)
  have hc := hAC C (by simp)
  have hd := hAC D (by simp)
  have ha' := hBD A (by simp)
  have hb' := hBD B (by simp)
  have hc' := hBD C (by simp)
  have hd' := hBD D (by simp)
  simp only [cycleArcs, pathArcs_break, List.map_append,
    swap_pathArcs _ _ _ _ _ ha, swap_pathArcs _ _ _ _ _ hb,
    swap_pathArcs _ _ _ _ _ hc, swap_pathArcs _ _ _ _ _ hd,
    swap_pathArcs _ _ _ _ _ ha', swap_pathArcs _ _ _ _ _ hb',
    swap_pathArcs _ _ _ _ _ hc', swap_pathArcs _ _ _ _ _ hd',
    swapDart_left, swapDart_right,
    swapDart_of_ne _ _ _ haB haD, swapDart_of_ne _ _ _ hcB hcD,
    swapDart_of_ne _ _ _ hbA hbC, swapDart_of_ne _ _ _ hdA hdC]
  let X := pathArcs c A b
  let Y := pathArcs d B c
  let Z := pathArcs a C d
  let W := pathArcs b D a
  change (X ++ (Y ++ (Z ++ W))).Perm (Z ++ (Y ++ (X ++ W)))
  have h : ((X ++ Y) ++ Z).Perm (Z ++ (Y ++ X)) :=
    (List.perm_append_comm (l₁ := X ++ Y) (l₂ := Z)).trans
      (List.Perm.append_left Z List.perm_append_comm)
  simpa only [List.append_assoc] using h.append_right W

omit [DecidableEq α] in
theorem map_dst_pathArcs (a b : α) (xs : List α) :
    (pathArcs a xs b).map Prod.snd = xs ++ [b] := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathArcs, ih]

omit [DecidableEq α] in
theorem faceArcs_dst (fs : List (List α)) :
    ((faceArcs fs).map Prod.snd).Perm fs.flatten := by
  induction fs with
  | nil => exact List.Perm.refl _
  | cons s fs ih =>
    cases s with
    | nil => simpa [faceArcs, cycleArcs] using ih
    | cons a xs =>
      simp only [faceArcs, List.flatMap_cons, List.map_append, cycleArcs, map_dst_pathArcs,
        List.flatten_cons] at ih ⊢
      exact (List.perm_append_singleton _ _).append ih

omit [DecidableEq α] in
theorem map_dst_src_same (arcs : List (α × α)) (s : α → α) :
    (arcs.map (mapSource s)).map Prod.snd = arcs.map Prod.snd := by
  simp [List.map_map, mapSource, Function.comp_def]

omit [DecidableEq α] in
theorem same_darts_of_src_perm (fs gs : List (List α)) (s : α → α)
    (h : ((faceArcs fs).map (mapSource s)).Perm (faceArcs gs)) :
    fs.flatten.Perm gs.flatten := by
  have H := h.map Prod.snd
  rw [map_dst_src_same] at H
  exact (faceArcs_dst fs).symm.trans (H.trans (faceArcs_dst gs))

omit [DecidableEq α] in
theorem normalize_front (a : α) (fs : List (List α)) (ha : a ∈ fs.flatten) :
    ∃ l rest,
      fs.flatten.Perm (a :: l ++ rest.flatten) ∧
      (faceArcs fs).Perm (faceArcs ((a :: l) :: rest)) ∧
      fs.length = rest.length + 1 ∧
      (∀ w ∈ rest, w ∈ fs) := by
  obtain ⟨w, hw, haw⟩ := List.mem_flatten.mp ha
  obtain ⟨pre, post, hfs⟩ := List.mem_iff_append.mp hw
  obtain ⟨u, v, hW⟩ := List.mem_iff_append.mp haw
  have H : fs.Perm (w :: (pre ++ post)) := hfs ▸ List.perm_middle
  have HD : w.Perm (a :: (v ++ u)) := by
    rw [hW]
    exact List.perm_append_comm
  have HC : (cycleArcs w).Perm (cycleArcs (a :: (v ++ u))) := by
    rw [hW]
    exact rotate_prefix_arcs a u v
  refine ⟨v ++ u, pre ++ post, H.flatten.trans ?_, ?_, ?_, ?_⟩
  · simpa only [List.flatten_cons, List.cons_append] using HD.append_right (pre ++ post).flatten
  · exact (H.flatMap_right cycleArcs).trans (HC.append_right (faceArcs (pre ++ post)))
  · simpa only [List.length_cons] using H.length_eq
  · intro l hl
    exact H.mem_iff.mpr (List.mem_cons_of_mem _ hl)

omit [DecidableEq α] in
theorem remaining_avoid_of_nodup (a b : α) (w : List α) (fs : List (List α))
    (hf : (w ++ fs.flatten).Nodup) (ha : a ∈ w) (hb : b ∈ w) :
    ∀ s ∈ fs, avoids a b s := by
  have hd := (List.nodup_append.mp hf).2.2
  intro t ht x hx
  have H : x ∈ fs.flatten := List.mem_flatten.mpr ⟨t,ht,hx⟩
  exact ⟨(hd a ha x H).symm,(hd b hb x H).symm⟩

omit [DecidableEq α] in
theorem split_chunks_avoid (a b : α) (l r : List α)
    (h : (a :: (l ++ b :: r)).Nodup) : avoids a b l ∧ avoids a b r := by
  obtain ⟨hA,h0⟩ := List.nodup_cons.mp h
  obtain ⟨_,hbr,hLR⟩ := List.nodup_append.mp h0
  have hB := (List.nodup_cons.mp hbr).1
  constructor
  · intro x hx
    refine ⟨?_,hLR x hx b List.mem_cons_self⟩
    intro he
    exact hA (he ▸ List.mem_append_left (b :: r) hx)
  · intro x hx
    constructor
    · intro he
      exact hA (he ▸ List.mem_append_right l (List.mem_cons_of_mem b hx))
    · intro he
      exact hB (he ▸ hx)

omit [DecidableEq α] in
theorem join_chunks_avoid (a b : α) (l r : List α)
    (h : ((a :: l) ++ (b :: r)).Nodup) : avoids a b l ∧ avoids a b r := by
  obtain ⟨hl,hr,H⟩ := List.nodup_append.mp h
  have ha := (List.nodup_cons.mp hl).1
  have hb := (List.nodup_cons.mp hr).1
  constructor
  · intro x hx
    refine ⟨?_,H x (List.mem_cons_of_mem a hx) b List.mem_cons_self⟩
    intro he
    exact ha (he ▸ hx)
  · intro x hx
    refine ⟨(H a List.mem_cons_self x (List.mem_cons_of_mem b hx)).symm,?_⟩
    intro he
    exact hb (he ▸ hx)

/-- Every pair of distinct present darts in an arbitrary disjoint list of
nonempty face words admits the actual successor transposition. The resulting
face count is exactly one higher or exactly one lower. -/
theorem ribbon_switch (fs : List (List α)) (a b : α)
    (hN : fs.flatten.Nodup) (hNE : ∀ t ∈ fs, t ≠ [])
    (ha : a ∈ fs.flatten) (hb : b ∈ fs.flatten) (hab : a ≠ b) :
    ∃ gs : List (List α),
      ((faceArcs fs).map (mapSource (swapDart a b))).Perm (faceArcs gs) ∧
      fs.flatten.Perm gs.flatten ∧ gs.flatten.Nodup ∧ (∀ t ∈ gs, t ≠ []) ∧
      (gs.length = fs.length + 1 ∨ fs.length = gs.length + 1) := by
  obtain ⟨xs, rest, hflat, hA, hlen, hrest⟩ := normalize_front a fs ha
  have hN' := hflat.nodup_iff.mp hN
  have hb' := hflat.mem_iff.mp hb
  by_cases hb0 : b ∈ xs
  · obtain ⟨l,r,hxs⟩ := List.mem_iff_append.mp hb0
    subst xs
    let word := a :: (l ++ b :: r)
    have hN'' : (word ++ rest.flatten).Nodup := hN'
    have hword := (List.nodup_append.mp hN'').1
    obtain ⟨hl,hr⟩ := split_chunks_avoid a b l r hword
    have hRest := remaining_avoid_of_nodup a b word rest hN''
      List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    let gs := (a :: r) :: (b :: l) :: rest
    have hRestPerm : ((faceArcs rest).map (mapSource (swapDart a b))).Perm (faceArcs rest) := by
      rw [swap_faceArcs_unchanged a b rest hRest]
    have hArc : ((faceArcs fs).map (mapSource (swapDart a b))).Perm (faceArcs gs) := by
      apply (hA.map (mapSource (swapDart a b))).trans
      simpa only [gs, List.map_append, faceArcs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc] using (split_face a b l r hl hr).append hRestPerm
    have hD := same_darts_of_src_perm fs gs _ hArc
    refine ⟨gs,hArc,hD,hD.nodup_iff.mp hN,?_,Or.inl ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with (rfl | ht)
      · simp
      rcases List.mem_cons.mp ht with (rfl | ht)
      · simp
      exact hNE _ (hrest _ ht)
    · simp [gs]
      omega
  · have hbR : b ∈ rest.flatten := by
      rcases List.mem_cons.mp hb' with (hba | hv)
      · exact (hab hba.symm).elim
      rcases List.mem_append.mp hv with (hv | hv)
      · exact (hb0 hv).elim
      · exact hv
    obtain ⟨ys, tail, hflatR, hB, hlenR, htail⟩ := normalize_front b rest hbR
    let wordA := a :: xs
    let wordB := b :: ys
    have Hflat : fs.flatten.Perm ((wordA ++ wordB) ++ tail.flatten) :=
      hflat.trans (by
        simpa only [wordA, wordB, List.cons_append, List.append_assoc] using
          hflatR.append_left (a :: xs))
    have hN'' := Hflat.nodup_iff.mp hN
    obtain ⟨hl,hr⟩ := join_chunks_avoid a b xs ys ((List.nodup_append.mp hN'').1)
    have hRest := remaining_avoid_of_nodup a b (wordA ++ wordB) tail hN''
      (List.mem_append_left _ List.mem_cons_self) (List.mem_append_right _ List.mem_cons_self)
    let gs := (a :: (ys ++ b :: xs)) :: tail
    have hBook : (faceArcs fs).Perm (faceArcs [wordA,wordB] ++ faceArcs tail) := by
      have q := hB.append_left (cycleArcs wordA)
      exact hA.trans (by simpa [faceArcs, List.append_assoc, wordA, wordB] using q)
    have hRestPerm : ((faceArcs tail).map (mapSource (swapDart a b))).Perm (faceArcs tail) := by
      rw [swap_faceArcs_unchanged a b tail hRest]
    have hArc : ((faceArcs fs).map (mapSource (swapDart a b))).Perm (faceArcs gs) := by
      apply (hBook.map (mapSource (swapDart a b))).trans
      simpa only [gs, List.map_append, faceArcs, List.flatMap_cons] using
        (join_faces a b xs ys hl hr).append hRestPerm
    have hD := same_darts_of_src_perm fs gs _ hArc
    refine ⟨gs,hArc,hD,hD.nodup_iff.mp hN,?_,Or.inr ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with (rfl | ht)
      · simp
      exact hNE _ (hrest _ (htail _ ht))
    · simp [gs]
      omega

omit [DecidableEq α] in
theorem map_src_pathArcs (a b : α) (xs : List α) :
    (pathArcs a xs b).map Prod.fst = a :: xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathArcs, ih]

omit [DecidableEq α] in
theorem map_src_cycleArcs (w : List α) :
    (cycleArcs w).map Prod.fst = w := by
  cases w with
  | nil => rfl
  | cons a xs => exact map_src_pathArcs a a xs

omit [DecidableEq α] in
theorem nodup_of_map_nodup {β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hl (List.mem_map.mpr ⟨x,hm,rfl⟩), ih hr⟩

omit [DecidableEq α] in
theorem nodup_cycleArcs (w : List α) (h : w.Nodup) : (cycleArcs w).Nodup := by
  apply nodup_of_map_nodup Prod.fst
  rwa [map_src_cycleArcs]

omit [DecidableEq α] in
theorem mem_pathArcs {u v a b : α} {xs : List α} (h : (u,v) ∈ pathArcs a xs b) :
    (u = a ∨ u ∈ xs) ∧ (v = b ∨ v ∈ xs) := by
  induction xs generalizing a with
  | nil =>
    simp [pathArcs] at h
    exact ⟨Or.inl h.1,Or.inl h.2⟩
  | cons x xs ih =>
    simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with (⟨rfl,rfl⟩ | he)
    · exact ⟨Or.inl rfl,Or.inr List.mem_cons_self⟩
    obtain ⟨hu,hv⟩ := ih he
    exact ⟨Or.inr (List.mem_cons.mpr hu), hv.imp_right (List.mem_cons_of_mem x)⟩

omit [DecidableEq α] in
theorem mem_cycleArcs {u v : α} {w : List α} (h : (u,v) ∈ cycleArcs w) :
    u ∈ w ∧ v ∈ w := by
  cases w with
  | nil => cases h
  | cons a xs =>
    obtain ⟨hu,hv⟩ := mem_pathArcs h
    exact ⟨List.mem_cons.mpr hu,List.mem_cons.mpr hv⟩

omit [DecidableEq α] in
theorem close_path {P : α → Prop} (a b : α) (xs : List α)
    (ha : P a) (hc : ∀ u v, (u,v) ∈ pathArcs a xs b → P u → P v) :
    ∀ x ∈ a :: xs, P x := by
  induction xs generalizing a with
  | nil =>
    intro x hx
    simpa using List.mem_singleton.mp hx ▸ ha
  | cons y ys ih =>
    have hy : P y := hc a y List.mem_cons_self ha
    intro x hx
    rcases List.mem_cons.mp hx with (rfl | hx)
    · exact ha
    exact ih y hy (fun i j he => hc i j (List.mem_cons_of_mem _ he)) x hx

omit [DecidableEq α] in
theorem close_cycle {P : α → Prop} (w : List α) (a : α) (ha : a ∈ w)
    (hp : P a) (hc : ∀ u v, (u,v) ∈ cycleArcs w → P u → P v) :
    ∀ x ∈ w, P x := by
  obtain ⟨l,r,hw⟩ := List.mem_iff_append.mp ha
  rw [hw] at hc ⊢
  have H := rotate_prefix_arcs a l r
  have hp0 : (l ++ a :: r).Perm (a :: (r ++ l)) := List.perm_append_comm
  exact fun x hx => close_path a a (r ++ l) hp
    (fun u v he => hc u v (H.mem_iff.mpr he)) x (hp0.mem_iff.mp hx)

omit [DecidableEq α] in
theorem shared_dart_same_face (fs : List (List α)) (s t : List α) (a : α)
    (hf : fs.flatten.Nodup) (hs : s ∈ fs) (ht : t ∈ fs)
    (hsa : a ∈ s) (hta : a ∈ t) : s = t := by
  induction fs with
  | nil => cases hs
  | cons w rest ih =>
    obtain ⟨_,hr,hd⟩ := List.nodup_append.mp hf
    rcases List.mem_cons.mp hs with (hsw | hsR)
    · rcases List.mem_cons.mp ht with (htw | htR)
      · exact hsw.trans htw.symm
      · subst s
        exact (hd a hsa a (List.mem_flatten.mpr ⟨t,htR,hta⟩) rfl).elim
    · rcases List.mem_cons.mp ht with (htw | htR)
      · subst t
        exact (hd a hta a (List.mem_flatten.mpr ⟨s,hsR,hsa⟩) rfl).elim
      · exact ih hr hsR htR

omit [DecidableEq α] in
theorem face_mem_closed (fs : List (List α)) (s : List α) (hs : s ∈ fs)
    (hN : fs.flatten.Nodup) (u v : α) (huv : (u,v) ∈ faceArcs fs) (hu : u ∈ s) :
    v ∈ s := by
  obtain ⟨t,ht,huvt⟩ := List.mem_flatMap.mp huv
  obtain ⟨hut,hvt⟩ := mem_cycleArcs huvt
  exact (shared_dart_same_face fs t s u hN ht hs hut hu) ▸ hvt

omit [DecidableEq α] in
theorem face_members_of_common_dart (fs gs : List (List α))
    (hN : fs.flatten.Nodup) (hM : gs.flatten.Nodup)
    (hArc : (faceArcs fs).Perm (faceArcs gs))
    (s t : List α) (hs : s ∈ fs) (ht : t ∈ gs) (a : α)
    (has : a ∈ s) (hat : a ∈ t) :
    ∀ x, x ∈ s ↔ x ∈ t := by
  intro x
  constructor
  · apply close_cycle s a has hat
    intro u v he hu
    exact face_mem_closed gs t ht hM u v
      (hArc.mem_iff.mp (List.mem_flatMap.mpr ⟨s,hs,he⟩)) hu
  · apply close_cycle t a hat has
    intro u v he hu
    exact face_mem_closed fs s hs hN u v
      (hArc.mem_iff.mpr (List.mem_flatMap.mpr ⟨t,ht,he⟩)) hu

omit [DecidableEq α] in
theorem nodup_perm_same_members (l r : List α) (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have h' : r = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      List.not_mem_nil ((h x).mpr hx)
    subst r
    exact List.Perm.refl _
  | cons a xs ih =>
    obtain ⟨l,r,hR⟩ := List.mem_iff_append.mp ((h a).mp List.mem_cons_self)
    have hP : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
    have HN := List.nodup_cons.mp (hP.nodup_iff.mp (hR ▸ hr))
    obtain ⟨hla,hxs⟩ := List.nodup_cons.mp hl
    have ht (x : α) : x ∈ xs ↔ x ∈ l ++ r := by
      have hh := (h x).trans (hR ▸ hP.mem_iff)
      by_cases he : x = a
      · subst x
        exact ⟨fun hx => (hla hx).elim, fun hx => (HN.1 hx).elim⟩
      · simpa only [List.mem_cons, he, false_or] using hh
    exact (List.Perm.cons a (ih (l ++ r) hxs HN.2 ht)).trans (hR ▸ hP.symm)

omit [DecidableEq α] in
theorem face_word_arcs_of_same_members (fs gs : List (List α))
    (hN : fs.flatten.Nodup) (hM : gs.flatten.Nodup)
    (hArc : (faceArcs fs).Perm (faceArcs gs))
    (s t : List α) (hs : s ∈ fs) (ht : t ∈ gs)
    (hMembers : ∀ x, x ∈ s ↔ x ∈ t) :
    (cycleArcs s).Perm (cycleArcs t) := by
  have hss : s.Nodup := by
    obtain ⟨pre,post,hf⟩ := List.mem_iff_append.mp hs
    have perm : (pre ++ s :: post).Perm (s :: (pre ++ post)) := List.perm_middle
    exact (List.nodup_append.mp (perm.flatten.nodup_iff.mp (hf ▸ hN))).1
  have htt : t.Nodup := by
    obtain ⟨pre,post,hf⟩ := List.mem_iff_append.mp ht
    have perm : (pre ++ t :: post).Perm (t :: (pre ++ post)) := List.perm_middle
    exact (List.nodup_append.mp (perm.flatten.nodup_iff.mp (hf ▸ hM))).1
  apply nodup_perm_same_members _ _ (nodup_cycleArcs s hss) (nodup_cycleArcs t htt)
  intro x
  rcases x with ⟨a,b⟩
  constructor
  · intro hx
    obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp
      (hArc.mem_iff.mp (List.mem_flatMap.mpr ⟨s,hs,hx⟩))
    have hEq := shared_dart_same_face gs v t a hM hv ht
      (mem_cycleArcs he).1 ((hMembers a).mp (mem_cycleArcs hx).1)
    exact hEq ▸ he
  · intro hx
    obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp
      (hArc.mem_iff.mpr (List.mem_flatMap.mpr ⟨t,ht,hx⟩))
    have hEq := shared_dart_same_face fs v s a hN hv hs
      (mem_cycleArcs he).1 ((hMembers a).mpr (mem_cycleArcs hx).1)
    exact hEq ▸ he

omit [DecidableEq α] in
theorem mapSource_id : (mapSource id : α × α → α × α) = id := by
  funext p
  cases p
  rfl

omit [DecidableEq α] in
/-- The nonempty, disjoint face-word count depends only on the cyclic successor
relation, not on ordering the faces or choosing their representative corners. -/
theorem same_face_count (fs gs : List (List α)) (hN : fs.flatten.Nodup) (hM : gs.flatten.Nodup)
    (hF : ∀ t ∈ fs, t ≠ []) (hG : ∀ t ∈ gs, t ≠ [])
    (hArc : (faceArcs fs).Perm (faceArcs gs)) : fs.length = gs.length := by
  have hD := same_darts_of_src_perm fs gs id (by simpa [mapSource_id] using hArc)
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons t ts =>
      have hEmpty : (t :: ts).flatten = [] := (List.Perm.nil_eq hD).symm
      have ht : t = [] := (List.append_eq_nil_iff.mp hEmpty).1
      exact (hG t List.mem_cons_self ht).elim
  | cons s rest ih =>
    have hs : s ≠ [] := hF s List.mem_cons_self
    obtain ⟨a, ha⟩ : ∃ a : α, a ∈ s := by
      cases s with
      | nil => exact (hs rfl).elim
      | cons a s => exact ⟨a,List.mem_cons_self⟩
    have haG := hD.mem_iff.mp (List.mem_flatten.mpr ⟨s,List.mem_cons_self,ha⟩)
    obtain ⟨t,ht,hat⟩ := List.mem_flatten.mp haG
    have hMembers := face_members_of_common_dart (s :: rest) gs hN hM hArc s t
      List.mem_cons_self ht a ha hat
    have hST := face_word_arcs_of_same_members (s :: rest) gs hN hM hArc s t
      List.mem_cons_self ht hMembers
    obtain ⟨pre,post,hg⟩ := List.mem_iff_append.mp ht
    have hP : gs.Perm (t :: (pre ++ post)) := hg ▸ List.perm_middle
    have H : (cycleArcs s ++ faceArcs rest).Perm (cycleArcs t ++ faceArcs (pre ++ post)) :=
      hArc.trans (hP.flatMap_right cycleArcs)
    have H' := (hST.append_right (faceArcs rest)).symm.trans H
    have hRem := (List.perm_append_left_iff (cycleArcs t)).mp H'
    have hRemN := (List.nodup_append.mp hN).2.1
    have hRemM := (List.nodup_append.mp (hP.flatten.nodup_iff.mp hM)).2.1
    have length_eq := ih (pre ++ post) hRemN hRemM
      (fun w hw => hF w (List.mem_cons_of_mem s hw))
      (fun w hw => hG w (hP.mem_iff.mpr (List.mem_cons_of_mem t hw))) hRem
      (same_darts_of_src_perm rest (pre ++ post) id (by simpa [mapSource_id] using hRem))
    simp only [List.length_cons] at ⊢
    rw [length_eq, hP.length_eq, List.length_cons]

def weave : List (α × α) → List (α × α) → List (α × α)
  | [], arcs => arcs
  | (a,b) :: ps, arcs => weave ps (arcs.map (mapSource (swapDart a b)))

theorem weave_preserves_perm (ps : List (α × α)) {arcs other : List (α × α)}
    (h : arcs.Perm other) : (weave ps arcs).Perm (weave ps other) := by
  induction ps generalizing arcs other with
  | nil => exact h
  | cons p ps ih =>
    cases p
    exact ih (h.map _)

def admissiblePairs (darts : List α) (ps : List (α × α)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ darts ∧ p.2 ∈ darts ∧ p.1 ≠ p.2

omit [DecidableEq α] in
theorem admissiblePairs_transfer {darts darts' : List α} {ps : List (α × α)}
    (h : darts.Perm darts') (hP : admissiblePairs darts ps) :
    admissiblePairs darts' ps := by
  intro p hp
  obtain ⟨hl,hr,hn⟩ := hP p hp
  exact ⟨h.mem_iff.mp hl,h.mem_iff.mp hr,hn⟩

/-- Adding k specified ribbons cannot raise the face count by more than k.
The result gives an actual word decomposition, not just an upper bound. -/
theorem weave_faces (ps : List (α × α)) (fs : List (List α))
    (hN : fs.flatten.Nodup) (hNE : ∀ t ∈ fs, t ≠ [])
    (hp : admissiblePairs fs.flatten ps) :
    ∃ gs : List (List α),
      (weave ps (faceArcs fs)).Perm (faceArcs gs) ∧
      fs.flatten.Perm gs.flatten ∧ gs.flatten.Nodup ∧ (∀ t ∈ gs, t ≠ []) ∧
      gs.length ≤ fs.length + ps.length := by
  induction ps generalizing fs with
  | nil => exact ⟨fs,List.Perm.refl _,List.Perm.refl _,hN,hNE,by simp⟩
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,hab⟩ := hp (a,b) List.mem_cons_self
    obtain ⟨mid,hMid,hDmid,hNm,hNEm,hL⟩ := ribbon_switch fs a b hN hNE ha hb hab
    obtain ⟨gs,hEnd,hDe,hNg,hNEg,hLg⟩ := ih mid hNm hNEm
      (admissiblePairs_transfer hDmid fun t ht => hp t (List.mem_cons_of_mem _ ht))
    refine ⟨gs,(weave_preserves_perm ps hMid).trans hEnd,
      hDmid.trans hDe,hNg,hNEg,?_⟩
    simp only [List.length_cons]
    omega

/-- Two interleaved ribbons on one cyclic boundary force a two-face shortfall
from the Euler-2 count even after arbitrarily many additional ribbons.
A face decomposition of the final successor relation is accepted as input,
with no embedding or topological assumption. -/
theorem interleaving_face_shortfall (a b c d : α) (A B C D : List α) (ps : List (α × α))
    (hAC : ∀ xs ∈ [A,B,C,D], avoids a c xs)
    (hBD : ∀ xs ∈ [A,B,C,D], avoids b d xs)
    (haB : a ≠ b) (haD : a ≠ d) (hcB : c ≠ b) (hcD : c ≠ d)
    (hbA : b ≠ a) (hbC : b ≠ c) (hdA : d ≠ a) (hdC : d ≠ c)
    (hN : (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))).Nodup)
    (hP : admissiblePairs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))) ps)
    (gs : List (List α)) (hM : gs.flatten.Nodup) (hNE : ∀ t ∈ gs, t ≠ [])
    (hArc : (weave ((a,c) :: (b,d) :: ps)
      (cycleArcs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))))).Perm (faceArcs gs)) :
    gs.length ≤ ps.length + 1 := by
  let w := a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))
  let v := a :: (C ++ d :: (B ++ c :: (A ++ b :: D)))
  have hMinor := interleaving_two_chord_minor a b c d A B C D haB haD hcB hcD hbA hbC hdA hdC hAC hBD
  have hDw : w.Perm v := by
    have H := hMinor.map Prod.snd
    rw [map_dst_src_same, map_dst_src_same] at H
    have Hw : ((cycleArcs w).map Prod.snd).Perm w := by simpa [faceArcs] using faceArcs_dst [w]
    have Hv : ((cycleArcs v).map Prod.snd).Perm v := by simpa [faceArcs] using faceArcs_dst [v]
    exact Hw.symm.trans (H.trans Hv)
  have hNv : [v].flatten.Nodup := by simpa using hDw.nodup_iff.mp hN
  have hNEv : ∀ t ∈ [v], t ≠ [] := by
    intro t ht
    have H := List.mem_singleton.mp ht
    subst t
    simp [v]
  have hPv : admissiblePairs [v].flatten ps := by
    simpa using admissiblePairs_transfer hDw hP
  obtain ⟨fs,hF,_,hNF,hNEF,hL⟩ := weave_faces ps [v] hNv hNEv hPv
  have hSame : (faceArcs fs).Perm (faceArcs gs) := by
    apply hF.symm.trans
    have H := weave_preserves_perm ps hMinor.symm
    simpa [faceArcs, v] using H.trans hArc
  have hl := same_face_count fs gs hNF hM hNEF hNE hSame
  simp at hL
  omega

theorem edge_source_swap_inverse (arcs : List (α × α)) (a b : α) :
    ((arcs.map (mapSource (swapDart a b))).map (mapSource (swapDart a b))) = arcs := by
  rw [List.map_map]
  have hid : mapSource (swapDart a b) ∘ mapSource (swapDart a b) = id := by
    funext p
    cases p
    simp [mapSource]
  rw [hid, List.map_id]

/-- The deletion and insertion of a ribbon give the same symmetric bound.
Also, a certificate obtained from any other decomposition after the switch
agrees up to the exact one-face change. -/
theorem arbitrary_ribbon_delta (fs gs : List (List α)) (a b : α)
    (hN : fs.flatten.Nodup) (hNE : ∀ t ∈ fs, t ≠ [])
    (hM : gs.flatten.Nodup) (hME : ∀ t ∈ gs, t ≠ [])
    (ha : a ∈ fs.flatten) (hb : b ∈ fs.flatten) (hab : a ≠ b)
    (h : ((faceArcs fs).map (mapSource (swapDart a b))).Perm (faceArcs gs)) :
    (gs.length = fs.length + 1 ∨ fs.length = gs.length + 1) ∧
    ((faceArcs gs).map (mapSource (swapDart a b))).Perm (faceArcs fs) := by
  obtain ⟨mid,hMid,_,hNm,hNEm,hL⟩ := ribbon_switch fs a b hN hNE ha hb hab
  have H := same_face_count mid gs hNm hM hNEm hME (hMid.symm.trans h)
  constructor
  · rwa [H] at hL
  · have R := h.symm.map (mapSource (swapDart a b))
    rwa [edge_source_swap_inverse] at R

theorem swapDart_commute (a b c d x : α)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swapDart a b (swapDart c d x) = swapDart c d (swapDart a b x) := by
  by_cases ha : x = a
  · subst x
    simp [swapDart_of_ne _ _ _ hac had, swapDart_of_ne _ _ _ hbc hbd]
  · by_cases hb : x = b
    · subst x
      simp [swapDart_of_ne _ _ _ hac had, swapDart_of_ne _ _ _ hbc hbd]
    · by_cases hc : x = c
      · subst x
        simp [swapDart_of_ne _ _ _ hac.symm hbc.symm,
          swapDart_of_ne _ _ _ had.symm hbd.symm]
      · by_cases hd : x = d
        · subst x
          simp [swapDart_of_ne _ _ _ hac.symm hbc.symm,
            swapDart_of_ne _ _ _ had.symm hbd.symm]
        · simp [swapDart_of_ne _ _ _ ha hb, swapDart_of_ne _ _ _ hc hd]

def pairedDarts (ps : List (α × α)) : List α := ps.flatMap fun p => [p.1,p.2]

theorem weave_disjoint_perm {ps qs : List (α × α)} (h : ps.Perm qs)
    (hD : (pairedDarts ps).Nodup) (arcs : List (α × α)) :
    weave ps arcs = weave qs arcs := by
  induction h generalizing arcs with
  | nil => rfl
  | cons x hp ih =>
    cases x with
    | mk a b =>
      simp only [weave]
      apply ih
      exact (List.nodup_append.mp hD).2.1
  | swap x y rest =>
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    have H4 : (c :: d :: a :: b :: pairedDarts rest).Nodup := hD
    obtain ⟨hc,hdab⟩ := List.nodup_cons.mp H4
    obtain ⟨hd,_⟩ := List.nodup_cons.mp hdab
    have hca : c ≠ a := fun e => hc (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e)))
    have hcb : c ≠ b := fun e => hc (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e))))
    have hda : d ≠ a := fun e => hd (List.mem_cons.mpr (Or.inl e))
    have hdb : d ≠ b := fun e => hd (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e)))
    simp only [weave, List.map_map]
    congr 2
    funext q
    rcases q with ⟨q,r⟩
    exact congrArg (fun z => (z,r)) (swapDart_commute a b c d q hca.symm hda.symm hcb.symm hdb.symm)
  | trans hp hq ihp ihq =>
    have hD' := (hp.flatMap_right fun (t : α × α) => [t.1,t.2]).nodup_iff.mp hD
    exact (ihp hD arcs).trans (ihq hD' arcs)

omit [DecidableEq α] in
theorem move_two_to_front {β : Type} (x y : β) (ps : List β)
    (hx : x ∈ ps) (hy : y ∈ ps) (hxy : x ≠ y) :
    ∃ qs, ps.Perm (x :: y :: qs) := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hx
  have hP : ps.Perm (x :: (l ++ r)) := he ▸ List.perm_middle
  obtain (hEx | hR) := List.mem_cons.mp (hP.mem_iff.mp hy)
  · exact (hxy hEx.symm).elim
  obtain ⟨l',r',he'⟩ := List.mem_iff_append.mp hR
  have hP' : (l ++ r).Perm (y :: (l' ++ r')) := he' ▸ List.perm_middle
  exact ⟨l' ++ r',hP.trans (hP'.cons x)⟩

/-- An interleaving pair can occur anywhere in the matching; no special
order is assumed for constructing the successor permutation. The upper bound
is two below the number of faces demanded by Euler characteristic two. -/
theorem interleaving_anywhere_shortfall (a b c d : α) (A B C D : List α)
    (hAC : ∀ xs ∈ [A,B,C,D], avoids a c xs)
    (hBD : ∀ xs ∈ [A,B,C,D], avoids b d xs)
    (haB : a ≠ b) (haD : a ≠ d) (hcB : c ≠ b) (hcD : c ≠ d)
    (hbA : b ≠ a) (hbC : b ≠ c) (hdA : d ≠ a) (hdC : d ≠ c)
    (hN : (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))).Nodup)
    (ps : List (α × α)) (hp₁ : (a,c) ∈ ps) (hp₂ : (b,d) ∈ ps)
    (hPairs : (pairedDarts ps).Nodup)
    (hP : admissiblePairs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))) ps)
    (gs : List (List α)) (hM : gs.flatten.Nodup) (hNE : ∀ t ∈ gs, t ≠ [])
    (hArc : (weave ps (cycleArcs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))))).Perm
      (faceArcs gs)) :
    gs.length + 2 ≤ ps.length + 1 := by
  have hneq : (a,c) ≠ (b,d) := fun h => haB (congrArg Prod.fst h)
  obtain ⟨qs,hqs⟩ := move_two_to_front (a,c) (b,d) ps hp₁ hp₂ hneq
  have hpq : admissiblePairs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))) qs :=
    fun p hp => hP p (hqs.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  have hA := weave_disjoint_perm hqs hPairs
    (cycleArcs (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))))
  rw [hA] at hArc
  have hF := interleaving_face_shortfall a b c d A B C D qs
    hAC hBD haB haD hcB hcD hbA hbC hdA hdC hN hpq gs hM hNE hArc
  have hl := hqs.length_eq
  simp only [List.length_cons] at hl
  omega

omit [DecidableEq α] in
theorem cycleArcs_rotate (l r : List α) :
    (cycleArcs (l ++ r)).Perm (cycleArcs (r ++ l)) := by
  cases l with
  | nil => simp
  | cons a xs =>
    cases r with
    | nil => simp
    | cons b ys => exact rotate_words_arcs a b xs ys

omit [DecidableEq α] in
theorem marked_prefix_perm (a b c d : α) (A B C D : List α) :
    (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))).Perm
      ([a,b,c,d] ++ A ++ B ++ C ++ D) := by
  have H1 : (A ++ b :: (B ++ c :: (C ++ d :: D))).Perm
      (b :: (A ++ (B ++ c :: (C ++ d :: D)))) := List.perm_middle
  have H2 : (A ++ (B ++ c :: (C ++ d :: D))).Perm
      (c :: ((A ++ B) ++ (C ++ d :: D))) := by
    simpa only [List.append_assoc] using
      (List.perm_middle (a := c) (l₁ := A ++ B) (l₂ := C ++ d :: D))
  have H3 : ((A ++ B) ++ (C ++ d :: D)).Perm
      (d :: (((A ++ B) ++ C) ++ D)) := by
    simpa only [List.append_assoc] using
      (List.perm_middle (a := d) (l₁ := (A ++ B) ++ C) (l₂ := D))
  exact (H1.trans ((H2.trans (H3.cons c)).cons b)).cons a

omit [DecidableEq α] in
theorem marked_clear (a b c d : α) (A B C D : List α)
    (hN : (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))).Nodup) :
    ([a,b,c,d] : List α).Nodup ∧
    ∀ x ∈ [a,b,c,d], ∀ w ∈ [A,B,C,D], x ∉ w := by
  have H : ([a,b,c,d] ++ (A ++ B ++ C ++ D)).Nodup := by
    simpa only [List.append_assoc] using (marked_prefix_perm a b c d A B C D).nodup_iff.mp hN
  obtain ⟨h4,_,hD⟩ := List.nodup_append.mp H
  refine ⟨h4,?_⟩
  intro x hx w hw h
  have hM : x ∈ [A,B,C,D].flatten := List.mem_flatten.mpr ⟨w,hw,h⟩
  have hM' : x ∈ A ++ B ++ C ++ D := by
    simpa [List.append_assoc] using hM
  exact hD x hx x hM' rfl

theorem swapDart_reverse (a b x : α) : swapDart a b x = swapDart b a x := by
  by_cases ha : x = a
  · subst x
    simp
  · by_cases hb : x = b
    · subst x
      simp
    · simp [swapDart, ha, hb]

theorem weave_cons_pair (p : α × α) (ps arcs : List (α × α)) :
    weave (p :: ps) arcs = weave ps (arcs.map (mapSource (swapDart p.1 p.2))) := by
  cases p
  rfl

/-- Chords are unoriented, so their two given endpoint orders are allowed. -/
def hasChord (ps : List (α × α)) (a b : α) : Prop :=
  (a,b) ∈ ps ∨ (b,a) ∈ ps

omit [DecidableEq α] in
theorem hasChord_one_pair (ps : List (α × α)) {a b : α} (h : hasChord ps a b) :
    ∃ p ∈ ps, p = (a,b) ∨ p = (b,a) :=
  h.elim (fun h => ⟨(a,b),h,Or.inl rfl⟩) (fun h => ⟨(b,a),h,Or.inr rfl⟩)

/-- The four displayed darts occur in that order around the boundary after
some rotation; the matching connects opposite pairs. -/
def interleaves (w : List α) (ps : List (α × α)) : Prop :=
  ∃ (a b c d : α) (A B C D l r : List α),
    w = l ++ r ∧ r ++ l = (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))) ∧
    hasChord ps a c ∧ hasChord ps b d

/-- For a one-vertex rotation, an Euler-2 face certificate forbids interleaving.
The initial boundary may be rotated; either orientation of either chord, and
any insertion order of a matching, are accepted. -/
theorem euler₂_noInterleaving (w : List α) (ps : List (α × α)) (gs : List (List α))
    (hN : w.Nodup) (hPairs : (pairedDarts ps).Nodup) (hP : admissiblePairs w ps)
    (hG : gs.flatten.Nodup) (hNE : ∀ t ∈ gs, t ≠ [])
    (hArc : (weave ps (cycleArcs w)).Perm (faceArcs gs))
    (hEuler : gs.length = ps.length + 1) :
    ¬ interleaves w ps := by
  rintro ⟨a,b,c,d,A,B,C,D,l,r,hw,hr,hac,hbd⟩
  let w' := a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))
  have hr' : r ++ l = w' := hr
  have hWord : w.Perm w' := by
    rw [hw, ← hr']
    exact List.perm_append_comm
  have hWN : w'.Nodup := hWord.nodup_iff.mp hN
  have hWArc : (cycleArcs w).Perm (cycleArcs w') := by
    rw [hw, ← hr']
    exact cycleArcs_rotate l r
  have hGA := (weave_preserves_perm ps hWArc).symm.trans hArc
  obtain ⟨h4,hClear⟩ := marked_clear a b c d A B C D hWN
  have hAC : ∀ xs ∈ [A,B,C,D], avoids a c xs := by
    intro xs hx x hm
    exact ⟨fun h => hClear a (by simp) xs hx (h ▸ hm),
      fun h => hClear c (by simp) xs hx (h ▸ hm)⟩
  have hBD : ∀ xs ∈ [A,B,C,D], avoids b d xs := by
    intro xs hx x hm
    exact ⟨fun h => hClear b (by simp) xs hx (h ▸ hm),
      fun h => hClear d (by simp) xs hx (h ▸ hm)⟩
  have hCross : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at h4
    grind
  obtain ⟨haB,haD,hcB,hcD⟩ := hCross
  obtain ⟨p,hp,hPr⟩ := hasChord_one_pair ps hac
  obtain ⟨q,hq,hQr⟩ := hasChord_one_pair ps hbd
  have hpq : p ≠ q := by
    intro h
    rcases hPr with (h₁ | h₁) <;> rcases hQr with (h₂ | h₂) <;>
      rw [h₁,h₂,Prod.mk.injEq] at h
    · exact haB h.1
    · exact haD h.1
    · exact hcB h.1
    · exact hcD h.1
  obtain ⟨rest,hPerm⟩ := move_two_to_front p q ps hp hq hpq
  have hF := weave_disjoint_perm hPerm hPairs (cycleArcs w')
  rw [hF] at hGA
  have hps : swapDart p.1 p.2 = swapDart a c := by
    rcases hPr with (rfl | rfl)
    · rfl
    · exact funext (swapDart_reverse c a)
  have hqs : swapDart q.1 q.2 = swapDart b d := by
    rcases hQr with (rfl | rfl)
    · rfl
    · exact funext (swapDart_reverse d b)
  have hGCanon : (weave ((a,c) :: (b,d) :: rest) (cycleArcs w')).Perm (faceArcs gs) := by
    simpa only [weave_cons_pair, hps, hqs] using hGA
  have hPrest : admissiblePairs w' rest := by
    apply admissiblePairs_transfer hWord
    intro x hx
    apply hP
    exact hPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have hbnd := interleaving_face_shortfall a b c d A B C D rest hAC hBD
    haB haD hcB hcD haB.symm hcB.symm haD.symm hcD.symm hWN hPrest gs hG hNE hGCanon
  have hL := hPerm.length_eq
  simp only [List.length_cons] at hL
  omega

end Kuratowski.Rotation

#print axioms Kuratowski.Rotation.split_face
#print axioms Kuratowski.Rotation.join_faces
#print axioms Kuratowski.Rotation.interleaving_two_chord_minor

#print axioms Kuratowski.Rotation.ribbon_switch

#print axioms Kuratowski.Rotation.same_face_count

#print axioms Kuratowski.Rotation.weave_faces
#print axioms Kuratowski.Rotation.interleaving_face_shortfall

#print axioms Kuratowski.Rotation.arbitrary_ribbon_delta
#print axioms Kuratowski.Rotation.interleaving_anywhere_shortfall

#print axioms Kuratowski.Rotation.euler₂_noInterleaving
