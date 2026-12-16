import Std

/-! Endpoint-port order is a finite list construction, independent of lane
minimization. It uses no graph crossing theorem or geometric embedding. -/
namespace Kuratowski.EndpointSlots

variable {α : Type}

/-- An ordered contour; a branch with any finite number of children can be
written as binary concatenation of the consecutive child contours. -/
inductive Contour (α : Type)
  | empty
  | leaf : α → Contour α
  | join : Contour α → Contour α → Contour α

def Contour.leaves : Contour α → List α
  | .empty => []
  | .leaf x => [x]
  | .join l r => l.leaves ++ r.leaves

inductive Descends : Contour α → Contour α → Prop
  | refl (t : Contour α) : Descends t t
  | left {s l r : Contour α} : Descends s l → Descends s (.join l r)
  | right {s l r : Contour α} : Descends s r → Descends s (.join l r)

/-- A rooted component of the route tree contributes a contiguous leaf
interval of the full contour, so a carrier block is not split. -/
theorem Descends.leaves_interval {s t : Contour α} (h : Descends s t) :
    ∃ pre post, t.leaves = pre ++ s.leaves ++ post := by
  induction h with
  | refl => exact ⟨[],[],by simp⟩
  | @left l r h ih =>
    obtain ⟨p,q,H⟩ := ih
    exact ⟨p,q ++ r.leaves,by simp [Contour.leaves,H,List.append_assoc]⟩
  | @right l r h ih =>
    obtain ⟨p,q,H⟩ := ih
    exact ⟨l.leaves ++ p,q,by simp [Contour.leaves,H,List.append_assoc]⟩

/-- Linear slot number within a concrete source or destination port list. -/
abbrev rank [BEq α] (list : List α) (port : α) : Nat := list.idxOf port

variable [BEq α] [LawfulBEq α]

theorem rank_append_right (l r : List α) (x : α) (h : x ∉ l) :
    rank (l ++ r) x = l.length + rank r x := by
  unfold rank
  rw [List.idxOf_append, ite_eq_right h]
  omega

theorem rank_append_left (l r : List α) (x : α) (h : x ∈ l) :
    rank (l ++ r) x = rank l x := by
  unfold rank
  rw [List.idxOf_append, ite_eq_left h]

theorem interval_rank (pre l post : List α) (x : α)
    (hN : (pre ++ l ++ post).Nodup) (hx : x ∈ l) :
    rank (pre ++ l ++ post) x = pre.length + rank l x := by
  have H := List.nodup_append.mp (by simpa only [List.append_assoc] using hN :
    (pre ++ (l ++ post)).Nodup)
  have he : x ∉ pre := fun hp => H.2.2 x hp x (List.mem_append_left _ hx) rfl
  rw [List.append_assoc,rank_append_right pre (l++post) x he,rank_append_left l post x hx]

theorem Descends.preserves_rank_order {s t : Contour α} (h : Descends s t)
    (hN : t.leaves.Nodup) (x y : α) (hx : x ∈ s.leaves) (hy : y ∈ s.leaves) :
    rank t.leaves x < rank t.leaves y ↔ rank s.leaves x < rank s.leaves y := by
  obtain ⟨p,q,H⟩ := h.leaves_interval
  rw [H] at hN ⊢
  rw [interval_rank p s.leaves q x hN hx,interval_rank p s.leaves q y hN hy]
  omega

/-- At the first diverging branch, left and right contour leaves occur in that
order. Within a shared child the order is inherited unchanged. -/
theorem left_leaf_before_right (l r : Contour α) (x y : α)
    (hN : (Contour.join l r).leaves.Nodup) (hx : x ∈ l.leaves) (hy : y ∈ r.leaves) :
    rank (Contour.join l r).leaves x < rank (Contour.join l r).leaves y := by
  simp only [Contour.leaves] at hN ⊢
  have he : y ∉ l.leaves := fun h =>
    (List.nodup_append.mp hN).2.2 y h y hy rfl
  rw [rank_append_left l.leaves r.leaves x hx,rank_append_right l.leaves r.leaves y he]
  have H := List.idxOf_lt_length_iff.mpr hx
  unfold rank
  omega

/-- Filtering out strands not in a repeated-route group preserves the complete
relative order of the strands selected from the already allocated source. -/
theorem ties_preserve_rank_order (source : List α) (keep : α → Bool)
    (x y : α) (hx : x ∈ source) (hy : y ∈ source) (hne : x ≠ y)
    (hX : keep x = true) (hY : keep y = true) :
    rank (source.filter keep) x < rank (source.filter keep) y ↔
      rank source x < rank source y := by
  induction source with
  | nil => cases hx
  | cons q qs ih =>
    by_cases hqx : q = x
    · subst q
      simp only [List.filter_cons,hX,ite_true,List.idxOf_cons,beq_self_eq_true,
        beq_iff_eq,hne,ite_false]
      omega
    · by_cases hqy : q = y
      · subst q
        simp only [List.filter_cons,hY,ite_true,List.idxOf_cons,beq_self_eq_true,
          beq_iff_eq,hne.symm,ite_false]
        omega
      · have hx' : x ∈ qs := (List.mem_cons.mp hx).resolve_left (fun e => hqx e.symm)
        have hy' : y ∈ qs := (List.mem_cons.mp hy).resolve_left (fun e => hqy e.symm)
        have H := ih hx' hy'
        cases hc : keep q
        · simp only [List.filter_cons,hc,Bool.false_eq_true,ite_false,List.idxOf_cons,
            beq_iff_eq,hqx,hqy]
          simp only [rank] at H ⊢
          omega
        · simp only [List.filter_cons,hc,ite_true,List.idxOf_cons,beq_iff_eq,hqx,hqy,ite_false]
          simp only [rank] at H ⊢
          omega

/-- If the arrival mouth is read in its reverse orientation, reversing the
whole tie group gives exactly the reflected numeric position. -/
theorem rank_reverse_of_nodup (l : List α) (x : α) (hn : l.Nodup) (hx : x ∈ l) :
    rank l.reverse x + rank l x + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    obtain ⟨hn₁,hn₂⟩ := List.nodup_cons.mp hn
    rw [List.reverse_cons]
    rcases List.mem_cons.mp hx with (he | h)
    · subst y
      have hR : x ∉ ys.reverse := fun H => hn₁ (List.mem_reverse.mp H)
      rw [rank_append_right _ _ _ hR]
      simp only [List.length_reverse,List.idxOf_cons,beq_self_eq_true,ite_true,
        List.length_cons,Nat.add_zero]
    · have hNe : y ≠ x := fun e => hn₁ (e.symm ▸ h)
      rw [rank_append_left _ _ _ (List.mem_reverse.mpr h)]
      simp only [List.idxOf_cons,beq_iff_eq,hNe,ite_false,List.length_cons]
      have H := ih hn₂ h
      simp only [rank] at H ⊢
      omega

def tieOrder (source : List α) (keep : α → Bool) (reflected : Bool) : List α :=
  if reflected then (source.filter keep).reverse else source.filter keep

theorem tieOrder_exact (source : List α) (keep : α → Bool) (x y : α)
    (hN : source.Nodup) (hx : x ∈ source) (hy : y ∈ source) (hne : x ≠ y)
    (hX : keep x = true) (hY : keep y = true) (reflected : Bool) :
    rank (tieOrder source keep reflected) x < rank (tieOrder source keep reflected) y ↔
      (if reflected then rank source y < rank source x else rank source x < rank source y) := by
  cases reflected
  · exact ties_preserve_rank_order source keep x y hx hy hne hX hY
  · have H := (List.filter_sublist (p := keep)).nodup hN
    have Hx := rank_reverse_of_nodup (source.filter keep) x H (List.mem_filter.mpr ⟨hx,hX⟩)
    have Hy := rank_reverse_of_nodup (source.filter keep) y H (List.mem_filter.mpr ⟨hy,hY⟩)
    have hTie := ties_preserve_rank_order source keep y x hy hx hne.symm hY hX
    simp only [tieOrder,ite_true]
    omega

/-- A whole port block, with directions recorded as actual local contour
ranks. Departure blocks contain their fixed notch order. An arrival group
contains the already chosen same-source subsequence. -/
structure Block (α : Type) where
  incoming : Bool
  key : Nat
  entries : List (α × Nat)

def minimumRank (seed : Nat) : List (α × Nat) → Nat
  | [] => seed
  | e :: rest => minimumRank (min seed e.2) rest

omit [BEq α] [LawfulBEq α] in
theorem minimumRank_le_seed (seed : Nat) (rs : List (α × Nat)) :
    minimumRank seed rs ≤ seed := by
  induction rs generalizing seed with
  | nil => exact Nat.le_refl _
  | cons e rs ih =>
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

omit [BEq α] [LawfulBEq α] in
theorem minimumRank_le_entry (seed : Nat) (rs : List (α × Nat)) (x : α × Nat)
    (hx : x ∈ rs) : minimumRank seed rs ≤ x.2 := by
  induction rs generalizing seed with
  | nil => cases hx
  | cons e rs ih =>
    rcases List.mem_cons.mp hx with (rfl | hx)
    · exact Nat.le_trans (minimumRank_le_seed (min seed x.2) rs) (Nat.min_le_right seed x.2)
    · exact ih _ hx

omit [BEq α] [LawfulBEq α] in
theorem minimumRank_realized (seed : Nat) (rs : List (α × Nat)) :
    minimumRank seed rs = seed ∨ ∃ x ∈ rs, minimumRank seed rs = x.2 := by
  induction rs generalizing seed with
  | nil => exact Or.inl rfl
  | cons e rs ih =>
    obtain (h | ⟨x,hx,h⟩) := ih (min seed e.2)
    · rcases Nat.le_total seed e.2 with hl | hr
      · exact Or.inl (h.trans (Nat.min_eq_left hl))
      · exact Or.inr ⟨e,List.mem_cons_self,h.trans (Nat.min_eq_right hr)⟩
    · exact Or.inr ⟨x,List.mem_cons_of_mem _ hx,h⟩

def departureBlock (first : α × Nat) (rest : List (α × Nat)) : Block α :=
  ⟨false,minimumRank first.2 rest,first :: rest⟩

def arrivalsBlock (rankFrom : Nat) (source : List α) (keep : α → Bool)
    (reflected : Bool) : Block α :=
  ⟨true,rankFrom,(tieOrder source keep reflected).map fun t => (t,rankFrom)⟩

def ValidKey (b : Block α) : Prop :=
  (∀ p ∈ b.entries, b.key ≤ p.2) ∧
  (b.incoming = true → ∀ p ∈ b.entries, b.key = p.2) ∧
  (b.incoming = false → ∃ p ∈ b.entries, p.2 = b.key)

omit [BEq α] [LawfulBEq α] in
theorem departureBlock_valid (first : α × Nat) (rest : List (α × Nat)) :
    ValidKey (departureBlock first rest) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with (rfl | hit)
    · exact minimumRank_le_seed _ _
    · exact minimumRank_le_entry _ _ _ hit
  · intro he
    contradiction
  · intro _
    rcases minimumRank_realized first.2 rest with (h | ⟨p,hp,h⟩)
    · exact ⟨first,List.mem_cons_self,h.symm⟩
    · exact ⟨p,List.mem_cons_of_mem _ hp,h.symm⟩

omit [BEq α] [LawfulBEq α] in
theorem arrivalsBlock_valid (rankFrom : Nat) (source : List α) (keep : α → Bool)
    (reflected : Bool) : ValidKey (arrivalsBlock rankFrom source keep reflected) := by
  have H (p : α × Nat) (hp : p ∈ (arrivalsBlock rankFrom source keep reflected).entries) :
      p.2 = rankFrom := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rfl
  refine ⟨fun p hp => Nat.le_of_eq (H p hp).symm,fun _ p hp => (H p hp).symm,?_⟩
  intro he
  contradiction

def insertBlock (b : Block α) : List (Block α) → List (Block α)
  | [] => [b]
  | x :: xs => if b.key<x.key then b :: x :: xs else x :: insertBlock b xs

def SortedKeys (bs : List (Block α)) : Prop :=
  bs.Pairwise (fun a b => a.key ≤ b.key)

omit [BEq α] [LawfulBEq α] in
theorem insertBlock_mem (b x : Block α) (bs : List (Block α)) :
    x ∈ insertBlock b bs ↔ x = b ∨ x ∈ bs := by
  induction bs with
  | nil => simp [insertBlock]
  | cons a rs ih =>
    by_cases h : b.key < a.key
    · simp [insertBlock,h]
    · simp only [insertBlock,h,ite_false,List.mem_cons,ih]
      grind

omit [BEq α] [LawfulBEq α] in
theorem insertBlock_sorted (b : Block α) (bs : List (Block α)) (h : SortedKeys bs) :
    SortedKeys (insertBlock b bs) := by
  induction bs with
  | nil => simp [SortedKeys,insertBlock]
  | cons a rs ih =>
    obtain ⟨hA,hR⟩ := List.pairwise_cons.mp h
    by_cases h0 : b.key < a.key
    · simp only [insertBlock,h0,ite_true]
      refine List.Pairwise.cons (fun x hx => ?_) h
      rcases List.mem_cons.mp hx with (rfl | hx)
      · exact Nat.le_of_lt h0
      · exact Nat.le_trans (Nat.le_of_lt h0) (hA x hx)
    · simp only [insertBlock,h0,ite_false]
      refine List.Pairwise.cons (fun x hx => ?_) (ih hR)
      rcases (insertBlock_mem b x rs).mp hx with (rfl | hx)
      · exact Nat.le_of_not_gt h0
      · exact hA x hx

def departingBlocks (bs : List (Block α)) : List (Block α) :=
  bs.filter fun b => !b.incoming

def insertArrivals (fixed : List (Block α)) : List (Block α) → List (Block α)
  | [] => fixed
  | arrival :: rest => insertArrivals (insertBlock arrival fixed) rest

omit [BEq α] [LawfulBEq α] in
theorem departingBlocks_insert_arrival (row : List (Block α)) (b : Block α)
    (hB : b.incoming = true) :
    departingBlocks (insertBlock b row) = departingBlocks row := by
  induction row with
  | nil => simp [departingBlocks,insertBlock,hB]
  | cons a rs ih =>
    by_cases h : b.key < a.key
    · simp [departingBlocks,insertBlock,hB,h]
    · change _ = (a :: rs).filter _
      have H : ((insertBlock b rs).filter (fun b => !b.incoming)) =
          rs.filter (fun b => !b.incoming) := ih
      simp only [departingBlocks,insertBlock,h,ite_false,List.filter_cons,H]

omit [BEq α] [LawfulBEq α] in
/-- Inserting all arrival groups leaves the entire outgoing block subsequence
unchanged. This is the no-circular-dependency assertion for source ties. -/
theorem insertArrivals_source_fixed (row ins : List (Block α))
    (h : ∀ b ∈ ins, b.incoming = true) :
    departingBlocks (insertArrivals row ins) = departingBlocks row := by
  induction ins generalizing row with
  | nil => rfl
  | cons a as ih =>
    exact (ih (insertBlock a row) (fun b hb => h b (List.mem_cons_of_mem _ hb))).trans
      (departingBlocks_insert_arrival row a (h a List.mem_cons_self))

omit [BEq α] [LawfulBEq α] in
theorem insertArrivals_sorted (row ins : List (Block α)) (h : SortedKeys row) :
    SortedKeys (insertArrivals row ins) := by
  induction ins generalizing row with
  | nil => exact h
  | cons a as ih => exact ih _ (insertBlock_sorted a row h)

/-- Mark placement chooses the sorted source order first. Every arrival group
is then taken from an already fixed source, not a row containing arrivals. -/
def placeMark (row arrivals : List (Block α)) : List (Block α) :=
  insertArrivals (insertArrivals [] row) arrivals

def taggedStops (bs : List (Block α)) : List (Bool × α) :=
  bs.flatMap fun b => b.entries.map (fun p => (b.incoming,p.1))

omit [BEq α] [LawfulBEq α] in
theorem taggedStops_source_filter (row : List (Block α)) :
    ((taggedStops row).filter fun p => !p.1) = taggedStops (departingBlocks row) := by
  induction row with
  | nil => rfl
  | cons a rs ih =>
    have H := ih
    simp only [taggedStops, List.flatMap_cons, List.filter_append, List.filter_map,
      departingBlocks,List.filter_cons] at H ⊢
    cases ha : a.incoming
    · have hF (l : List (α × Nat)) : (l.filter (fun _ => true)) = l := by
        induction l with
        | nil => rfl
        | cons a rs ih => simpa only [List.filter_cons,ite_true] using congrArg (List.cons a) ih
      simp [ha,H,Function.comp_def,hF]
    · simp [H,Function.comp_def]

omit [BEq α] [LawfulBEq α] in
/-- The placed source slots are exactly the already selected departure subset
in their original sorted source order. The left flag is only an endpoint role,
not a new label used for physical graph edges. -/
theorem source_slots_after_placing (row arrivals : List (Block α))
    (h : ∀ b ∈ arrivals, b.incoming = true) :
    ((taggedStops (placeMark row arrivals)).filter fun p => !p.1) =
      taggedStops (departingBlocks (insertArrivals [] row)) := by
  rw [taggedStops_source_filter,placeMark,insertArrivals_source_fixed _ _ h]

def Earlier (a b : α) (row : List α) : Prop :=
  ∃ pre between post, row = pre ++ a :: (between ++ b :: post)

omit [BEq α] [LawfulBEq α] in
theorem earlier_sorted_keys (row : List (Block α)) (h : SortedKeys row)
    (a b : Block α) (hab : Earlier a b row) : a.key ≤ b.key := by
  obtain ⟨pre,gap,post,rfl⟩ := hab
  induction pre with
  | nil =>
    exact (List.pairwise_cons.mp h).1 b (List.mem_append_right _ List.mem_cons_self)
  | cons p rest ih => exact ih (List.pairwise_cons.mp h).2

omit [BEq α] [LawfulBEq α] in
/-- If the two placed slots are inverted relative to their contour targets,
the earlier block cannot be an arrival: the support is a true constituent
departure at its block's minimum rank. This is the C7/E3/G5 key argument. -/
theorem inversion_support (row : List (Block α)) (hSorted : SortedKeys row)
    (early late : Block α) (hOrder : Earlier early late row)
    (hEarly : ValidKey early) (hLate : ValidKey late)
    (u v : α × Nat) (hu : u ∈ early.entries) (hv : v ∈ late.entries)
    (hInv : v.2 < u.2) :
    early.incoming = false ∧
      ∃ support ∈ early.entries, support.2 = early.key ∧ support.2 ≤ v.2 ∧ v.2 < u.2 := by
  have hKey := Nat.le_trans (earlier_sorted_keys row hSorted early late hOrder) (hLate.1 v hv)
  have noArrival : early.incoming ≠ true := fun h =>
    (Nat.not_lt_of_ge (hEarly.2.1 h u hu ▸ hKey)) hInv
  have hOut : early.incoming = false := by
    cases h : early.incoming
    · rfl
    · exact (noArrival h).elim
  obtain ⟨p,hp,hkey⟩ := hEarly.2.2 hOut
  exact ⟨hOut,p,hp,hkey,hkey.symm ▸ hKey,hInv⟩


/-- Three arrival groups in their already prescribed boundary order. The
middle may comprise any number of intermediate terminal sectors. A direction
that uses no arriving strand is represented by an empty list. -/
structure SectorQueues (α : Type) where
  leadArrival : List α
  middleArrival : List α
  tailArrival : List α
  departing : List α

def SectorQueues.arrivals (q : SectorQueues α) : List α :=
  q.leadArrival ++ q.middleArrival ++ q.tailArrival

def SectorQueues.placed (q : SectorQueues α) : List α :=
  (q.leadArrival ++ q.middleArrival) ++ q.departing ++ q.tailArrival

def SectorQueues.placedTagged (q : SectorQueues α) : List (Bool × α) :=
  ((q.leadArrival ++ q.middleArrival).map (fun t => (true,t))) ++
    q.departing.map (fun t => (false,t)) ++ q.tailArrival.map (fun t => (true,t))

omit [BEq α] [LawfulBEq α] in
theorem filter_map_keep_role (arrive role : Bool) (ts : List α) :
    ((ts.map fun t => (role,t)).filter (fun p => p.1 == arrive)) =
      if role = arrive then ts.map (fun t => (role,t)) else [] := by
  induction ts with
  | nil => by_cases h : role = arrive <;> simp [h]
  | cons a rs ih =>
    cases role <;> cases arrive <;> simp [*]

omit [BEq α] [LawfulBEq α] in
/-- The gap for the departing block does not permute the actual arrival ports. -/
theorem SectorQueues.arrival_order_unchanged (q : SectorQueues α) :
    (q.placedTagged.filter (fun p => p.1 == true)).map Prod.snd = q.arrivals := by
  simp only [SectorQueues.placedTagged,List.filter_append,filter_map_keep_role]
  simp [SectorQueues.arrivals,Function.comp_def]

omit [BEq α] [LawfulBEq α] in
/-- The inserted outgoing block uses its already allocated source order. -/
theorem SectorQueues.source_order_unchanged (q : SectorQueues α) :
    (q.placedTagged.filter (fun p => p.1 == false)).map Prod.snd = q.departing := by
  simp only [SectorQueues.placedTagged,List.filter_append,filter_map_keep_role]
  simp [Function.comp_def]

theorem rank_across_blocks (l r : List α) (x y : α) (hN : (l ++ r).Nodup)
    (hx : x ∈ l) (hy : y ∈ r) :
    rank (l ++ r) x < rank (l ++ r) y := by

  have he : y ∉ l := fun h =>
    (List.nodup_append.mp hN).2.2 y h y hy rfl
  rw [rank_append_left l r x hx,rank_append_right l r y he]
  have H := List.idxOf_lt_length_iff.mpr hx
  unfold rank
  omega
 
/-- Exact F2 order after choosing the gap between the two known-arrival
extremes. Both inequalities concern actual numeric positions, not assumed
nonintersection. With the opposite reading of the face boundary, apply to
the reversed queues. -/
theorem SectorQueues.between_arrival_extremes (q : SectorQueues α)
    (hN : q.placed.Nodup) {lead out tail : α}
    (hL : lead ∈ q.leadArrival) (hO : out ∈ q.departing) (hT : tail ∈ q.tailArrival) :
    rank q.placed lead < rank q.placed out ∧
      rank q.placed out < rank q.placed tail := by
  constructor
  · have H : ((q.leadArrival ++ q.middleArrival) ++ (q.departing ++ q.tailArrival)).Nodup := by
      simpa only [SectorQueues.placed,List.append_assoc] using hN
    simpa only [SectorQueues.placed,List.append_assoc] using rank_across_blocks _ _ lead out H
      (List.mem_append_left _ hL) (List.mem_append_left _ hO)
  · exact rank_across_blocks _ _ out tail hN (List.mem_append_right _ hO) hT

def sectorStops {σ : Type} (queues : σ → SectorQueues α) (s : σ) : List (σ × α) :=
  (queues s).placed.map fun t => (s,t)

omit [BEq α] [LawfulBEq α] in
theorem sectorStops_disjoint {σ : Type} (queues : σ → SectorQueues α)
    {s t : σ} (h : s ≠ t) {p : σ × α} (hs : p ∈ sectorStops queues s) :
    p ∉ sectorStops queues t := by
  intro ht
  obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hs
  obtain ⟨b,hb,hb'⟩ := List.mem_map.mp ht
  exact h ((congrArg Prod.fst ha').trans (congrArg Prod.fst hb').symm)

omit [BEq α] [LawfulBEq α] in
theorem sectorStops_replacement_independent {σ : Type} [DecidableEq σ]
    (queues : σ → SectorQueues α) {edited s : σ} (h : s ≠ edited)
    (replacement : SectorQueues α) :
    sectorStops (fun t => if t = edited then replacement else queues t) s =
      sectorStops queues s := by
  simp [sectorStops,h]


omit [BEq α] [LawfulBEq α] in
theorem insertBlock_perm (b : Block α) (bs : List (Block α)) :
    (insertBlock b bs).Perm (b :: bs) := by
  induction bs with
  | nil => exact List.Perm.refl _
  | cons a rs ih =>
    by_cases h : b.key < a.key
    · simp [insertBlock,h]
    · simp only [insertBlock,h,ite_false]
      exact (ih.cons a).trans (List.Perm.swap b a rs)

omit [BEq α] [LawfulBEq α] in
theorem insertArrivals_perm (row arrivals : List (Block α)) :
    (insertArrivals row arrivals).Perm (arrivals.reverse ++ row) := by
  induction arrivals generalizing row with
  | nil => exact List.Perm.refl _
  | cons a rs ih =>
    simpa only [insertArrivals,List.reverse_cons,List.append_assoc,List.singleton_append]
      using (ih (insertBlock a row)).trans ((insertBlock_perm a row).append_left rs.reverse)

omit [BEq α] [LawfulBEq α] in
theorem InsertOnly_preserves_validKey (row arrivals : List (Block α))
    (hFixed : ∀ b ∈ row, ValidKey b) (hArr : ∀ b ∈ arrivals, ValidKey b) :
    ∀ b ∈ insertArrivals row arrivals, ValidKey b := by
  intro b hb
  obtain (h | h) := List.mem_append.mp ((insertArrivals_perm row arrivals).mem_iff.mp hb)
  · exact hArr b (List.mem_reverse.mp h)
  · exact hFixed b h

omit [BEq α] [LawfulBEq α] in
theorem departingBlocks_all_depart (row : List (Block α))
    (h : ∀ b ∈ row, b.incoming = false) : departingBlocks row = row := by
  induction row with
  | nil => rfl
  | cons a rs ih =>
    have H := h _ List.mem_cons_self
    have I := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [departingBlocks,List.filter_cons,H,Bool.not_false,ite_true] at I ⊢
    rw [I]

variable {σ : Type}

/-- Each notch inherits its source order from the already drawn tree: the
nonempty list of actual departures, in boundary order. -/
structure Notch (α : Type) where
  first : α
  rest : List α

/-- Inputs of mark placement are complete marked contours (including node
leaves), actual labeled departures at each notch, and the receiving
orientation read in a fixed face. Arrival rows themselves are not inputs. -/
structure MarkData (σ α : Type) where
  contour : σ → Contour σ
  sourceSet : List σ
  exits : σ → List (Notch α)
  destination : α → σ
  reflected : σ → σ → Bool

variable [BEq σ] [LawfulBEq σ]

def MarkData.contourRank (d : MarkData σ α) (s t : σ) : Nat :=
  rank (d.contour s).leaves t

def MarkData.rankedDeparture (d : MarkData σ α) (atMark : σ) (u : α) : α × Nat :=
  (u,d.contourRank atMark (d.destination u))

def MarkData.departureRow (d : MarkData σ α) (atMark : σ) : List (Block α) :=
  (d.exits atMark).map (fun n =>
    departureBlock (d.rankedDeparture atMark n.first) (n.rest.map (d.rankedDeparture atMark)))

def MarkData.sourceRow (d : MarkData σ α) (atMark : σ) : List (Block α) :=
  insertArrivals [] (d.departureRow atMark)

def MarkData.sourceThreads (d : MarkData σ α) (atMark : σ) : List α :=
  (taggedStops (d.sourceRow atMark)).map Prod.snd

def MarkData.incomingBlock (d : MarkData σ α) (to src : σ) : Block α :=
  arrivalsBlock (d.contourRank to src) (d.sourceThreads src)
    (fun u => d.destination u == to) (d.reflected src to)

def MarkData.arrivalRow (d : MarkData σ α) (to : σ) : List (Block α) :=
  ((d.sourceSet.filter fun src => !(src == to)).map (d.incomingBlock to))

def MarkData.placedRow (d : MarkData σ α) (to : σ) : List (Block α) :=
  placeMark (d.departureRow to) (d.arrivalRow to)

def MarkData.placedPorts (d : MarkData σ α) (to : σ) : List (Bool × α) :=
  taggedStops (d.placedRow to)

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
theorem MarkData.departureRow_outgoing (d : MarkData σ α) (t : σ) :
    ∀ b ∈ d.departureRow t, b.incoming = false := by
  intro b hb
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
  rfl

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
theorem MarkData.sourceRow_outgoing (d : MarkData σ α) (t : σ) :
    ∀ b ∈ d.sourceRow t, b.incoming = false := by
  intro b hb
  have H := (insertArrivals_perm [] (d.departureRow t)).mem_iff.mp hb
  simp only [List.append_nil,List.mem_reverse] at H
  exact d.departureRow_outgoing t b H

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
theorem MarkData.arrivalRow_incoming (d : MarkData σ α) (t : σ) :
    ∀ b ∈ d.arrivalRow t, b.incoming = true := by
  intro b hb
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
  rfl

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
/-- The order on departure threads is frozen before *any* of the arrival
slots are allocated, including arrival slots at other sources. -/
theorem MarkData.outgoing_projection (d : MarkData σ α) (t : σ) :
    ((d.placedPorts t).filter fun p => !p.1).map Prod.snd = d.sourceThreads t := by
  have H := source_slots_after_placing (d.departureRow t) (d.arrivalRow t)
    (d.arrivalRow_incoming t)
  change _ = (taggedStops (d.sourceRow t)).map Prod.snd
  exact congrArg (List.map Prod.snd)
    (H.trans (congrArg taggedStops (departingBlocks_all_depart _ (d.sourceRow_outgoing t))))

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
theorem MarkData.placedRow_sorted (d : MarkData σ α) (t : σ) :
    SortedKeys (d.placedRow t) := by
  exact insertArrivals_sorted _ _ (insertArrivals_sorted [] _ List.Pairwise.nil)

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
theorem MarkData.placedRow_valid (d : MarkData σ α) (t : σ) :
    ∀ b ∈ d.placedRow t, ValidKey b := by
  apply InsertOnly_preserves_validKey
  · apply InsertOnly_preserves_validKey
    · simp
    · intro b hb
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
      exact departureBlock_valid _ _
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact arrivalsBlock_valid _ _ _ _

omit [BEq α] [LawfulBEq α] in
/-- Every routed thread on a frozen source row appears in its actual target's
arrival block, and conversely. Any reversed arrival orientation reverses only
the order within this same selected source subsequence. -/
theorem MarkData.mem_incomingBlock_threads (d : MarkData σ α) (s t : σ) (u : α) :
    (u,d.contourRank t s) ∈ (d.incomingBlock t s).entries ↔
      u ∈ d.sourceThreads s ∧ d.destination u = t := by
  have H : ((u,d.contourRank t s) ∈ (d.incomingBlock t s).entries) ↔
      u ∈ tieOrder (d.sourceThreads s) (fun u => d.destination u == t) (d.reflected s t) := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := List.mem_map.mp h
      have he' : v = u := congrArg Prod.fst he
      exact he' ▸ hv
    · intro h
      exact List.mem_map.mpr ⟨u,h,rfl⟩
  rw [H]
  cases d.reflected s t <;> simp [tieOrder,List.mem_filter,beq_iff_eq]

omit [BEq α] [LawfulBEq α] in
theorem MarkData.arrivalBlock_present (d : MarkData σ α) {s t : σ}
    (hs : s ∈ d.sourceSet) (hne : s ≠ t) :
    d.incomingBlock t s ∈ d.placedRow t := by
  apply (insertArrivals_perm _ _).mem_iff.mpr
  apply List.mem_append_left
  apply List.mem_reverse.mpr
  apply List.mem_map.mpr
  exact ⟨s,List.mem_filter.mpr ⟨hs, by simp [hne]⟩,rfl⟩

def portOrdinal (row : List α) (x : {x : α // x ∈ row}) : Fin row.length :=
  ⟨rank row x.1,List.idxOf_lt_length_iff.mpr x.2⟩

theorem portOrdinal_injective (row : List α) :
    ∀ (x y : {x : α // x ∈ row}), portOrdinal row x = portOrdinal row y → x = y := by
  intro x y he
  apply Subtype.ext
  have H : row.idxOf x.1 = row.idxOf y.1 := congrArg Fin.val he
  have X := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr x.2)
  have Y := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr y.2)
  rw [← X,← Y]
  congr

omit [BEq α] [LawfulBEq α] [LawfulBEq σ] in
/-- For any received block in the same row, a reversed numeric contour pair
has the actual first departure block witness. No relative position is
prescribed rather than produced. -/
theorem MarkData.inverted_ports_have_support (d : MarkData σ α) (t : σ)
    (early late : Block α) (hOrder : Earlier early late (d.placedRow t))
    (he : early ∈ d.placedRow t) (hl : late ∈ d.placedRow t)
    (u v : α × Nat) (hu : u ∈ early.entries) (hv : v ∈ late.entries)
    (hInv : v.2 < u.2) :
    early.incoming = false ∧
      ∃ support ∈ early.entries, support.2 = early.key ∧ support.2 ≤ v.2 ∧ v.2 < u.2 :=
  inversion_support _ (d.placedRow_sorted t) early late hOrder
    (d.placedRow_valid t early he) (d.placedRow_valid t late hl) u v hu hv hInv

end Kuratowski.EndpointSlots

#print axioms Kuratowski.EndpointSlots.Descends.preserves_rank_order
#print axioms Kuratowski.EndpointSlots.tieOrder_exact

#print axioms Kuratowski.EndpointSlots.source_slots_after_placing
#print axioms Kuratowski.EndpointSlots.inversion_support

#print axioms Kuratowski.EndpointSlots.SectorQueues.between_arrival_extremes
#print axioms Kuratowski.EndpointSlots.SectorQueues.arrival_order_unchanged
#print axioms Kuratowski.EndpointSlots.sectorStops_replacement_independent

#print axioms Kuratowski.EndpointSlots.MarkData.outgoing_projection
#print axioms Kuratowski.EndpointSlots.MarkData.inverted_ports_have_support
#print axioms Kuratowski.EndpointSlots.MarkData.arrivalBlock_present
#print axioms Kuratowski.EndpointSlots.portOrdinal_injective
