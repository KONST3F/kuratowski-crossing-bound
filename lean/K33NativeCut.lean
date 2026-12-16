import K33Attachments
import PathSlices

/-! Native one-part K3,3 attachments from actual marked branch positions. -/
namespace Kuratowski.K33NativeCut
open K33Attachments
open K33Attachments.Expanded
open K33Attachments.AddExternal

inductive Tag
  | old (i : Fin 3 ⊕ Fin 3)
  | p
  | q
  deriving DecidableEq

inductive Piece
  | whole
  | pLeft
  | pRight
  | qLeft
  | qRight
  deriving DecidableEq

def markP : Shape → Kind.K33.Edge
  | .head => (1,0)
  | .adjacent | .disjoint => (0,0)

def markQ : Shape → Kind.K33.Edge
  | .head | .adjacent => (0,1)
  | .disjoint => (1,1)

local instance : DecidableEq Kind.K33.Edge := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))
local instance (s : Shape) (x : K33Attachments.V) : Decidable (useful s x) := by
  unfold useful
  infer_instance

theorem distinct_marks (s : Shape) : markP s ≠ markQ s := by cases s <;> decide

def index (v : K33Attachments.V) : Fin 3 := ⟨(v.val/2) % 3,Nat.mod_lt _ (by decide)⟩

def tag (v : K33Attachments.V) : Tag :=
  if v.val < 6 then .old (if v.val%2==0 then Sum.inl (index v) else Sum.inr (index v))
  else if v==6 then .p else .q

theorem tag_inj : Function.Injective tag := by
  change ∀ x y, tag x = tag y → x=y
  decide

theorem tag_q_nonhead (s : Shape) : ∀ v : TrimV s, tag v.val = .q → s ≠ .head := by
  cases s <;> decide

def piece {s : Shape} (e : OldE s) : Piece :=
  if e.val.val.2==6 then
    if e.val.val.1.val%2==0 then .pLeft else .pRight
  else if e.val.val.2==7 then
    if e.val.val.1.val%2==0 then .qLeft else .qRight
  else .whole

def flipWhole {s : Shape} (e : OldE s) : Bool := e.val.val.1.val%2==1

def owner {s : Shape} (e : OldE s) : Kind.K33.Edge :=
  match piece e with
  | .whole => if flipWhole e then (index e.val.val.2,index e.val.val.1)
              else (index e.val.val.1,index e.val.val.2)
  | .pLeft | .pRight => markP s
  | .qLeft | .qRight => markQ s

def fromTag {s : Shape} (e : OldE s) : Tag :=
  match piece e with
  | .whole => .old (if flipWhole e then Sum.inr (owner e).2 else Sum.inl (owner e).1)
  | .pLeft => .old (Sum.inl (markP s).1)
  | .pRight => .old (Sum.inr (markP s).2)
  | .qLeft => .old (Sum.inl (markQ s).1)
  | .qRight => .old (Sum.inr (markQ s).2)

def toTag {s : Shape} (e : OldE s) : Tag :=
  match piece e with
  | .whole => .old (if flipWhole e then Sum.inl (owner e).1 else Sum.inr (owner e).2)
  | .pLeft | .pRight => .p
  | .qLeft | .qRight => .q

theorem labels (s : Shape) :
    ∀ e : OldE s, tag e.val.val.1 = fromTag e ∧ tag e.val.val.2 = toTag e := by
  cases s <;> decide

theorem owner_p_left {s : Shape} {e : OldE s} (h : piece e = .pLeft) : owner e = markP s := by
  simp [owner,h]

theorem owner_p_right {s : Shape} {e : OldE s} (h : piece e = .pRight) : owner e = markP s := by
  simp [owner,h]

theorem owner_q_left {s : Shape} {e : OldE s} (h : piece e = .qLeft) : owner e = markQ s := by
  simp [owner,h]

theorem owner_q_right {s : Shape} {e : OldE s} (h : piece e = .qRight) : owner e = markQ s := by
  simp [owner,h]

theorem owner_p_cases (s : Shape) : ∀ e : OldE s, owner e = markP s →
    piece e = .pLeft ∨ piece e = .pRight := by cases s <;> decide

theorem owner_q_cases (s : Shape) : s ≠ .head →
    ∀ e : OldE s, owner e = markQ s → piece e = .qLeft ∨ piece e = .qRight := by
  cases s <;> decide

theorem q_cases_not_head (s : Shape) : ∀ e : OldE s,
    piece e = .qLeft ∨ piece e = .qRight → s ≠ .head := by cases s <;> decide

local instance (s : Shape) : DecidableEq (OldE s) :=
  inferInstanceAs (DecidableEq {e : E s // old s e.val.1 e.val.2 = true})

theorem owner_split_cases (s : Shape) : ∀ e f : OldE s, e≠f → owner e = owner f →
    (piece e = .pLeft ∧ piece f = .pRight) ∨ (piece e = .pRight ∧ piece f = .pLeft) ∨
    (piece e = .qLeft ∧ piece f = .qRight) ∨ (piece e = .qRight ∧ piece f = .qLeft) := by
  cases s <;> decide

universe u v
open Classical
noncomputable section

variable {W : Type u} {F : Type v} {G : Graph W F} {s : Shape}

structure Marks (D : Subdivision Kind.K33.graph G) (s : Shape) where
  p : Fin ((D.wire (markP s)).length+1)
  q : Fin ((D.wire (markQ s)).length+1)
  p_pos : 0 < p.val
  p_lt : p.val < (D.wire (markP s)).length
  q_pos : s ≠ .head → 0 < q.val
  q_lt : s ≠ .head → q.val < (D.wire (markQ s)).length

namespace Marks

variable {D : Subdivision Kind.K33.graph G} (M : Marks D s)

def interp : Tag → W
  | .old i => D.branch i
  | .p => (D.wire (markP s)).vertex M.p
  | .q => (D.wire (markQ s)).vertex M.q

theorem p_interior : (D.wire (markP s)).Interior (M.interp .p) :=
  ⟨M.p,fun he => (Nat.ne_of_gt M.p_pos) (congrArg Fin.val he),
    fun he => (Nat.ne_of_lt M.p_lt) (congrArg Fin.val he),rfl⟩

theorem q_interior (hn : s ≠ .head) : (D.wire (markQ s)).Interior (M.interp .q) :=
  ⟨M.q,fun he => (Nat.ne_of_gt (M.q_pos hn)) (congrArg Fin.val he),
    fun he => (Nat.ne_of_lt (M.q_lt hn)) (congrArg Fin.val he),rfl⟩

theorem interp_inj_of_tags {a b : Tag} (ha : a = .q → s ≠ .head) (hb : b = .q → s ≠ .head)
    (he : M.interp a = M.interp b) : a = b := by
  cases a <;> cases b
  · exact congrArg Tag.old (D.branch.injective he)
  · exact False.elim (D.interior_avoids_branch (markP s) _ (he.symm ▸ M.p_interior))
  · exact False.elim (D.interior_avoids_branch (markQ s) _ (he.symm ▸ M.q_interior (hb rfl)))
  · exact False.elim (D.interior_avoids_branch (markP s) _ (he ▸ M.p_interior))
  · rfl
  · exact False.elim (D.internal_disjoint (markP s) (markQ s) (distinct_marks s) _ M.p_interior
      (he.symm ▸ M.q_interior (hb rfl)))
  · exact False.elim (D.interior_avoids_branch (markQ s) _ (he ▸ M.q_interior (ha rfl)))
  · exact False.elim (D.internal_disjoint (markP s) (markQ s) (distinct_marks s) _ M.p_interior
      (he ▸ M.q_interior (ha rfl)))
  · rfl

def markBranch : TrimV s ↪ W :=
  ⟨fun x => M.interp (tag x.val),fun x y h => Subtype.ext
    (tag_inj (M.interp_inj_of_tags (tag_q_nonhead s x) (tag_q_nonhead s y) h))⟩

def lo (e : OldE s) : Nat :=
  match piece e with | .pRight => M.p.val | .qRight => M.q.val | _ => 0

def hi (e : OldE s) : Nat :=
  match piece e with
  | .pLeft => M.p.val
  | .qLeft => M.q.val
  | _ => (D.wire (owner e)).length

theorem lo_lt_hi (e : OldE s) : M.lo e < M.hi e := by
  cases hp : piece e
  · simpa [lo,hi,hp] using (D.wire (owner e)).positive
  · simpa [lo,hi,hp] using M.p_pos
  · have hh := congrArg (fun k => (D.wire k).length) (owner_p_right hp)
    simpa only [lo,hi,hp,hh] using M.p_lt
  · simpa [lo,hi,hp] using M.q_pos (q_cases_not_head s e (.inl hp))
  · have hh := congrArg (fun k => (D.wire k).length) (owner_q_right hp)
    simpa only [lo,hi,hp,hh] using M.q_lt (q_cases_not_head s e (.inr hp))

theorem hi_le_length (e : OldE s) : M.hi e ≤ (D.wire (owner e)).length := by
  cases hp : piece e
  · simp [hi,hp]
  · have hh := congrArg (fun k => (D.wire k).length) (owner_p_left hp)
    simpa only [hi,hp,hh] using M.p_lt.le
  · simp [hi,hp]
  · have hh := congrArg (fun k => (D.wire k).length) (owner_q_left hp)
    simpa only [hi,hp,hh] using (M.q_lt (q_cases_not_head s e (.inl hp))).le
  · simp [hi,hp]

def loFin (e : OldE s) : Fin ((D.wire (owner e)).length+1) :=
  ⟨M.lo e,by have := M.lo_lt_hi e; have := M.hi_le_length e; omega⟩

def hiFin (e : OldE s) : Fin ((D.wire (owner e)).length+1) :=
  ⟨M.hi e,by have := M.hi_le_length e; omega⟩

def forwardSlice (e : OldE s) :=
  (D.wire (owner e)).slice (M.loFin e) (M.hiFin e) (M.lo_lt_hi e)


private theorem vertexOf_congr {k k' : Kind.K33.Edge}
    {i : Fin ((D.wire k).length+1)} {j : Fin ((D.wire k').length+1)}
    (hk : k=k') (hi : i.val=j.val) :
    (D.wire k).vertex i = (D.wire k').vertex j := by
  subst k'
  rw [Fin.ext hi]

theorem slice_start (e : OldE s) :
    (D.wire (owner e)).vertex (M.loFin e) =
      (match piece e with
      | .pRight => M.interp .p
      | .qRight => M.interp .q
      | _ => D.branch (Sum.inl (owner e).1)) := by
  cases he : piece e
  · exact (vertexOf_congr rfl (by simp [loFin,lo,he])).trans (D.wire (owner e)).first
  · exact (vertexOf_congr rfl (by simp [loFin,lo,he])).trans (D.wire (owner e)).first
  · exact vertexOf_congr (owner_p_right he) (by change M.lo e = M.p.val; simp [lo,he])
  · exact (vertexOf_congr rfl (by simp [loFin,lo,he])).trans (D.wire (owner e)).first
  · exact vertexOf_congr (owner_q_right he) (by change M.lo e = M.q.val; simp [lo,he])

theorem slice_end (e : OldE s) :
    (D.wire (owner e)).vertex (M.hiFin e) =
      (match piece e with
      | .pLeft => M.interp .p
      | .qLeft => M.interp .q
      | _ => D.branch (Sum.inr (owner e).2)) := by
  cases he : piece e
  · exact (vertexOf_congr rfl (by simp [hiFin,hi,he])).trans (D.wire (owner e)).last
  · exact vertexOf_congr (owner_p_left he) (by change M.hi e = M.p.val; simp [hi,he])
  · exact (vertexOf_congr rfl (by simp [hiFin,hi,he])).trans (D.wire (owner e)).last
  · exact vertexOf_congr (owner_q_left he) (by change M.hi e = M.q.val; simp [hi,he])
  · exact (vertexOf_congr rfl (by simp [hiFin,hi,he])).trans (D.wire (owner e)).last


def turned {a b : W} (P : G.Path a b) (swap : Bool) :
    G.Path (if swap then b else a) (if swap then a else b) :=
  match swap with | false => P | true => P.reverse

theorem turned_edges {a b : W} (P : G.Path a b) (swap : Bool) :
    (turned P swap).edges = P.edges := by
  cases swap
  · rfl
  · exact P.reverse_edges

theorem turned_interior {a b : W} (P : G.Path a b) (swap : Bool) (x : W) :
    (turned P swap).Interior x ↔ P.Interior x := by
  cases swap
  · rfl
  · exact P.reverse_interior x

def swapped (e : OldE s) : Bool :=
  match piece e with | .pRight | .qRight => true | .whole => flipWhole e | _ => false

theorem turned_start (e : OldE s) :
    (if swapped e then (D.wire (owner e)).vertex (M.hiFin e)
      else (D.wire (owner e)).vertex (M.loFin e)) = M.interp (fromTag e) := by
  have ha := M.slice_start e
  have hb := M.slice_end e
  cases h : piece e <;> simp only [h] at ha hb
  · by_cases hf : flipWhole e = true
    · simpa only [swapped,fromTag,h,hf,ite_true,interp] using hb
    · have h' := Bool.eq_false_iff.mpr hf
      simpa only [swapped,fromTag,h,h',Bool.false_eq_true,ite_false,interp] using ha
  · simp only [swapped,fromTag,h,Bool.false_eq_true,ite_false,interp]
    exact ha.trans (congrArg (fun k : Kind.K33.Edge => D.branch (Sum.inl k.1)) (owner_p_left h))
  · simp only [swapped,fromTag,h,ite_true,interp]
    exact hb.trans (congrArg (fun k : Kind.K33.Edge => D.branch (Sum.inr k.2)) (owner_p_right h))
  · simp only [swapped,fromTag,h,Bool.false_eq_true,ite_false,interp]
    exact ha.trans (congrArg (fun k : Kind.K33.Edge => D.branch (Sum.inl k.1)) (owner_q_left h))
  · simp only [swapped,fromTag,h,ite_true,interp]
    exact hb.trans (congrArg (fun k : Kind.K33.Edge => D.branch (Sum.inr k.2)) (owner_q_right h))

theorem turned_finish (e : OldE s) :
    (if swapped e then (D.wire (owner e)).vertex (M.loFin e)
      else (D.wire (owner e)).vertex (M.hiFin e)) = M.interp (toTag e) := by
  cases h : piece e
  · by_cases hf : flipWhole e = true
    · refine (ite_eq_left (by simp [swapped,h,hf])).trans ?_
      exact (M.slice_start e).trans (by simp [toTag,h,hf,interp])
    · refine (ite_eq_right (by simpa only [swapped,h] using hf)).trans ?_
      exact (M.slice_end e).trans (by simp [toTag,h,hf,interp])
  · refine (ite_eq_right (by simp [swapped,h])).trans ?_
    exact (M.slice_end e).trans (by simp [toTag,h])
  · refine (ite_eq_left (by simp [swapped,h])).trans ?_
    exact (M.slice_start e).trans (by simp [toTag,h])
  · refine (ite_eq_right (by simp [swapped,h])).trans ?_
    exact (M.slice_end e).trans (by simp [toTag,h])
  · refine (ite_eq_left (by simp [swapped,h])).trans ?_
    exact (M.slice_start e).trans (by simp [toTag,h])

def rawWire (e : OldE s) : G.Path (M.interp (fromTag e)) (M.interp (toTag e)) :=
  (turned (M.forwardSlice e) (swapped e)).relabelEnds (M.turned_start e) (M.turned_finish e)

theorem rawWire_edges (e : OldE s) : (M.rawWire e).edges = (M.forwardSlice e).edges :=
  turned_edges _ _

theorem rawWire_interior (e : OldE s) (x : W) :
    (M.rawWire e).Interior x ↔ (M.forwardSlice e).Interior x :=
  turned_interior _ _ _

def wire (e : OldE s) : G.Path (M.markBranch ((oldGraph s).ends e).1)
    (M.markBranch ((oldGraph s).ends e).2) :=
  (M.rawWire e).relabelEnds
    (congrArg M.interp (labels s e).1.symm)
    (congrArg M.interp (labels s e).2.symm)

theorem wire_mem (e : OldE s) (f : F) :
    f ∈ (M.wire e).edges ↔ ∃ i : Fin (D.wire (owner e)).length,
      M.lo e ≤ i.val ∧ i.val < M.hi e ∧ (D.wire (owner e)).edge i = f := by
  change f ∈ (M.rawWire e).edges ↔ _
  rw [M.rawWire_edges]
  exact (D.wire (owner e)).mem_slice_edges (M.lo_lt_hi e) f

theorem wire_interior (e : OldE s) (x : W) :
    (M.wire e).Interior x ↔ ∃ i : Fin ((D.wire (owner e)).length+1),
      M.lo e < i.val ∧ i.val < M.hi e ∧ (D.wire (owner e)).vertex i = x := by
  change (M.rawWire e).Interior x ↔ _
  rw [M.rawWire_interior]
  exact (D.wire (owner e)).slice_interior_exact (M.lo_lt_hi e) x

theorem wire_orig_interior (e : OldE s) {x : W} (h : (M.wire e).Interior x) :
    (D.wire (owner e)).Interior x := by
  change (M.rawWire e).Interior x at h
  rw [M.rawWire_interior] at h
  exact (D.wire (owner e)).slice_interior (M.lo_lt_hi e) x h

theorem wire_orig_mem (e : OldE s) {f : F} (h : f ∈ (M.wire e).edges) :
    f ∈ (D.wire (owner e)).edges := by
  obtain ⟨i,_,_,hi⟩ := (M.wire_mem e f).mp h
  exact ((D.wire (owner e)).mem_edges f).mpr ⟨i,hi⟩

private theorem vertex_index_same {k k' : Kind.K33.Edge}
    {i : Fin ((D.wire k).length+1)} {j : Fin ((D.wire k').length+1)}
    (hk : k=k') (hi : (D.wire k).vertex i = (D.wire k').vertex j) : i.val=j.val := by
  subst k'
  exact congrArg Fin.val ((D.wire k).vertex.injective hi)

private theorem edge_index_same {k k' : Kind.K33.Edge}
    {i : Fin (D.wire k).length} {j : Fin (D.wire k').length}
    (hk : k=k') (hi : (D.wire k).edge i = (D.wire k').edge j) : i.val=j.val := by
  subst k'
  exact congrArg Fin.val ((D.wire k).edge.injective hi)

theorem disjoint_ranges {e f : OldE s} (hne : e ≠ f) (heq : owner e = owner f)
    {i : Nat} (hl : M.lo e ≤ i) (hh : i < M.hi e) (hfl : M.lo f ≤ i) (hfh : i < M.hi f) :
    False := by
  rcases owner_split_cases s e f hne heq with he | he | he | he
  · simp only [lo,hi,he.1,he.2] at hl hh hfl hfh
    omega
  · simp only [lo,hi,he.1,he.2] at hl hh hfl hfh
    omega
  · simp only [lo,hi,he.1,he.2] at hl hh hfl hfh
    omega
  · simp only [lo,hi,he.1,he.2] at hl hh hfl hfh
    omega

theorem no_branch_in_wire (e : OldE s) (b : TrimV s) :
    ¬ (M.wire e).Interior (M.markBranch b) := by
  intro hInt
  change (M.wire e).Interior (M.interp (tag b.val)) at hInt
  cases ht : tag b.val with
  | old k =>
    rw [ht] at hInt
    exact D.interior_avoids_branch (owner e) k (M.wire_orig_interior e hInt)
  | p =>
    rw [ht] at hInt
    by_cases he : owner e = (markP s)
    · obtain ⟨i,hl,hr,hei⟩ := (M.wire_interior e _).mp hInt
      have hh := vertex_index_same he hei
      rcases owner_p_cases s e he with hp | hp
      · simp only [hi,hp] at hr
        omega
      · simp only [lo,hp] at hl
        omega
    · exact D.internal_disjoint _ _ he _ (M.wire_orig_interior e hInt) M.p_interior
  | q =>
    rw [ht] at hInt
    have hn := tag_q_nonhead s b ht
    by_cases he : owner e = markQ s
    · obtain ⟨i,hl,hr,hei⟩ := (M.wire_interior e _).mp hInt
      have hh := vertex_index_same he hei
      rcases owner_q_cases s hn e he with hp | hp
      · simp only [hi,hp] at hr
        omega
      · simp only [lo,hp] at hl
        omega
    · exact D.internal_disjoint _ _ he _ (M.wire_orig_interior e hInt) (M.q_interior hn)

theorem wire_interiors_disjoint (e f : OldE s) (hne : e ≠ f) (x : W)
    (he : (M.wire e).Interior x) (hf : (M.wire f).Interior x) : False := by
  by_cases hh : owner e = owner f
  · obtain ⟨i,hil,hih,hei⟩ := (M.wire_interior e _).mp he
    obtain ⟨j,hjl,hjh,hej⟩ := (M.wire_interior f _).mp hf
    have hv := vertex_index_same hh (hei.trans hej.symm)
    exact M.disjoint_ranges hne hh hil.le hih (by omega) (by omega)
  · exact D.internal_disjoint _ _ hh x (M.wire_orig_interior e he) (M.wire_orig_interior f hf)

theorem wire_edges_disjoint (e f : OldE s) (hne : e ≠ f) :
    Disjoint (M.wire e).edges (M.wire f).edges := by
  apply Finset.disjoint_left.mpr
  intro x he hf
  by_cases ho : owner e = owner f
  · obtain ⟨i,hil,hih,hei⟩ := (M.wire_mem e _).mp he
    obtain ⟨j,hjl,hjh,hej⟩ := (M.wire_mem f _).mp hf
    have hh := edge_index_same ho (hei.trans hej.symm)
    exact M.disjoint_ranges hne ho hil hih (by omega) (by omega)
  · exact Finset.disjoint_left.mp (D.edge_disjoint _ _ ho)
      (M.wire_orig_mem e he) (M.wire_orig_mem f hf)

def cutCore : Subdivision (oldGraph s) G where
  branch := M.markBranch
  wire := M.wire
  interior_avoids_branch := M.no_branch_in_wire
  internal_disjoint := M.wire_interiors_disjoint
  edge_disjoint := M.wire_edges_disjoint

#print axioms cutCore

theorem owner_cover (s : Shape) : ∀ k : Kind.K33.Edge,
    (∃ e : OldE s, owner e=k ∧ piece e=.whole) ∨
    (k=(markP s) ∧ (∃ e : OldE s, owner e=k ∧ piece e=.pLeft) ∧
               (∃ e : OldE s, owner e=k ∧ piece e=.pRight)) ∨
    (k=markQ s ∧ (∃ e : OldE s, owner e=k ∧ piece e=.qLeft) ∧
                 (∃ e : OldE s, owner e=k ∧ piece e=.qRight)) := by
  cases s <;> decide

private theorem index_transfer {k k' : Kind.K33.Edge} (h : k=k') (i : Fin (D.wire k).length) :
    ∃ j : Fin (D.wire k').length, j.val=i.val ∧ (D.wire k').edge j=(D.wire k).edge i := by
  subst k'
  exact ⟨i,rfl,rfl⟩

/-- Every original physical edge belongs to one of the selected
nonoverlapping pieces of its original carrier. -/
theorem native_piece_exists {k : Kind.K33.Edge} (i : Fin (D.wire k).length) :
    ∃ e : OldE s, owner e=k ∧ (D.wire k).edge i ∈ (M.wire e).edges := by
  have candidate {e : OldE s} (ho : owner e=k) (hl : M.lo e ≤ i.val) (hh : i.val < M.hi e) :
      ∃ e : OldE s, owner e=k ∧ (D.wire k).edge i ∈ (M.wire e).edges := by
    obtain ⟨j,hj,hje⟩ := index_transfer ho.symm i
    exact ⟨e,ho,(M.wire_mem e _).mpr ⟨j,by omega,by omega,hje⟩⟩
  rcases owner_cover s k with ⟨e,ho,hp⟩ | ⟨hP,⟨e,he,hp⟩,⟨f,hf,hq⟩⟩ |
    ⟨hQ,⟨e,he,hp⟩,⟨f,hf,hq⟩⟩
  · have hh := congrArg (fun k => (D.wire k).length) ho
    exact candidate ho (by simp [lo,hp]) (by simpa only [hi,hp,hh] using i.isLt)
  · by_cases hm : i.val < M.p.val
    · exact candidate he (by simp [lo,hp]) (by simpa only [hi,hp] using hm)
    · have hh := congrArg (fun k => (D.wire k).length) hf
      exact candidate hf (by simpa only [lo,hq] using Nat.le_of_not_gt hm)
        (by simpa only [hi,hq,hh] using i.isLt)
  · by_cases hm : i.val < M.q.val
    · exact candidate he (by simp [lo,hp]) (by simpa only [hi,hp] using hm)
    · have hh := congrArg (fun k => (D.wire k).length) hf
      exact candidate hf (by simpa only [lo,hq] using Nat.le_of_not_gt hm)
        (by simpa only [hi,hq,hh] using i.isLt)

theorem cutCore_exact : M.cutCore.edges = D.edges := by
  ext f
  constructor
  · intro hf
    obtain ⟨e,he⟩ := (M.cutCore.mem_edges f).mp hf
    exact (D.mem_edges f).mpr ⟨owner e,M.wire_orig_mem e he⟩
  · intro hf
    obtain ⟨j,hj⟩ := (D.mem_edges f).mp hf
    obtain ⟨i,hi⟩ := ((D.wire j).mem_edges f).mp hj
    obtain ⟨e,_,he⟩ := M.native_piece_exists i
    exact (M.cutCore.mem_edges f).mpr ⟨e,hi ▸ he⟩

#print axioms cutCore_exact

theorem carrier_of_owner (s : Shape) : ∀ e : OldE s,
    carrier s e.val.val = FiniteRoutes.side (2*(owner e).1.val) (2*(owner e).2.val+1) := by
  cases s <;> decide

theorem native_piece_for_edge {k : Kind.K33.Edge} {f : F} (hf : f ∈ (D.wire k).edges) :
    ∃ e : OldE s, owner e=k ∧ f ∈ (M.wire e).edges := by
  obtain ⟨i,hi⟩ := ((D.wire k).mem_edges f).mp hf
  obtain ⟨e,he,hm⟩ := M.native_piece_exists i
  exact ⟨e,he,hi ▸ hm⟩

private theorem k33_incident (x : Fin 3 ⊕ Fin 3) :
    ∃ k : Kind.K33.Edge, Sum.inl k.1=x ∨ Sum.inr k.2=x := by
  cases x with
  | inl a => exact ⟨(a,0),.inl rfl⟩
  | inr b => exact ⟨(0,b),.inr rfl⟩

theorem branch_on_original (b : TrimV s) :
    ∃ k : Kind.K33.Edge, ∃ i : Fin ((D.wire k).length+1), (D.wire k).vertex i=M.markBranch b := by
  cases h : tag b.val with
  | old x =>
    obtain ⟨k,hk⟩ := k33_incident x
    rcases hk with hk | hk
    · exact ⟨k,0,(D.wire k).first.trans (by change D.branch (Sum.inl k.1) = M.interp (tag b.val); rw [h,hk]; rfl)⟩
    · exact ⟨k,Fin.last _,(D.wire k).last.trans (by change D.branch (Sum.inr k.2) = M.interp (tag b.val); rw [h,hk]; rfl)⟩
  | p => exact ⟨(markP s),M.p,by change M.interp .p = M.interp (tag b.val); rw [h]⟩
  | q => exact ⟨markQ s,M.q,by change M.interp .q = M.interp (tag b.val); rw [h]⟩

abbrev start : W := M.markBranch ((trimmed s).ends (exactPath s)).1
abbrev finish : W := M.markBranch ((trimmed s).ends (exactPath s)).2

def ExteriorOf (P : G.Path M.start M.finish) : Prop :=
  Disjoint D.edges P.edges ∧
  ∀ x, P.Interior x → ∀ k : Kind.K33.Edge,
    ∀ i : Fin ((D.wire k).length+1), (D.wire k).vertex i ≠ x

theorem exterior_avoids_branch {P : G.Path M.start M.finish} (h : M.ExteriorOf P) :
    ∀ b : TrimV s, ¬ P.Interior (M.cutCore.branch b) := by
  intro b hb
  obtain ⟨k,i,he⟩ := M.branch_on_original b
  exact h.2 _ hb k i he

theorem exterior_avoids_piece_interior {P : G.Path M.start M.finish} (h : M.ExteriorOf P) :
    ∀ j : OldE s, ∀ x, P.Interior x → ¬ (M.cutCore.wire j).Interior x := by
  intro j x hx hj
  obtain ⟨i,_,_,hi⟩ := (M.wire_interior j _).mp hj
  exact h.2 x hx (owner j) i hi

theorem exterior_avoids_piece_edges {P : G.Path M.start M.finish} (h : M.ExteriorOf P) :
    ∀ j : OldE s, Disjoint P.edges (M.cutCore.wire j).edges := by
  intro j
  apply Finset.disjoint_left.mpr
  intro f hf hj
  have hv := (M.cutCore.mem_edges f).mpr ⟨j,hj⟩
  rw [M.cutCore_exact] at hv
  exact Finset.disjoint_left.mp h.1 hv hf

/-- All disjointness and support hypotheses for the expanded H/A/D
template follow from the original marked K5 subdivision and the stated
ordinary condition of being an exterior simple path. -/
def attachment (P : G.Path M.start M.finish) (h : M.ExteriorOf P) :
    Subdivision (trimmed s) G :=
  addExternal M.cutCore P (M.exterior_avoids_branch h) (M.exterior_avoids_piece_interior h)
    (M.exterior_avoids_piece_edges h)

theorem native_witness_exterior (P : G.Path M.start M.finish) (h : M.ExteriorOf P)
    (c : Choice s) (f : F) :
    f ∈ (witness (M.attachment P h) c).edges ∧ f ∉ D.edges ↔ f ∈ P.edges := by
  rw [← M.cutCore_exact,M.cutCore.mem_edges]
  exact actual_exterior_exact M.cutCore P f c (M.exterior_avoids_branch h)
    (M.exterior_avoids_piece_interior h) (M.exterior_avoids_piece_edges h)

theorem outside_core (P : G.Path M.start M.finish) (h : M.ExteriorOf P) (f : F) :
    Outside (M.attachment P h) f ↔ f ∉ D.edges := by
  rw [← M.cutCore_exact, M.cutCore.mem_edges]
  exact outside_eq_core M.cutCore P f (M.exterior_avoids_branch h)
    (M.exterior_avoids_piece_interior h) (M.exterior_avoids_piece_edges h)

theorem attachment_piece_mem (P : G.Path M.start M.finish) (h : M.ExteriorOf P)
    {e : OldE s} {f : F} (hf : f ∈ (M.wire e).edges) :
    f ∈ ((M.attachment P h).wire e.val).edges := by
  change f ∈ (withExternalWire M.cutCore P e.val).edges
  rw [wire_old M.cutCore P e.val e.property]
  exact hf

#print axioms attachment
#print axioms native_witness_exterior


def edgeLabel (k : Kind.K33.Edge) : Nat := FiniteRoutes.side (2*k.1.val) (2*k.2.val+1)

theorem edgeLabel_inj : Function.Injective edgeLabel := by
  change ∀ x y, edgeLabel x = edgeLabel y → x=y
  decide

theorem attachment_path_edges (P : G.Path M.start M.finish) (h : M.ExteriorOf P) :
    ((M.attachment P h).wire (exactPath s)).edges = P.edges := by
  change (withExternalWire M.cutCore P (exactPath s)).edges = P.edges
  exact congrArg Graph.Path.edges (wire_path M.cutCore P)

theorem native_marks_two_crossings (P : G.Path M.start M.finish) (hP : M.ExteriorOf P)
    (hs : s ≠ .head) {k m : Kind.K33.Edge} {e f : F}
    (hne : k ≠ m) (he : e ∈ (D.wire k).edges) (hf : f ∈ (D.wire m).edges) :
    ∃ B C : Subdivision Kind.K33.graph G,
      B.edges ≠ C.edges ∧ e ∈ B.edges ∧ f ∈ C.edges ∧
      (∀ x, x ∈ B.edges ∧ x ∉ D.edges ↔ x ∈ P.edges) ∧
      (∀ x, x ∈ C.edges ∧ x ∉ D.edges ↔ x ∈ P.edges) := by
  obtain ⟨r,hr,hre⟩ := M.native_piece_for_edge he
  obtain ⟨z,hz,hzf⟩ := M.native_piece_for_edge hf
  have hc : carrier s r.val.val ≠ carrier s z.val.val := by
    rw [carrier_of_owner _ r,carrier_of_owner _ z,hr,hz]
    exact fun h => hne (edgeLabel_inj h)
  obtain ⟨B,C,hbc,hbe,hcf,hb,hc⟩ := marks_two_crossings (M.attachment P hP)
    hs r.property z.property hc (M.attachment_piece_mem P hP hre) (M.attachment_piece_mem P hP hzf)
  refine ⟨B,C,hbc,hbe,hcf,?_ ,?_⟩
  · intro x
    rw [← M.outside_core P hP x,← M.attachment_path_edges P hP]
    exact hb x
  · intro x
    rw [← M.outside_core P hP x,← M.attachment_path_edges P hP]
    exact hc x

theorem native_marks_one_crossing (P : G.Path M.start M.finish) (hP : M.ExteriorOf P)
    (hs : s ≠ .head) {k : Kind.K33.Edge} {e : F} (he : e ∈ (D.wire k).edges) :
    ∃ B : Subdivision Kind.K33.graph G, e ∈ B.edges ∧
      ∀ x, x ∈ B.edges ∧ x ∉ D.edges ↔ x ∈ P.edges := by
  obtain ⟨r,_,hre⟩ := M.native_piece_for_edge he
  obtain ⟨B,hbe,hb⟩ := marks_one_crossing (M.attachment P hP)
    hs r.property (M.attachment_piece_mem P hP hre)
  refine ⟨B,hbe,?_⟩
  intro x
  rw [← M.outside_core P hP x,← M.attachment_path_edges P hP]
  exact hb x

theorem native_head_crossing {D : Subdivision Kind.K33.graph G} (M : Marks D .head)
    (P : G.Path M.start M.finish) (hP : M.ExteriorOf P)
    {k : Kind.K33.Edge} {e : F} (hne : k.1 ≠ 0) (he : e ∈ (D.wire k).edges) :
    ∃ B : Subdivision Kind.K33.graph G, e ∈ B.edges ∧
      ∀ x, x ∈ B.edges ∧ x ∉ D.edges ↔ x ∈ P.edges := by
  obtain ⟨r,hr,hre⟩ := M.native_piece_for_edge he
  have hc : carrier .head r.val.val ≠ key 0 1 := by
    rw [carrier_of_owner _ r,hr]
    intro hh
    have hh' : edgeLabel k = edgeLabel (0,0) := hh
    exact hne (congrArg Prod.fst (edgeLabel_inj hh'))
  obtain ⟨B,hbe,hb⟩ := head_one_crossing (M.attachment P hP)
    r.property hc (M.attachment_piece_mem P hP hre)
  refine ⟨B,hbe,?_⟩
  intro x
  rw [← M.outside_core P hP x,← M.attachment_path_edges P hP]
  exact hb x

#print axioms native_marks_two_crossings
#print axioms native_head_crossing

end Marks
end
end Kuratowski.K33NativeCut
