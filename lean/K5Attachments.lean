import ShortExpand
import FiniteRoutes

/-! Literal compressed witnesses inside a K5 base after adding one exterior
path. A/H/D are K3,3 subdivisions, not K5 subdivisions. -/
namespace Kuratowski.K5Attachments

open Kuratowski
abbrev V := Fin 7
abbrev U := Fin 3 ⊕ Fin 3
abbrev K := Fin 3 × Fin 3

inductive Shape
  | head
  | adjacent
  | disjoint
  deriving DecidableEq

abbrev variants : Shape → Nat
  | .head => 1
  | .adjacent => 2
  | .disjoint => 5

abbrev Choice (s : Shape) := Fin (variants s)

def key (u v : V) : Nat := FiniteRoutes.side u.val v.val

def secondEnd : Shape → V
  | .head => 2
  | .adjacent | .disjoint => 6

def secondCarrier : Shape → Nat
  | .head => 0
  | .adjacent => key 0 2
  | .disjoint => key 2 3

def secondHalves : Shape → List Nat
  | .head => []
  | .adjacent => [key 0 6,key 2 6]
  | .disjoint => [key 2 6,key 3 6]

def old (s : Shape) (u v : V) : Bool :=
  let e := key u v
  (u.val < 5 && v.val < 5 && e != key 0 1 && e != secondCarrier s) ||
    e == key 0 5 || e == key 1 5 || (secondHalves s).contains e

def live (s : Shape) (u v : V) : Bool :=
  old s u v || key u v == key 5 (secondEnd s)

abbrev E (s : Shape) := {e : V × V // e.1 < e.2 ∧ live s e.1 e.2 = true}

def graph (s : Shape) : Graph V (E s) := ⟨Subtype.val⟩

def left (s : Shape) (c : Choice s) (i : Fin 3) : V :=
  match s with
  | .head => if i==0 then 5 else if i==1 then 3 else 4
  | .adjacent => if i==0 then (if c.val==0 then 5 else 6) else if i==1 then 3 else 4
  | .disjoint => if i==0 then 5 else if i==1 then 2 else 3

def right (s : Shape) (c : Choice s) (i : Fin 3) : V :=
  match s with
  | .head => if i==0 then 0 else if i==1 then 1 else 2
  | .adjacent => if i==0 then 0 else if (i==1) == (c.val==0) then 1 else 2
  | .disjoint => if i==0 then 6 else if i==1 then 0 else 1

def branchFun (s : Shape) (c : Choice s) : U → V := Sum.elim (left s c) (right s c)

def bend (s : Shape) (c : Choice s) (k : K) : Option V :=
  match s with
  | .head => none
  | .adjacent => if k==((0,2) : K) then some (if c.val==0 then 6 else 5) else none
  | .disjoint =>
    if (k.1 > 0) && (k.2 > 0) && c.val == 2*(k.1.val-1)+k.2.val then some 4 else none

def row (s : Shape) (c : Choice s) (k : K) : List V :=
  let a := left s c k.1
  let b := right s c k.2
  match bend s c k with | none => [a,b] | some x => [a,x,b]

def len (s : Shape) (c : Choice s) (k : K) : Nat := (row s c k).length - 1

def vertexAt (s : Shape) (c : Choice s) (k : K) (i : Fin (len s c k + 1)) : V :=
  (row s c k)[i.val]?.getD 0

def sorted (u v : V) : V × V := if u < v then (u,v) else (v,u)

def segment (s : Shape) (c : Choice s) (k : K) (i : Fin (len s c k)) : V × V :=
  sorted (vertexAt s c k i.castSucc) (vertexAt s c k i.succ)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem branchFun_injective (s : Shape) :
    ∀ c : Choice s, ∀ x y, branchFun s c x = branchFun s c y → x=y := by cases s <;> decide

theorem len_pos (s : Shape) : ∀ c : Choice s, ∀ k : K, 0 < len s c k := by cases s <;> decide

theorem vertexAt_inj (s : Shape) :
    ∀ c : Choice s, ∀ k : K, ∀ i j : Fin (len s c k+1),
    vertexAt s c k i = vertexAt s c k j → i=j := by cases s <;> decide

theorem segment_inj (s : Shape) :
    ∀ c : Choice s, ∀ k : K, ∀ i j : Fin (len s c k),
    segment s c k i = segment s c k j → i=j := by cases s <;> decide

theorem segment_live (s : Shape) : ∀ c : Choice s, ∀ k : K, ∀ i : Fin (len s c k),
    (segment s c k i).1 < (segment s c k i).2 ∧ live s (segment s c k i).1 (segment s c k i).2 = true := by
  cases s <;> decide

theorem row_first (s : Shape) : ∀ c : Choice s, ∀ k : K, vertexAt s c k 0 = left s c k.1 := by
  cases s <;> decide

theorem row_last (s : Shape) :
    ∀ c : Choice s, ∀ k : K, vertexAt s c k (Fin.last (len s c k)) = right s c k.2 := by
  cases s <;> decide

def branch (s : Shape) (c : Choice s) : U ↪ V :=
  ⟨branchFun s c,branchFun_injective s c⟩

def wire (s : Shape) (c : Choice s) (k : K) :
    (graph s).Path (left s c k.1) (right s c k.2) where
  length := len s c k
  positive := len_pos s c k
  vertex := ⟨vertexAt s c k,vertexAt_inj s c k⟩
  edge := ⟨fun i => ⟨segment s c k i,segment_live s c k i⟩,
      fun i j h => segment_inj s c k i j (congrArg Subtype.val h)⟩
  first := row_first s c k
  last := row_last s c k
  adjacent := by
    intro i
    change segment s c k i = (vertexAt s c k i.castSucc,vertexAt s c k i.succ) ∨
      segment s c k i = (vertexAt s c k i.succ,vertexAt s c k i.castSucc)
    unfold segment sorted
    split <;> simp

theorem avoidance (s : Shape) : ∀ c : Choice s, ∀ k : K, ∀ b : U,
    ∀ i : Fin (len s c k+1), i ≠ 0 → i ≠ Fin.last (len s c k) →
      vertexAt s c k i ≠ branchFun s c b := by cases s <;> decide

theorem non_overlap (s : Shape) : ∀ c : Choice s, ∀ j k : K, j≠k →
    ∀ p : Fin (len s c j+1), p≠0 → p≠Fin.last (len s c j) →
    ∀ q : Fin (len s c k+1), q≠0 → q≠Fin.last (len s c k) →
      vertexAt s c j p ≠ vertexAt s c k q := by cases s <;> decide

theorem separate_segments (s : Shape) : ∀ c : Choice s, ∀ j k : K, j≠k →
    ∀ p : Fin (len s c j), ∀ q : Fin (len s c k), segment s c j p ≠ segment s c k q := by
  cases s <;> decide

def subdivision (s : Shape) (c : Choice s) : Subdivision Kind.K33.graph (graph s) where
  branch := branch s c
  wire := wire s c
  interior_avoids_branch := by
    intro k b h
    obtain ⟨i,hi,hl,h⟩ := h
    exact avoidance s c k b i hi hl h
  internal_disjoint := by
    intro j k hjk x h hx
    obtain ⟨i,hi,hil,he⟩ := h
    obtain ⟨q,hq,hql,hqe⟩ := hx
    exact non_overlap s c j k hjk i hi hil q hq hql (he.trans hqe.symm)
  edge_disjoint := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro e ha hb
    obtain ⟨p,hp⟩ := ((wire s c j).mem_edges e).mp ha
    obtain ⟨q,hq⟩ := ((wire s c k).mem_edges e).mp hb
    exact separate_segments s c j k hjk p q (congrArg Subtype.val (hp.trans hq.symm))

def exactPath (s : Shape) : E s := ⟨sorted 5 (secondEnd s),by cases s <;> decide⟩

def used (s : Shape) (c : Choice s) (e : V × V) : Prop :=
  ∃ k : K, ∃ i : Fin (len s c k), segment s c k i = e

instance (s : Shape) (c : Choice s) (e : V × V) : Decidable (used s c e) := by
  unfold used
  infer_instance

theorem used_iff (s : Shape) (c : Choice s) (e : E s) :
    used s c e.val ↔ e ∈ (subdivision s c).edges := by
  rw [Subdivision.mem_edges]
  constructor
  · rintro ⟨k,i,h⟩
    exact ⟨k,((wire s c k).mem_edges e).mpr ⟨i,Subtype.ext h⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨i,h⟩ := ((wire s c k).mem_edges e).mp h
    exact ⟨k,i,congrArg Subtype.val h⟩

theorem exactPath_used (s : Shape) : ∀ c : Choice s, used s c (exactPath s).val := by
  cases s <;> decide

theorem external_eq_path (s : Shape) :
    ∀ e : E s, old s e.val.1 e.val.2 = false ↔ e = exactPath s := by cases s <;> decide

theorem short (s : Shape) : ∀ c : Choice s, ∀ k : K, len s c k ≤ 2 := by cases s <;> decide

/-- Identify the old branch containing each retained physical segment. -/
def carrier (s : Shape) (e : V × V) : Nat :=
  if key e.1 e.2 == key 0 5 || key e.1 e.2 == key 1 5 then key 0 1
  else if (secondHalves s).contains (key e.1 e.2) then secondCarrier s else key e.1 e.2

def allowedA (e : E .adjacent) : Prop :=
  old .adjacent e.val.1 e.val.2 = true ∧
  carrier .adjacent e.val ≠ key 1 2 ∧ carrier .adjacent e.val ≠ key 3 4

instance (e : E .adjacent) : Decidable (allowedA e) := by unfold allowedA; infer_instance

theorem adjacent_retains_one :
    ∀ e : E .adjacent, allowedA e →
      used .adjacent 0 e.val ∨ used .adjacent 1 e.val := by decide

theorem adjacent_distinct_assignment :
    ∀ e f : E .adjacent, allowedA e → allowedA f →
      carrier .adjacent e.val ≠ carrier .adjacent f.val →
      (used .adjacent 0 e.val ∧ used .adjacent 1 f.val) ∨
      (used .adjacent 1 e.val ∧ used .adjacent 0 f.val) := by decide

def adjacentDifference : E .adjacent := ⟨(0,5),by decide⟩

theorem adjacent_diff :
    used .adjacent 0 adjacentDifference.val ∧ ¬ used .adjacent 1 adjacentDifference.val := by decide

theorem head_retains :
    ∀ e : E .head, old .head e.val.1 e.val.2 = true →
      carrier .head e.val ≠ key 0 2 → carrier .head e.val ≠ key 1 2 →
      carrier .head e.val ≠ key 3 4 → used .head 0 e.val := by decide

theorem disjoint_retains_two :
    ∀ e : E .disjoint, old .disjoint e.val.1 e.val.2 = true →
      ∃ c d : Choice .disjoint, c ≠ d ∧ used .disjoint c e.val ∧ used .disjoint d e.val := by decide

theorem disjoint_choices_differ :
    ∀ c d : Choice .disjoint, c ≠ d →
      ∃ e : E .disjoint, (used .disjoint c e.val ∧ ¬ used .disjoint d e.val) ∨
        (used .disjoint d e.val ∧ ¬ used .disjoint c e.val) := by decide

#print axioms adjacent_distinct_assignment
#print axioms disjoint_retains_two
#print axioms subdivision

namespace Expanded

open Classical
noncomputable section

def useful (s : Shape) (v : V) : Prop := s ≠ .head ∨ v ≠ 6
abbrev TrimV (s : Shape) := {v : V // useful s v}

theorem endpoint_useful (s : Shape) : ∀ e : E s, useful s e.val.1 ∧ useful s e.val.2 := by
  unfold useful
  cases s <;> decide

theorem branch_useful (s : Shape) : ∀ c : Choice s, ∀ b : U, useful s (branchFun s c b) := by
  unfold useful
  cases s <;> decide

theorem wire_vertex_useful (s : Shape) :
    ∀ c : Choice s, ∀ k : K, ∀ i : Fin (len s c k+1), useful s (vertexAt s c k i) := by
  unfold useful
  cases s <;> decide

def trimmed (s : Shape) : Graph (TrimV s) (E s) :=
  ⟨fun e => (⟨e.val.1,(endpoint_useful s e).1⟩,⟨e.val.2,(endpoint_useful s e).2⟩)⟩

def trimmedBranch (s : Shape) (c : Choice s) : U ↪ TrimV s :=
  ⟨fun x=>⟨branchFun s c x,branch_useful s c x⟩,
    fun _ _ h=>branchFun_injective s c _ _ (congrArg Subtype.val h)⟩

def trimmedWire (s : Shape) (c : Choice s) (k : K) :
    (trimmed s).Path (trimmedBranch s c (Sum.inl k.1))
      (trimmedBranch s c (Sum.inr k.2)) where
  length := (wire s c k).length
  positive := (wire s c k).positive
  vertex := ⟨fun i=>⟨(wire s c k).vertex i,wire_vertex_useful s c k i⟩,
    fun _ _ h=>(wire s c k).vertex.injective (congrArg Subtype.val h)⟩
  edge := (wire s c k).edge
  first := Subtype.ext (wire s c k).first
  last := Subtype.ext (wire s c k).last
  adjacent := fun i=>by
    rcases (wire s c k).adjacent i with h|h
    · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
    · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))

theorem trimmed_interior {s : Shape} (c : Choice s) (j : K) (x : TrimV s) :
    (trimmedWire s c j).Interior x ↔ (wire s c j).Interior x.val := by
  constructor
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i,hi,hj,congrArg Subtype.val h⟩
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i,hi,hj,Subtype.ext h⟩

def trimmedWitness (s : Shape) (c : Choice s) : Subdivision Kind.K33.graph (trimmed s) where
  branch := trimmedBranch s c
  wire := trimmedWire s c
  interior_avoids_branch := fun j x h=>
    (subdivision s c).interior_avoids_branch j x ((trimmed_interior c j _).mp h)
  edge_disjoint := (subdivision s c).edge_disjoint
  internal_disjoint := fun j k hjk x h hx=>
    (subdivision s c).internal_disjoint j k hjk x.val
      ((trimmed_interior c j _).mp h) ((trimmed_interior c k _).mp hx)

@[simp] theorem trimmedWitness_edges (s : Shape) (c : Choice s) :
    (trimmedWitness s c).edges=(subdivision s c).edges := rfl

theorem trimmedWitness_short (s : Shape) (c : Choice s) :
    ∀ j : K, ((trimmedWitness s c).wire j).length≤2 := short s c

universe u v
variable {W : Type u} {F : Type v} {G : Graph W F} {s : Shape}

/-- The hypothesis A supplies exactly the old branch pieces cut at the
specified marks, and the prescribed exterior path at exactPath. The
subdivision assumptions require interior disjointness and edge disjointness. -/
def witness (A : Subdivision (trimmed s) G) (c : Choice s) : Subdivision Kind.K33.graph G :=
  A.composeShort (trimmedWitness s c) (trimmedWitness_short s c)

theorem support_exact (A : Subdivision (trimmed s) G) (c : Choice s) (e : F) :
    e ∈ (witness A c).edges ↔ ∃ j : E s, used s c j.val ∧ e ∈ (A.wire j).edges := by
  unfold witness
  rw [A.composeShort_edge_exact (trimmedWitness s c) (trimmedWitness_short s c),trimmedWitness_edges]
  simp only [used_iff]

def Outside (A : Subdivision (trimmed s) G) (e : F) : Prop :=
  ¬∃ j : E s, old s j.val.1 j.val.2 = true ∧ e ∈ (A.wire j).edges

/-- All edges of the actual exterior path are in every witness, and the
witness uses no other exterior edge. -/
theorem exterior_exact (A : Subdivision (trimmed s) G) (c : Choice s) (e : F) :
    e ∈ (witness A c).edges ∧ Outside A e ↔ e ∈ (A.wire (exactPath s)).edges := by
  rw [support_exact]
  constructor
  · rintro ⟨⟨j,_,hj⟩,ho⟩
    have hh : old s j.val.1 j.val.2 = false := by
      cases he : old s j.val.1 j.val.2
      · rfl
      · exact False.elim (ho ⟨j,he,hj⟩)
    exact (external_eq_path s j).mp hh ▸ hj
  · intro h
    refine ⟨⟨_,exactPath_used s c,h⟩,?_⟩
    rintro ⟨j,ho,hj⟩
    have hne : j ≠ exactPath s := by
      intro he
      subst j
      rw [(external_eq_path s (exactPath s)).mpr rfl] at ho
      contradiction
    exact Finset.disjoint_left.mp (A.edge_disjoint _ _ hne) hj h

theorem retains (A : Subdivision (trimmed s) G) (c : Choice s) {j : E s} {e : F}
    (hu : used s c j.val) (he : e ∈ (A.wire j).edges) : e ∈ (witness A c).edges :=
  (support_exact A c e).mpr ⟨j,hu,he⟩

theorem separates (A : Subdivision (trimmed s) G) {c d : Choice s} {j : E s}
    (hc : used s c j.val) (hd : ¬used s d j.val) : (witness A c).edges ≠ (witness A d).edges := by
  obtain ⟨e,he,_⟩ := (A.wire j).initial_incident
  have h := retains A c hc he
  intro eq
  rw [eq] at h
  obtain ⟨k,hk,hke⟩ := (support_exact A d e).mp h
  by_cases hh : j=k
  · exact hd (hh.symm ▸ hk)
  · exact Finset.disjoint_left.mp (A.edge_disjoint _ _ hh) he hke

theorem adjacent_witnesses_different (A : Subdivision (trimmed .adjacent) G) :
    (witness A 0).edges ≠ (witness A 1).edges :=
  separates A adjacent_diff.1 adjacent_diff.2

theorem disjoint_witnesses_different (A : Subdivision (trimmed .disjoint) G)
    {c d : Choice .disjoint} (h : c ≠ d) :
    (witness A c).edges ≠ (witness A d).edges := by
  obtain ⟨j,hh⟩ := disjoint_choices_differ c d h
  rcases hh with hh | hh
  · exact separates A hh.1 hh.2
  · exact (separates A hh.1 hh.2).symm

/-- Two actual crossed old edges on different retained carriers can be
assigned to two distinct witness edge sets. Both use exactly the
specified external path off the K5 core. -/
theorem adjacent_two_crossings (A : Subdivision (trimmed .adjacent) G)
    {j k : E .adjacent} {e f : F}
    (hj : allowedA j) (hk : allowedA k) (hm : carrier .adjacent j.val ≠ carrier .adjacent k.val)
    (he : e ∈ (A.wire j).edges) (hf : f ∈ (A.wire k).edges) :
    ∃ c d : Choice .adjacent,
      (witness A c).edges ≠ (witness A d).edges ∧
      e ∈ (witness A c).edges ∧ f ∈ (witness A d).edges ∧
      (∀ x, x ∈ (witness A c).edges ∧ Outside A x ↔ x ∈ (A.wire (exactPath .adjacent)).edges) ∧
      (∀ x, x ∈ (witness A d).edges ∧ Outside A x ↔ x ∈ (A.wire (exactPath .adjacent)).edges) := by
  rcases adjacent_distinct_assignment j k hj hk hm with h | h
  · exact ⟨0,1,adjacent_witnesses_different A,retains A 0 h.1 he,retains A 1 h.2 hf,
      exterior_exact A 0,exterior_exact A 1⟩
  · exact ⟨1,0,(adjacent_witnesses_different A).symm,retains A 1 h.1 he,retains A 0 h.2 hf,
      exterior_exact A 1,exterior_exact A 0⟩

theorem disjoint_two_crossings (A : Subdivision (trimmed .disjoint) G)
    {j k : E .disjoint} {e f : F}
    (hj : old .disjoint j.val.1 j.val.2 = true) (hk : old .disjoint k.val.1 k.val.2 = true)
    (he : e ∈ (A.wire j).edges) (hf : f ∈ (A.wire k).edges) :
    ∃ c d : Choice .disjoint, (witness A c).edges ≠ (witness A d).edges ∧
      e ∈ (witness A c).edges ∧ f ∈ (witness A d).edges := by
  obtain ⟨c,_,_,hc,_⟩ := disjoint_retains_two j hj
  obtain ⟨d₁,d₂,hd,h₁,h₂⟩ := disjoint_retains_two k hk
  by_cases h : c=d₁
  · exact ⟨c,d₂,disjoint_witnesses_different A (h ▸ hd),retains A c hc he,retains A d₂ h₂ hf⟩
  · exact ⟨c,d₁,disjoint_witnesses_different A h,retains A c hc he,retains A d₁ h₁ hf⟩

#print axioms adjacent_two_crossings
#print axioms disjoint_two_crossings
#print axioms exterior_exact
end
end Expanded

namespace J3
open FiniteRoutes

def request (i j : Side × Face) : List Side :=
  routeLabels g5 [i.2, mid i.1 j.1 i.2 j.2, j.2]

theorem request_safe {i j : Side × Face} {a b : Side}
    (hi : i ∈ carriers5) (hj : j ∈ carriers5) (hd : i.2 ≠ j.2)
    (hs : (shared i.1 j.1).isEmpty = false)
    (hr : request i j = [a,b]) :
    a ≠ b ∧ a ∉ lostTogether i.1 j.1 ∧ b ∉ lostTogether i.1 j.1 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp k5_J3 i hi) j hj
  have hb : (i.2 == j.2) = false := by simp [hd]
  dsimp only [k5PairCheck] at h
  rw [hb] at h
  simp only [Bool.false_eq_true,ite_false,hs,Bool.and_eq_true] at h
  change (_ ∧ distinctTwo (request i j) = true) ∧ _ at h
  have hr' := h.1.2
  rw [hr] at hr'
  have dne : a ≠ b := by
    intro he
    subst b
    simp [distinctTwo,List.eraseDups_cons] at hr'
  change _ ∧ (((lostTogether i.1 j.1).length == 2) = true ∧
    ((request i j).all fun e => !(lostTogether i.1 j.1).contains e) = true) at h
  have hno := h.2.2
  rw [hr] at hno
  have ha := List.all_eq_true.mp hno a List.mem_cons_self
  have hb := List.all_eq_true.mp hno b (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨dne,by simpa using ha,by simpa using hb⟩

universe u v
variable {W : Type u} {F : Type v} {G : Graph W F}

/-- The original labels give the relabeling of a normalized old K5
carrier into the drawing catalogue. The two real edges must be on the
two actual corridor carriers, not arbitrary substitutes. The other
relabeling requirements only say where the two lost branches go. -/
theorem actual_two_witnesses
    (A : Subdivision (Expanded.trimmed .adjacent) G)
    {i j : Side × Face} {r s : E .adjacent} {e f : F}
    (hi : i ∈ carriers5) (hj : j ∈ carriers5) (hd : i.2 ≠ j.2)
    (hs : (shared i.1 j.1).isEmpty = false)
    (originalLabel : Nat → Nat)
    (lost1 : originalLabel (key 1 2) ∈ lostTogether i.1 j.1)
    (lost2 : originalLabel (key 3 4) ∈ lostTogether i.1 j.1)
    (crossed : request i j = [originalLabel (carrier .adjacent r.val),
                             originalLabel (carrier .adjacent s.val)])
    (oldr : old .adjacent r.val.1 r.val.2 = true)
    (olds : old .adjacent s.val.1 s.val.2 = true)
    (he : e ∈ (A.wire r).edges) (hf : f ∈ (A.wire s).edges) :
    ∃ B C : Subdivision Kind.K33.graph G, B.edges ≠ C.edges ∧ e ∈ B.edges ∧ f ∈ C.edges ∧
      (∀ x, x ∈ B.edges ∧ Expanded.Outside A x ↔ x ∈ (A.wire (exactPath .adjacent)).edges) ∧
      (∀ x, x ∈ C.edges ∧ Expanded.Outside A x ↔ x ∈ (A.wire (exactPath .adjacent)).edges) := by
  have ⟨hne,hr,ht⟩ := request_safe hi hj hd hs crossed
  have ar : allowedA r := ⟨oldr,fun h => hr (h.symm ▸ lost1),fun h => hr (h.symm ▸ lost2)⟩
  have ars : allowedA s := ⟨olds,fun h => ht (h.symm ▸ lost1),fun h => ht (h.symm ▸ lost2)⟩
  have diff : carrier .adjacent r.val ≠ carrier .adjacent s.val :=
    fun h => hne (congrArg originalLabel h)
  obtain ⟨c,d,hc,he,hf,hx,hy⟩ := Expanded.adjacent_two_crossings A ar ars diff he hf
  exact ⟨Expanded.witness A c,Expanded.witness A d,hc,he,hf,hx,hy⟩

#print axioms actual_two_witnesses
end J3

namespace AddExternal
open Expanded

abbrev OldE (s : Shape) := {e : E s // old s e.val.1 e.val.2 = true}

abbrev oldGraph (s : Shape) : Graph (TrimV s) (OldE s) := ⟨fun e => (trimmed s).ends e.val⟩

universe u v
variable {W : Type u} {F : Type v} {G : Graph W F} {s : Shape}
variable (O : Subdivision (oldGraph s) G)
variable (P : G.Path (O.branch ((trimmed s).ends (exactPath s)).1)
    (O.branch ((trimmed s).ends (exactPath s)).2))

def withExternalWire (e : E s) :
    G.Path (O.branch ((trimmed s).ends e).1) (O.branch ((trimmed s).ends e).2) := by
  by_cases ho : old s e.val.1 e.val.2 = true
  · exact O.wire ⟨e,ho⟩
  · have h : old s e.val.1 e.val.2 = false := Bool.eq_false_iff.mpr ho
    have eq := (external_eq_path s e).mp h
    exact P.relabelEnds (congrArg (fun x => O.branch ((trimmed s).ends x).1) eq.symm)
      (congrArg (fun x => O.branch ((trimmed s).ends x).2) eq.symm)

theorem wire_old (e : E s) (h : old s e.val.1 e.val.2 = true) :
    withExternalWire O P e = O.wire ⟨e,h⟩ := by
  rw [withExternalWire,dite_eq_left h]

theorem wire_path : withExternalWire O P (exactPath s) = P := by
  have h : old s (exactPath s).val.1 (exactPath s).val.2 ≠ true := by
    rw [(external_eq_path s (exactPath s)).mpr rfl]
    decide
  rw [withExternalWire,dite_eq_right h]
  cases P
  rfl

/-- Add the actual exterior path to the old core, already cut at the
chosen mark positions. The three separation premises explicitly say
its interior misses all old vertices and its edges miss the old edges. -/
def addExternal
    (avoidBranch : ∀ b, ¬ P.Interior (O.branch b))
    (avoidInterior : ∀ j x, P.Interior x → ¬ (O.wire j).Interior x)
    (avoidEdges : ∀ j, Disjoint P.edges (O.wire j).edges) :
    Subdivision (trimmed s) G where
  branch := O.branch
  wire := withExternalWire O P
  interior_avoids_branch := by
    intro j b
    by_cases h : old s j.val.1 j.val.2 = true
    · rw [wire_old O P j h]
      exact O.interior_avoids_branch _ _
    · have eq := (external_eq_path s j).mp (Bool.eq_false_iff.mpr h)
      subst j
      rw [wire_path]
      exact avoidBranch b
  internal_disjoint := by
    intro j k hjk x
    by_cases hj : old s j.val.1 j.val.2 = true
    · rw [wire_old O P j hj]
      by_cases hk : old s k.val.1 k.val.2 = true
      · rw [wire_old O P k hk]
        exact O.internal_disjoint _ _ (fun h => hjk (congrArg Subtype.val h)) x
      · have eq := (external_eq_path s k).mp (Bool.eq_false_iff.mpr hk)
        subst k
        rw [wire_path]
        exact fun hI hP => avoidInterior _ x hP hI
    · have eq := (external_eq_path s j).mp (Bool.eq_false_iff.mpr hj)
      subst j
      rw [wire_path]
      by_cases hk : old s k.val.1 k.val.2 = true
      · rw [wire_old O P k hk]
        exact avoidInterior _ x
      · have eq := (external_eq_path s k).mp (Bool.eq_false_iff.mpr hk)
        exact False.elim (hjk eq.symm)
  edge_disjoint := by
    intro j k hjk
    by_cases hj : old s j.val.1 j.val.2 = true
    · rw [wire_old O P j hj]
      by_cases hk : old s k.val.1 k.val.2 = true
      · rw [wire_old O P k hk]
        exact O.edge_disjoint _ _ (fun h => hjk (congrArg Subtype.val h))
      · have eq := (external_eq_path s k).mp (Bool.eq_false_iff.mpr hk)
        subst k
        rw [wire_path]
        exact (avoidEdges _).symm
    · have eq := (external_eq_path s j).mp (Bool.eq_false_iff.mpr hj)
      subst j
      rw [wire_path]
      by_cases hk : old s k.val.1 k.val.2 = true
      · rw [wire_old O P k hk]
        exact avoidEdges _
      · have eq := (external_eq_path s k).mp (Bool.eq_false_iff.mpr hk)
        exact False.elim (hjk eq.symm)

theorem outside_eq_core (e : F)
    (avoidBranch : ∀ b, ¬ P.Interior (O.branch b))
    (avoidInterior : ∀ j x, P.Interior x → ¬ (O.wire j).Interior x)
    (avoidEdges : ∀ j, Disjoint P.edges (O.wire j).edges) :
    Outside (addExternal O P avoidBranch avoidInterior avoidEdges) e ↔
      ¬∃ j : OldE s, e ∈ (O.wire j).edges := by
  unfold Outside
  push Not
  constructor
  · intro h j hj
    exact h j.val j.property (by
      change e ∈ (withExternalWire O P j.val).edges
      rw [wire_old O P j j.property]
      exact hj)
  · intro h j hj hh
    change e ∈ (withExternalWire O P j).edges at hh
    rw [wire_old O P j hj] at hh
    exact h ⟨j,hj⟩ hh

theorem actual_exterior_exact (e : F) (c : Choice s)
    (avoidBranch : ∀ b, ¬ P.Interior (O.branch b))
    (avoidInterior : ∀ j x, P.Interior x → ¬ (O.wire j).Interior x)
    (avoidEdges : ∀ j, Disjoint P.edges (O.wire j).edges) :
    e ∈ (witness (addExternal O P avoidBranch avoidInterior avoidEdges) c).edges ∧
      (¬∃ j : OldE s, e ∈ (O.wire j).edges) ↔ e ∈ P.edges := by
  rw [← outside_eq_core O P e avoidBranch avoidInterior avoidEdges,exterior_exact]
  change e ∈ (withExternalWire O P (exactPath s)).edges ↔ e ∈ P.edges
  rw [wire_path]

#print axioms addExternal
#print axioms actual_exterior_exact
end AddExternal

end Kuratowski.K5Attachments
