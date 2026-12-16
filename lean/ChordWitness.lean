
import Kuratowski.Graph

/-! Explicit compressed K3,3 subdivision witnesses for the actually crossed chord.
Vertex names 6 and 7 denote the two possible marks; 02 is the specified chord. -/
namespace Kuratowski.ChordWitness

open Kuratowski
abbrev V := Fin 8
abbrev K := Fin 3 × Fin 3
abbrev U := Fin 3 ⊕ Fin 3

inductive Shape
  | node
  | sameCarrier
  | carrierAtChord
  | carrierAway
  deriving DecidableEq

open Shape

def carrier : Shape → Option V
  | node => none
  | sameCarrier => some 0
  | carrierAtChord => some 2
  | carrierAway => some 4

def side (u v : V) : Nat := 16 * min u.val v.val + max u.val v.val

def old (s : Shape) (u v : V) : Bool :=
  let ab := side u v
  let k := carrier s
  ((([0,2,4] : List V).any fun a => ([1,3,5] : List V).any fun b =>
      ab == side a b && ab != side 0 1 &&
        (match k with | none => true | some x => ab != side x 3))
    || ab == side 0 6 || ab == side 1 6 ||
        (match k with | none => false | some x => ab == side x 7 || ab == side 3 7))

def pEnd (s : Shape) : V := if (carrier s).isNone then 3 else 7

def live (s : Shape) (u v : V) : Bool :=
  old s u v || side u v == side 0 2 || side u v == side 6 (pEnd s)

abbrev E (s : Shape) := { e : V × V // e.1 < e.2 ∧ live s e.1 e.2 = true }

def compressed (s : Shape) : Graph V (E s) := ⟨fun e => e.val⟩

def left (s : Shape) (i : Fin 3) : V :=
  if i==0 then ((if s==sameCarrier then 7 else 6) : V)
  else if i==1 then 2 else 4

def right (s : Shape) (j : Fin 3) : V :=
  if j==0 then 1 else if j==2 then 0
  else if s==node || s==sameCarrier then 3 else 7

def branchFun (s : Shape) : U → V := Sum.elim (left s) (right s)

theorem branchFun_injective (s : Shape) : Function.Injective (branchFun s) := by
  change ∀ x y : U, branchFun s x = branchFun s y → x=y
  cases s <;> decide

def bend (s : Shape) (k : K) : Option V :=
  if k == ((2,2) : K) then some 5
  else if s==sameCarrier && k==((0,0) : K) then some 6
  else if s==carrierAtChord && k==((2,1) : K) then some 3
  else if s==carrierAway && k==((1,1) : K) then some 3
  else none

def row (s : Shape) (k : K) : List V :=
  let a := left s k.1
  let b := right s k.2
  match bend s k with | none => [a,b] | some c => [a,c,b]

def len (s : Shape) (k : K) : Nat := (row s k).length - 1

def vertexAt (s : Shape) (k : K) (i : Fin (len s k + 1)) : V :=
  (row s k)[i.val]?.getD 0

def sorted (u v : V) : V × V :=
  if u < v then (u,v) else (v,u)

def segment (s : Shape) (k : K) (i : Fin (len s k)) : V × V :=
  sorted (vertexAt s k i.castSucc) (vertexAt s k i.succ)

theorem len_pos (s : Shape) : ∀ k : K, 0 < len s k := by cases s <;> decide

theorem vertexAt_inj (s : Shape) : ∀ k : K, ∀ i j : Fin (len s k+1),
    vertexAt s k i = vertexAt s k j → i=j := by cases s <;> decide

theorem segment_inj (s : Shape) : ∀ k : K, ∀ i j : Fin (len s k),
    segment s k i = segment s k j → i=j := by cases s <;> decide

theorem segment_live (s : Shape) : ∀ k : K, ∀ i : Fin (len s k),
    (segment s k i).1 < (segment s k i).2 ∧ live s (segment s k i).1 (segment s k i).2 = true := by
  cases s <;> decide

theorem row_first (s : Shape) : ∀ k : K, vertexAt s k 0 = left s k.1 := by cases s <;> decide

theorem row_last (s : Shape) : ∀ k : K, vertexAt s k (Fin.last (len s k)) = right s k.2 := by
  cases s <;> decide

def branch (s : Shape) : U ↪ V := ⟨branchFun s,branchFun_injective s⟩

def wire (s : Shape) (k : K) : (compressed s).Path (left s k.1) (right s k.2) where
  length := len s k
  positive := len_pos s k
  vertex := ⟨vertexAt s k,vertexAt_inj s k⟩
  edge := ⟨fun i => ⟨segment s k i,segment_live s k i⟩,
      fun i j h => segment_inj s k i j (congrArg Subtype.val h)⟩
  first := row_first s k
  last := row_last s k
  adjacent := by
    intro i
    change segment s k i = (vertexAt s k i.castSucc,vertexAt s k i.succ) ∨
      segment s k i = (vertexAt s k i.succ,vertexAt s k i.castSucc)
    unfold segment sorted
    split <;> simp

theorem avoidance (s : Shape) : ∀ k : K, ∀ b : U,
    ∀ i : Fin (len s k+1), i ≠ 0 → i ≠ Fin.last (len s k) →
      vertexAt s k i ≠ branchFun s b := by cases s <;> decide

theorem non_overlap (s : Shape) : ∀ j k : K, j≠k →
    ∀ p : Fin (len s j+1), p≠0 → p≠Fin.last (len s j) →
    ∀ q : Fin (len s k+1), q≠0 → q≠Fin.last (len s k) →
      vertexAt s j p ≠ vertexAt s k q := by cases s <;> decide

theorem separate_segments (s : Shape) : ∀ j k : K, j≠k →
    ∀ p : Fin (len s j), ∀ q : Fin (len s k), segment s j p ≠ segment s k q := by
  cases s <;> decide

/-- This is a true instance of the publication's subdivision predicate,
not just a checked array of labels. -/
def subdivision (s : Shape) : Subdivision Kind.K33.graph (compressed s) where
  branch := branch s
  wire := wire s
  interior_avoids_branch := by
    intro k b h
    obtain ⟨i,hi,hl,h⟩ := h
    exact avoidance s k b i hi hl h
  internal_disjoint := by
    intro j k hjk x h hx
    obtain ⟨i,hi,hil,he⟩ := h
    obtain ⟨q,hq,hql,hqe⟩ := hx
    exact non_overlap s j k hjk i hi hil q hq hql (he.trans hqe.symm)
  edge_disjoint := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro e ha hb
    obtain ⟨p,hp⟩ := ((wire s j).mem_edges e).mp ha
    obtain ⟨q,hq⟩ := ((wire s k).mem_edges e).mp hb
    exact separate_segments s j k hjk p q (congrArg Subtype.val (hp.trans hq.symm))


def exactChord (s : Shape) : E s := ⟨(0,2),by cases s <;> decide⟩

def exactPath (s : Shape) : E s := ⟨sorted 6 (pEnd s),by cases s <;> decide⟩

theorem exactChord_used (s : Shape) : exactChord s ∈ (subdivision s).edges := by
  apply ((subdivision s).mem_edges _).mpr
  refine ⟨(1,2),((wire s (1,2)).mem_edges _).mpr ?_⟩
  exact ⟨⟨0,(wire s (1,2)).positive⟩,by cases s <;> rfl⟩

theorem exactPath_used (s : Shape) : exactPath s ∈ (subdivision s).edges := by
  apply ((subdivision s).mem_edges _).mpr
  cases s
  · exact ⟨(0,1),((wire node (0,1)).mem_edges _).mpr ⟨⟨0,(wire node (0,1)).positive⟩,rfl⟩⟩
  · exact ⟨(0,0),((wire sameCarrier (0,0)).mem_edges _).mpr ⟨⟨0,(wire sameCarrier (0,0)).positive⟩,rfl⟩⟩
  · exact ⟨(0,1),((wire carrierAtChord (0,1)).mem_edges _).mpr ⟨⟨0,(wire carrierAtChord (0,1)).positive⟩,rfl⟩⟩
  · exact ⟨(0,1),((wire carrierAway (0,1)).mem_edges _).mpr ⟨⟨0,(wire carrierAway (0,1)).positive⟩,rfl⟩⟩

theorem label_inj_of_strict {p q : V×V} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : side p.1 p.2 = side q.1 q.2) : p=q := by
  change p.1.val < p.2.val at hp
  change q.1.val < q.2.val at hq
  unfold side at h
  rw [min_eq_left hp.le,max_eq_right hp.le,min_eq_left hq.le,max_eq_right hq.le] at h
  have hp0 := p.2.isLt
  have hq0 := q.2.isLt
  have h1 : p.1.val = q.1.val := by omega
  have h2 : p.2.val = q.2.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem chord_order_label (s : Shape) :
    side (exactChord s).val.1 (exactChord s).val.2 = side 0 2 := by cases s <;> rfl

theorem path_order_label (s : Shape) :
    side (exactPath s).val.1 (exactPath s).val.2 = side 6 (pEnd s) := by cases s <;> rfl

theorem chord_is_external (s : Shape) :
    old s (exactChord s).val.1 (exactChord s).val.2 = false := by cases s <;> decide

theorem path_is_external (s : Shape) :
    old s (exactPath s).val.1 (exactPath s).val.2 = false := by cases s <;> decide

theorem distinct_external (s : Shape) : exactChord s ≠ exactPath s := by cases s <;> decide

/-- The used edge set outside the old core is exactly the specified chord
and the external path edge, not any other chord. -/
theorem exact_external_support (s : Shape) (e : E s) :
    e ∈ (subdivision s).edges ∧ old s e.val.1 e.val.2 = false ↔
      e = exactChord s ∨ e = exactPath s := by
  constructor
  · rintro ⟨_,ho⟩
    have hl := e.property.2
    have hz : side e.val.1 e.val.2 = side 0 2 ∨ side e.val.1 e.val.2 = side 6 (pEnd s) := by
      simpa [live,ho] using hl
    rcases hz with h|h
    · exact Or.inl (Subtype.ext (label_inj_of_strict e.property.1 (exactChord s).property.1
        (h.trans (chord_order_label s).symm)))
    · exact Or.inr (Subtype.ext (label_inj_of_strict e.property.1 (exactPath s).property.1
        (h.trans (path_order_label s).symm)))
  · intro h
    rcases h with rfl|rfl
    · exact ⟨exactChord_used s,chord_is_external s⟩
    · exact ⟨exactPath_used s,path_is_external s⟩

theorem compressed_kuratowski_contains_both (s : Shape) :
    ∃ S : Finset (E s), IsKuratowski (compressed s) S ∧ exactChord s ∈ S ∧ exactPath s ∈ S :=
  ⟨(subdivision s).edges, ⟨Kind.K33,subdivision s,rfl⟩, exactChord_used s,exactPath_used s⟩

end Kuratowski.ChordWitness
